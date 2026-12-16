import { Meteor } from 'meteor/meteor';
import { Diagrams } from '/imports/db/platform/collections';
import { is_project_version_admin } from '../../../libs/platform/user_rights.js';
import { createHash } from 'crypto';
import rdfCanonize from 'rdf-canonize';

const inventoryField = 'owlGrEdSyncAxiomInventory';
const maxInventoryBytes = 2 * 1024 * 1024;
const validId = value => typeof value === 'string' && value.length > 0;
const record = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const termTypes = new Set(['NamedNode','BlankNode','Literal','DefaultGraph','Quad']);

function validTerm(term, depth = 0) {
  if (!record(term) || !termTypes.has(term.termType) || depth>16) return false;
  if (term.termType==='Quad') return Object.keys(term).length===5 &&
    validQuad(term,depth+1);
  return Object.keys(term).every(key=>['termType','value','language','datatype','direction'].includes(key) &&
    typeof term[key]==='string') && typeof term.value==='string';
}

function validQuad(quad, depth = 0) {
  return record(quad) && ['subject','predicate','object','graph'].every(key=>validTerm(quad[key],depth)) &&
    quad.predicate.termType==='NamedNode';
}

function validSnapshot(snapshot) {
  if (!record(snapshot) || snapshot.schemaVersion!==1 ||
      Object.keys(snapshot).some(key=>!['schemaVersion','quads','unsupported','hidden'].includes(key)) ||
      !Array.isArray(snapshot.quads) || !snapshot.quads.every(quad=>Object.keys(quad ?? {}).length===4 && validQuad(quad)) ||
      (!Array.isArray(snapshot.unsupported) && !Array.isArray(snapshot.hidden))) return false;
  const ids = new Set();
  const validEntry = entry => {
    if (!record(entry) || !validId(entry.id) || ids.has(entry.id) || !validId(entry.type) || !validId(entry.reason) ||
        !Array.isArray(entry.quadRefs) || !entry.quadRefs.length ||
        !entry.quadRefs.every(ref=>Number.isInteger(ref) && ref>=0 && ref<snapshot.quads.length) ||
        !Object.keys(entry).every(key=>key==='quadRefs' ||
          ['id','type','reason','owner','setting','part','functionalText'].includes(key) && typeof entry[key]==='string'))
      return false;
    ids.add(entry.id);
    return true;
  };
  return (!Object.hasOwn(snapshot,'unsupported') ||
    Array.isArray(snapshot.unsupported) && snapshot.unsupported.every(validEntry)) &&
    (!Object.hasOwn(snapshot,'hidden') || Array.isArray(snapshot.hidden) && snapshot.hidden.every(group=>
      record(group) && Object.keys(group).length===3 && validId(group.id) && validId(group.label) &&
      Array.isArray(group.axioms) && group.axioms.every(validEntry)));
}

function inventoryTooLarge(inventory) {
  const serialized = JSON.stringify(inventory);
  return typeof serialized==='string' && Buffer.byteLength(serialized,'utf8')>maxInventoryBytes;
}

const entries = (inventory, category) => category==='unsupported' ? inventory?.unsupported ?? [] :
  (inventory?.hidden ?? []).flatMap(group=>group.axioms);

const referencedQuads = (entry, quads) => (entry.quadRefs ?? []).map(ref=>quads?.[ref]);

const namespace = 'urn:owlgred:axiom-inventory:';
const named = value => ({termType:'NamedNode',value});
const defaultGraph = {termType:'DefaultGraph',value:''};
// RDFLib labels the default graph with this internal document base. N3
// reports it as DefaultGraph. The original source label remains stored.
const rdfLibDocumentGraph = 'urn:owlgred:base#';
const quotedGraph = named(namespace+'quoted');
const xsdString = 'http://www.w3.org/2001/XMLSchema#string';
const langString = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#langString';

// Encode RDF 1.2 quoted terms and direction in an RDF 1.1 dataset for
// canonicalization. The saved source quads keep their original RDF/JS terms.
function canonicalInput(rows) {
  const blankNodes = new Map(), quotedTerms = new Map(), output = new Map();
  let nextBlank = 0;
  const blank = () => ({termType:'BlankNode',value:'b'+nextBlank++});
  const quad = (subject,predicate,object,graph) => {
    const row = {subject,predicate,object,graph};
    output.set(JSON.stringify(row),row);
  };
  function term(value) {
    switch (value?.termType) {
      case 'DefaultGraph': return defaultGraph;
      case 'NamedNode':
        return named(value.value.startsWith(namespace) ? namespace+'iri:'+value.value : value.value);
      case 'BlankNode':
        if (!blankNodes.has(value.value)) blankNodes.set(value.value,blank());
        return blankNodes.get(value.value);
      case 'Literal': {
        const lang = (value.language ?? '').toLowerCase();
        const datatype = value.datatype || (lang ? langString : xsdString);
        if (!value.direction) return {termType:'Literal',value:value.value,language:lang,datatype:named(datatype)};
        const parts = JSON.stringify([value.value,lang,datatype,value.direction]);
        return named(namespace+'literal:'+Buffer.from(parts,'utf8').toString('base64url'));
      }
      case 'Quad': {
        const parts = {subject:term(value.subject),predicate:term(value.predicate),
          object:term(value.object),graph:term(value.graph)};
        const key = JSON.stringify(parts);
        if (quotedTerms.has(key)) return quotedTerms.get(key);
        const node = blank();
        quotedTerms.set(key,node);
        for (const [role,part] of Object.entries(parts)) {
          quad(node,named(namespace+role),part.termType==='DefaultGraph' ?
            named(namespace+'default-graph') : part,quotedGraph);
        }
        return node;
      }
      default: throw new Error('Unsupported source term for axiom identity');
    }
  }
  for (const row of rows) {
    const graph = row.graph.termType==='NamedNode' && row.graph.value===rdfLibDocumentGraph
      ? defaultGraph : term(row.graph);
    quad(term(row.subject),term(row.predicate),term(row.object),graph);
  }
  return [...output.values()];
}

async function syncAxiomInventoryFingerprint(quads, signal) {
  const canonical = await rdfCanonize.canonize(canonicalInput(quads),{
    algorithm:'RDFC-1.0',maxWorkFactor:2,signal
  });
  return createHash('sha256').update(canonical).digest('hex');
}

async function entryIdentity(entry, quads, signal) {
  const rows = referencedQuads(entry,quads);
  if (!rows.length || !rows.every(row=>validQuad(row))) return null;
  return syncAxiomInventoryFingerprint(rows,signal);
}

async function prepareEntries(snapshot, signal) {
  const prepare = async entry => ({
    entry,fingerprint:await entryIdentity(entry,snapshot.quads,signal)
  });
  const unsupported = [];
  for (const entry of snapshot.unsupported ?? []) unsupported.push(await prepare(entry));
  const hidden = [];
  for (const group of snapshot.hidden ?? []) {
    const axioms = [];
    for (const entry of group.axioms) axioms.push(await prepare(entry));
    hidden.push({...group,axioms});
  }
  return {unsupported,hidden};
}

async function appendInventory(previous, provenance, incoming, prepared, signal) {
  const next = {
    ...previous,schemaVersion:1,revision:(previous?.revision ?? 0)+1,
    quads:[...(previous?.quads ?? [])]
  };
  const existingImport = provenance?.axiomInventoryDisabled ? null : provenance?.axiomInventory;
  const receipt = {unsupported:0,hidden:0,examples:[]};
  const known = {};
  for (const category of ['unsupported','hidden']) {
    const hasIncoming = category==='unsupported' ? prepared.unsupported.length :
      prepared.hidden.some(group=>group.axioms.length);
    if (!hasIncoming) continue;
    const identities = known[category] = new Set();
    for (const old of entries(previous,category)) {
      const identity = old.fingerprint ?? await entryIdentity(old,previous.quads,signal);
      if (identity) identities.add(identity);
    }
    for (const old of entries(existingImport,category)) {
      const identity = await entryIdentity(old,provenance.source?.sourceRdfQuads,signal);
      if (identity) identities.add(identity);
    }
  }

  const references = new Map();
  const remap = ref => {
    if (!references.has(ref)) {
      references.set(ref,next.quads.length);
      next.quads.push(incoming.quads[ref]);
    }
    return references.get(ref);
  };
  function add(record, category) {
    const {entry,fingerprint} = record;
    if (known[category].has(fingerprint)) return null;
    known[category].add(fingerprint);
    if (receipt.examples.length<12) {
      const {type,owner,reason} = entry;
      receipt.examples.push({type,reason,...(owner ? {owner} : {})});
    }
    receipt[category]++;
    const id = 'sync-axiom-'+next.revision+'-'+(receipt.unsupported+receipt.hidden);
    return {...entry,id,fingerprint,quadRefs:entry.quadRefs.map(remap)};
  }

  for (const record of prepared.unsupported) {
    const entry = add(record,'unsupported');
    if (entry) {
      if (next.unsupported===previous?.unsupported) next.unsupported = [...(previous?.unsupported ?? [])];
      next.unsupported.push(entry);
    }
  }
  for (const incomingGroup of prepared.hidden) {
    const added = incomingGroup.axioms.map(record=>add(record,'hidden')).filter(Boolean);
    if (!added.length) continue;
    if (next.hidden===previous?.hidden) next.hidden = [...(previous?.hidden ?? [])];
    const index = next.hidden.findIndex(group=>group.id===incomingGroup.id);
    if (index<0) next.hidden.push({...incomingGroup,axioms:added});
    else {
      const group = next.hidden[index];
      next.hidden[index] = {...group,axioms:[...group.axioms,...added]};
    }
  }
  return {next,receipt};
}

async function editableDiagram(userId, request) {
  const {diagramId,projectId,versionId} = request ?? {};
  if (![diagramId,projectId,versionId].every(validId)) {
    throw new Meteor.Error('owlgred-sync-inventory-scope','An active diagram, project and version are required.');
  }
  const scope = {_id:diagramId,projectId,versionId};
  if (!userId || !await is_project_version_admin(userId,scope)) {
    throw new Meteor.Error('owlgred-sync-inventory-denied','The sync inventory can be saved by an editor with access to this project version.');
  }
  return scope;
}

const revisionPath = inventoryField + '.revision';
const changedInventory = () => new Meteor.Error('owlgred-sync-inventory-stale',
  'The diagram or its inventory changed. Run sync again to save any remaining axioms.');
const sizeError = () => new Meteor.Error('owlgred-sync-inventory-size',
  'The sync inventory exceeds the storage limit. The previous inventory was kept.');

Meteor.methods({
  async 'owlgred.sync.axiomInventoryRevision'(request) {
    const scope = await editableDiagram(this.userId,request);
    const diagram = await Diagrams.findOneAsync(scope,{fields:{[revisionPath]:1}});
    if (!diagram) throw new Meteor.Error('owlgred-sync-inventory-scope','The diagram is outside the active project version.');
    return diagram[inventoryField]?.revision ?? 0;
  },

  async 'owlgred.sync.saveAxiomInventory'(request, expectedRevision, snapshot) {
    const scope = await editableDiagram(this.userId,request);
    if (inventoryTooLarge(snapshot)) throw sizeError();
    if (!validSnapshot(snapshot)) {
      throw new Meteor.Error('owlgred-sync-inventory-invalid','The sync inventory source or row references are invalid.');
    }
    const fields = {
      [inventoryField]:1,
      'owlGrEdImportSource.axiomInventory':1,
      'owlGrEdImportSource.axiomInventoryDisabled':1,
      'owlGrEdImportSource.source.sourceRdfQuads':1
    };
    const signal = AbortSignal.timeout(5000);
    let prepared;
    for (let attempt=0;attempt<3;attempt++) {
      const diagram = await Diagrams.findOneAsync(scope,{fields});
      if (!diagram) throw new Meteor.Error('owlgred-sync-inventory-scope','The diagram is outside the active project version.');
      const previous = diagram[inventoryField];
      const revision = previous?.revision ?? 0;
      if (!Number.isSafeInteger(expectedRevision) || expectedRevision<0 || expectedRevision>revision)
        throw changedInventory();

      // Appends can be reconciled against newer inventory revisions. The
      // guarded write ensures two syncs cannot overwrite each other's entries.
      let merged;
      try {
        signal.throwIfAborted();
        prepared ??= await prepareEntries(snapshot,signal);
        merged = await appendInventory(previous,diagram.owlGrEdImportSource,snapshot,prepared,signal);
      } catch {
        throw new Meteor.Error('owlgred-sync-inventory-identity',
          'The RDF identity of the inventory entries could not be verified. The previous inventory was kept.');
      }
      const {next,receipt} = merged;
      if (!receipt.unsupported && !receipt.hidden) return receipt;
      if (inventoryTooLarge(next)) throw sizeError();
      const guard = previous?.revision==null ? {$exists:false} : revision;
      const updated = await Diagrams.updateAsync({...scope,[revisionPath]:guard},
        {$set:{[inventoryField]:next}});
      if (updated===1) return receipt;
    }
    throw changedInventory();
  }
});
