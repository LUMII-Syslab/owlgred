import { HAS_KEY } from '../shared/classKeys_OWLGrEd.js';
import { PROPERTY_CHAIN_AXIOM } from '../shared/propertyChains_OWLGrEd.js';
import { INVERSE_OF, projectPropertyDisjointness, projectPropertyEquivalence } from '../shared/propertyDisjointness_OWLGrEd.js';
import { Interpreter } from '../../../../../client/lib/interpreter'

import { CompartmentTypes, Elements, ElementTypes, Projects } from '/imports/db/platform/collections'
import { Create_New_OWLGrEd_Element } from '../shared/OWLGrEd_Element.js';
import { readExistingDiagram } from '../sync/readExistingDiagram_OWLGrEd.js';
import {syncOntology, reviewSyncChanges, projectAttributeMultiplicities, normalizeClassExpression,
  projectAnonymousDisjointUnions, graphicalInverseRestrictions, hasSyncReviewAction,
  syncReviewFilterMetadata} from '../sync/syncOntology_OWLGrEd.js';
import {visualizeOntologySync} from '../sync/visualizeOntologySync_OWLGrEd.js';
import {buildSyncReport} from '../sync/syncReport_OWLGrEd.js';
import { DataFactory, Writer, Parser, Store } from 'n3';
import { functionalSyntaxToRdf } from './import_FunctionalSyntax_OWLGrEd.js';
import { reifiedStatements, legacyAxiomStatements, isPropertyAssertion,
  propertyCardinality, restoreRdfTerm, isBuiltInDatatype } from '../shared/qualifiersRdf12_OWLGrEd.js';
import { annotationPropertyEndpointName } from '../shared/annotationPropertyEndpoints_OWLGrEd.js';
import { buildImportAxiomInventory, importAxiomInventoryOptions, printImportAxiomInventory,
  sourceQuadKey } from './importAxiomInventory_OWLGrEd.js';
import { buildSyncAxiomInventory, shouldSaveSyncAxiomInventory,
  syncAxiomInventorySnapshot } from '../sync/syncAxiomInventory_OWLGrEd.js';
const { namedNode, literal, quad, blankNode } = DataFactory;

const RDF  = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL  = 'http://www.w3.org/2002/07/owl#';
const XSD  = 'http://www.w3.org/2001/XMLSchema#';
const SKOS = 'http://www.w3.org/2004/02/skos/core#';
const skosObjectProperties = new Set(['member', 'broader', 'exactMatch'].map(name => SKOS + name));

// const delay = ms => new Promise(res => setTimeout(res, ms));

Interpreter.customMethods({

  loadOntologyOwlgred: async function(){
	// let ontology = saveOntologyRDFlib();
	let ontology = saveOntologyN3();
	await visualizeOntology(ontology);
  }, 
  
  syncOntologyOwlgred: async function(){
	let ontology = saveOntologyN3();
	// await visualizeOntology(ontology);
  },
});

function currentUploadContext() {
  return {
    diagramId: Session.get('activeDiagram'),
    projectId: Session.get('activeProject'),
    versionId: Session.get('versionId')
  };
}

// Preserve geometry, compartment contents, and operation identity in the
// confirmation check. Array order can matter to an axiom or a line route.
function syncReviewSnapshot(proposal, settings) {
  return JSON.stringify([proposal.changes,proposal.ontology._graphics,proposal._syncContext,
    proposal.parameters,settings],(_key,value)=>{
    if (value instanceof Set) return [...value].sort();
    if (value instanceof Map) return [...value.entries()].sort(([a],[b])=>String(a).localeCompare(String(b)));
    return value && typeof value==='object' && !Array.isArray(value)
      ? Object.fromEntries(Object.keys(value).sort().map(key=>[key,value[key]])) : value;
  });
}

async function syncUploadedOntology(parse, ontologyName, syncParameters, context, reviewChanges) {
  if (!context.diagramId) return;
  const sameContext = () => Object.entries(currentUploadContext()).every(([key, value]) => context[key] === value);
  if (!sameContext()) throw new Error('The active diagram, project or version changed during the upload.');
  const ontology = projectAnonymousDisjointUnions(await parse());
  const readPlan = async () => {
    const [diagram,settings] = await Promise.all([
      readExistingDiagram(context),
      getImportParameters(context.projectId)
    ]);
    if (!sameContext()) throw new Error('The active diagram, project or version changed during synchronization.');
    return {proposal:syncOntology(diagram,ontology,syncParameters,settings),settings};
  };
  let {proposal,settings:importSettings} = await readPlan();
  let decisions;
  if (typeof reviewChanges==='function') {
    let refreshed = false;
    while (proposal.changes.some(change=>change.status==='review' && hasSyncReviewAction(change))) {
      const snapshot = syncReviewSnapshot(proposal,importSettings);
      const rows = proposal.changes.filter(change=>change.status==='review').map(change=>({
        id:change.id,title:change.title,description:change.description,reason:change.reason,
        reviewDelete:change.reviewDelete,reviewReplace:change.reviewReplace,reviewAdd:change.reviewAdd,
        forkReview:change.forkReview,groupReview:change.groupReview,propertyReview:change.propertyReview,
        factReview:change.factReview,annotationReview:change.annotationReview,boxReview:change.boxReview,
        identityReview:change.identityReview,namespaceReview:change.namespaceReview,reviewBlocker:change.reviewBlocker,
        ...syncReviewFilterMetadata(change)
      }));
      decisions = await reviewChanges(ontologyName,rows,{
        refreshed,prefixes:proposal._syncContext.oldPrefixes,
        plannedCount:proposal.changes.filter(change=>change.status==='planned').length
      });
      if (decisions==null || !sameContext()) return {status:'cancelled'};
      ({proposal,settings:importSettings} = await readPlan());
      if (snapshot===syncReviewSnapshot(proposal,importSettings)) break;
      decisions = undefined;
      refreshed = true;
    }
  }
  const reviewed = reviewSyncChanges(proposal,decisions);
  const saveInventory = shouldSaveSyncAxiomInventory(ontology, importSettings);
  let inventoryRevision, inventoryWarning;
  if (saveInventory) {
    try {
      inventoryRevision = await Meteor.callAsync('owlgred.sync.axiomInventoryRevision',context);
    } catch (error) {
      inventoryWarning = error.reason || 'Could not open the axiom inventory for this sync.';
    }
  }
  if (!sameContext()) throw new Error('The active diagram, project or version changed during the upload.');

  const boxDeletionDecisions = reviewed.changes.filter(change => change.deletionEvidence)
    .map(({iri, bucket, status, reason}) => ({iri, bucket, status, reason}));
  if (boxDeletionDecisions.length)
    console.info('OWLGrEd box deletion decisions', boxDeletionDecisions, reviewed.warnings);
  const namespaceDecisions = reviewed.changes.filter(change => change.category === 'namespace')
    .map(({field, status, description, reason}) => ({prefix: field, status, description, reason}));
  if (namespaceDecisions.length) console.info('OWLGrEd namespace decisions', namespaceDecisions);
  const classExpressionWarnings = reviewed.warnings?.filter(warning=>warning.code==='CLASS_EXPRESSION_DEFERRED');
  const classExpressionDecisions = reviewed.changes.filter(change=>change.category==='compartment' &&
      change.bucket==='classes' && change.field?.endsWith('ClassExpressions') && !change.approved)
    .map(({iri,field,operation,status,reason})=>({iri,field,operation,status,reason}));
  if (classExpressionDecisions.length || classExpressionWarnings?.length)
    console.info('OWLGrEd Class expression decisions', classExpressionDecisions, classExpressionWarnings);
  const result = await visualizeOntologySync(reviewed.ontology, importSettings, {
    execute: true,
    layout: {
      editor: Interpreter.editor,
      x: 200, y: 200,
      execute: (command, args) => Interpreter.execute(command, args)
    }
  });
  if (saveInventory && !result.aborted && sameContext()) {
    if (Number.isSafeInteger(inventoryRevision)) {
      try {
        const hasAxiomRows = ontology.anonymousDisjointUnions?.length || ontology.classEnumerationAxioms?.length ||
          ontology.classValueRestrictionAxioms?.length || ontology.anonymousClassAxioms?.length ||
          ontology.mixedDisjointClassGroups?.length || ontology.anonymousDisjointClassGroups?.length ||
          ontology.sourceRdfQuads.some(row=>[HAS_KEY,PROPERTY_CHAIN_AXIOM].includes(row.predicate.value) ||
          row.predicate.value===INVERSE_OF && row.subject.termType==='NamedNode' ||
          row.predicate.value===RDF+'type' && (row.object.termType==='BlankNode' ||
            row.object.value===OWL+'AllDisjointClasses') ||
          row.predicate.value===RDFS+'subClassOf' && row.subject.termType==='BlankNode' ||
          [OWL+'equivalentClass',OWL+'disjointWith'].includes(row.predicate.value) &&
            row.subject.termType==='BlankNode' && row.object.termType==='BlankNode');
        const diagram = await readExistingDiagram({...context,axiomAnnotationsOnly:!hasAxiomRows});
        const reviewedEquivalentGroups = reviewed.changes
          .filter(change=>change.field==='allEquivalentClasses' && change.previousStatus==='review')
          .map(change=>change.newValue ?? change.oldValue);
        const reviewedDifferentGroups = reviewed.changes
          .filter(change=>change.field==='allDifferent' && change.previousStatus==='review')
          .map(change=>change.newValue ?? change.oldValue);
        const reviewedSameGroups = reviewed.changes
          .filter(change=>change.field==='sameAsGroups' && change.previousStatus==='review')
          .map(change=>change.newValue ?? change.oldValue);
        const reviewedPropertyPairs = reviewed.changes
          .filter(change=>change.field==='disjointPropertyPair' && change.operation==='add' && change.previousStatus==='review')
          .map(change=>({bucket:change.bucket,members:change.newValue.disjointPair}));
        const reviewedEquivalentPropertyPairs = reviewed.changes
          .filter(change=>change.previousStatus==='review').flatMap(change=>{
            if (change.field==='equivalentPropertyComponent')
              return change.newValue.withheldPairs.map(members=>({bucket:change.bucket,members}));
            if (change.field==='equivalentPropertyPair' && change.operation==='add')
              return [{bucket:change.bucket,members:change.newValue.equivalentPair}];
            return [];
          });
        const reviewedSubPropertyPairs = reviewed.changes
          .filter(change=>change.field==='subPropertyPair' && change.operation==='add' && change.previousStatus==='review')
          .map(change=>({bucket:change.bucket,members:change.newValue.subPropertyPair}));
        const inventory = buildSyncAxiomInventory(ontology,importSettings,{
          diagram, datatypeName:getDatatypeLocalName, legacyQualifiers:importedLegacyQualifierNames(ontology),
          applied:result.applied, reviewedEquivalentGroups, reviewedDifferentGroups, reviewedSameGroups,
          reviewedPropertyPairs, reviewedEquivalentPropertyPairs, reviewedSubPropertyPairs
        });
        if (sameContext()) {
          const snapshot = syncAxiomInventorySnapshot(inventory,ontology);
          const saved = await Meteor.callAsync('owlgred.sync.saveAxiomInventory',context,inventoryRevision,snapshot);
          result.axiomInventory = {status:'saved',...saved};
        }
      } catch (error) {
        inventoryWarning = error.reason || error.message || 'Could not save the axiom inventory.';
      }
    }
    if (inventoryWarning) result.warnings.push('Axiom inventory additions could not be saved. '+inventoryWarning);
  }
  if (result.warnings?.length) console.warn('OWLGrEd sync', result.warnings, result.deferred, result.failures);
  if (sameContext()) Interpreter.showReportMsg(buildSyncReport(ontologyName, reviewed, result));
  return {...result, boxDeletionDecisions, namespaceDecisions};
}

async function loadOntololgyN3OWLGrEd(ontologyText, ontologyName, syncParameters = {},
    context = currentUploadContext(), contentType, reviewChanges) {
  return syncUploadedOntology(() => saveOntologyN3(ontologyText, contentType), ontologyName, syncParameters, context, reviewChanges);
}

async function loadOntololgyFunctionalSyntaxOWLGrEd(ontologyText, ontologyName, syncParameters = {},
    context = currentUploadContext(), reviewChanges) {
  return syncUploadedOntology(() => saveOntologyFunctionalSyntax(ontologyText), ontologyName, syncParameters, context, reviewChanges);
}

async function loadOntololgyRDFLibOWLGrEd(ontologyText, ontologyName, syncParameters = {},
    context = currentUploadContext(), contentType, reviewChanges) {
  return syncUploadedOntology(() => saveOntologyRDFlib(ontologyText, {contentType, includeSource: true}),
    ontologyName, syncParameters, context, reviewChanges);
}

async function importProjectOntology(parse, ontologyName, {projectId, versionId}) {
  const importSettings = await getImportParameters(projectId);
  const ontology = await parse(importSettings);
  const structure = await createOntologyStructure(ontology, importSettings);
  const diagramId = await Meteor.callAsync('importOntologyOWLGrEd',
    {projectId, versionId}, structure, ontologyName, importSettings);
  printImportAxiomInventory(structure.importAxiomInventory, structure, diagramId);
  return diagramId;
}

async function loadOntololgyFromProjectFunctionalSyntaxOWLGrEd(ontologyText, ontologyName,
    context = currentUploadContext()) {
  return importProjectOntology(settings => {
    const {unsupported, hidden} = importAxiomInventoryOptions(settings);
    return saveOntologyFunctionalSyntax(ontologyText, unsupported || hidden);
  }, ontologyName, context);
}

async function loadOntololgyFromProjectN3OWLGrEd(ontologyText, ontologyName, contentType,
    context = currentUploadContext()) {
  return importProjectOntology(() => saveOntologyN3(ontologyText, contentType), ontologyName, context);
}

async function loadOntololgyFromProjectRDFLibOWLGrEd(ontologyText, ontologyName, contentType,
    context = currentUploadContext()) {
  return importProjectOntology(() => saveOntologyRDFlib(ontologyText, {contentType, includeSource: true}),
    ontologyName, context);
}

async function saveOntologyRDFlib(ontologyText, options) {
  return options ? Meteor.callAsync('loadOwlRDFLib', ontologyText, options)
    : Meteor.callAsync('loadOwlRDFLib', ontologyText);
}

// async function loadOntololgyRDFLibOWLGrEd(ontologyText, ontologyName) {
  // const ontology = await saveOntologyRDFlib(ontologyText);
  // await visualizeOntology(ontology);
// }

// async function loadOntololgyRDFLibOWLGrEd(ontologyText){
	// let ontology = saveOntologyRDFlib(ontologyText);
// }

// async function saveOntologyRDFlib(ontologyText){
	// Meteor.call('loadOwlRDFLib', ontologyText, (err, result) => {
	  // if (err) {
		  // console.error('Error generating:', err);
		  // return;
		// }

		// visualizeOntology(result);

	// });
// }

function saveOntologyN3(ontologyText, contentType) {
  const parser = new Parser({format: contentType, formulaScopedBlankNodes: true});
  const quads = parser.parse(ontologyText);
  return createRdfImportStructure(quads, parser._prefixes);
}

function saveOntologyFunctionalSyntax(ontologyText, captureInventory = true) {
  const spans = captureInventory ? [] : null;
  const {quads, prefixes, declarationHints} = functionalSyntaxToRdf(ontologyText, spans ? {
    captureAxiom(node, statements) {
      spans.push({type:node.name,start:node.offset,end:node.end,keys:statements.map(sourceQuadKey)});
    }
  } : undefined);
  const structure = createRdfImportStructure(quads, prefixes, declarationHints);
  structure.sourceFunctionalSyntax = ontologyText;
  if (spans) structure.importAxiomSpans = spans;
  return structure;
}

function createRdfImportStructure(quads, prefixes, declarationHints = []) {
  const store = new Store(quads);
  store.addQuads(declarationHints);

	const ontologyQuads = store.getQuads(
	  null,
	  namedNode("http://www.w3.org/1999/02/22-rdf-syntax-ns#type"),
	  namedNode("http://www.w3.org/2002/07/owl#Ontology"),
	  null
	);


	const ontologyNode = ontologyQuads[0]?.subject;
	// if(ontologyNode.value && !prefixes[""]) prefixes[""] = ontologyNode.value;
	if(ontologyNode) prefixes= useOntologyPrefixAsDefault(prefixes, ontologyNode.value)

	let ontologyStructure = makeState(prefixes);

  const anonymousUnions = expandDisjointUnions(store, ontologyStructure);

	discoverEntitiesN3(store, ontologyStructure, prefixes)

	routeTriplesN3(store, ontologyStructure, prefixes)
  if (anonymousUnions.length) ontologyStructure.anonymousDisjointUnions = anonymousUnions
    .map(({members,...axiom})=>({...axiom,members:members.map(term=>{
      if (term.termType==='NamedNode') return {iri:term.value,text:expressionEntityName(term.value,prefixes)};
      return {text:serializeClassExpression(store,term,prefixes).text};
    })}));

	extendWithQualifierAnnotationsN3(store, ontologyStructure, prefixes)

	extendWithAnnotationsN3(store, ontologyStructure)

    captureAnnotatedOWL2AxiomsN3(store, ontologyStructure);
    recordUnknownOWL2PredicatesN3(store, ontologyStructure);


	// v0.10: Preserve the COMPLETE parsed RDF dataset as JSON-compatible RDF/JS
	// terms. This is a lossless source record, NOT a graphical axiom or an
	// instruction to replay stale data after a diagram is edited.
	const sourceTermV10 = t => {
		if (t.termType === 'Quad') return {termType: 'Quad',
			subject: sourceTermV10(t.subject), predicate: sourceTermV10(t.predicate),
			object: sourceTermV10(t.object), graph: sourceTermV10(t.graph)};
		if (t.termType === 'Literal') return {termType: 'Literal', value: t.value,
			language: t.language || '', datatype: t.datatype?.value || '',
			...(t.direction ? {direction: t.direction} : {})};
		return {termType: t.termType, value: t.value};
	};
	ontologyStructure.sourceRdfQuads = quads.map(q => ({
		subject:sourceTermV10(q.subject),
		predicate:sourceTermV10(q.predicate),
		object:sourceTermV10(q.object),
		graph:sourceTermV10(q.graph)
	}));

	// console.log("ontologyStructure3", ontologyStructure)

	return ontologyStructure
}

function expandDisjointUnions(store, state) {
  const anonymous = [];
  const type = namedNode(RDF + 'type');
  const owlClass = namedNode(OWL + 'Class');
  for (const statement of store.getQuads(null, namedNode(OWL + 'disjointUnionOf'), null, null)) {
    const {subject, object: list, graph, predicate} = statement;
    const members = readClassOperands(store, list, graph, true);
    store.removeQuad(statement);
    if (subject.termType !== 'NamedNode' || members.length < 2 ||
        members.some(term=>term.equals(subject)) ||
        !members.every(term => term.termType === 'NamedNode' || term.termType === 'BlankNode') ||
        new Set(members.map(term => term.id)).size !== members.length) {
      state.unprocessedAxioms.push({type: 'MalformedDisjointUnion', subject: subject.value,
        predicate: predicate.value, target: list.value, reason: 'Expected a named class and a list of distinct class expressions'});
      continue;
    }

    // Make undeclared named operands visible to the normal class importer.
    for (const term of [subject, ...members]) {
      if (term.termType === 'NamedNode') store.addQuad(term, type, owlClass, graph);
    }
    if (members.some(term=>term.termType==='BlankNode')) {
      anonymous.push({
        statement:[subject.value,predicate.value,list.value,graph.value],
        owner:subject.value,members
      });
      continue;
    }

    const union = blankNode();
    store.addQuad(subject, namedNode(OWL + 'equivalentClass'), union, graph);
    store.addQuad(union, type, owlClass, graph);
    store.addQuad(union, namedNode(OWL + 'unionOf'), list, graph);
    if (members.length === 2) {
      store.addQuad(members[0], namedNode(OWL + 'disjointWith'), members[1], graph);
    } else {
      const group = blankNode();
      store.addQuad(group, type, namedNode(OWL + 'AllDisjointClasses'), graph);
      store.addQuad(group, namedNode(OWL + 'members'), list, graph);
    }
  }
  return anonymous;
}


/** OWL2 owl:Axiom annotations with exact triple identity/provenance. */
function captureAnnotatedOWL2AxiomsN3(store, state) {
  const annPredicates = new Set([OWL + 'annotatedSource', OWL + 'annotatedProperty',
    OWL + 'annotatedTarget', RDF + 'type']);
  for (const q of store.getQuads(null, namedNode(RDF + 'type'), namedNode(OWL + 'Axiom'), null)) {
    const ax = q.subject;
    const one = pred => store.getQuads(ax, namedNode(pred), null, null)[0]?.object;
    const source = one(OWL + 'annotatedSource');
    const predicate = one(OWL + 'annotatedProperty');
    const target = one(OWL + 'annotatedTarget');
    if (!source || predicate?.termType !== 'NamedNode' || !target) continue;
    const term = t => ({termType:t.termType, value:t.value,
      ...(t.termType === 'Literal' ? {lang:t.language || null, dt:t.datatype?.value || null} : {})});
    const annotations = store.getQuads(ax, null, null, null)
      .filter(x => !annPredicates.has(x.predicate.value))
      .map(x => ({p:x.predicate.value, v:x.object.value,
        lang:x.object.language || null, dt:x.object.datatype?.value || null}));
    const record = {source:source.value, predicate:predicate.value, target:target.value,
      sourceTerm:term(source), targetTerm:term(target),
      axiomNode:ax.termType === 'BlankNode' ? '_:' + ax.value : ax.value,
      annotations};
    state.annotatedAxioms.push(record);
    const cls = state.classes[source.value];
    if (cls) (cls.axiomAnnotations ||= []).push(record);
  }
}

/** Auditable diagnostic for UNKNOWN owl: predicates; not a fake success marker.
 * Known OWL 2 RDF scaffolding is handled elsewhere. No claim that this ledger
 * alone is persisted or roundtrip-exportable; I5/I6 must verify that separately.
 */
function recordUnknownOWL2PredicatesN3(store, state) {
  const known = new Set([
    'imports','versionIRI','priorVersion','versionInfo','backwardCompatibleWith',
    'incompatibleWith','deprecated','equivalentClass','disjointWith',
    'disjointUnionOf','sameAs','differentFrom','oneOf','intersectionOf',
    'unionOf','complementOf','datatypeComplementOf','onDatatype','withRestrictions',
    'onProperty','someValuesFrom','allValuesFrom','hasValue','hasSelf',
    'minCardinality','maxCardinality','cardinality','minQualifiedCardinality',
    'maxQualifiedCardinality','qualifiedCardinality','onClass','onDataRange',
    'onDataType','members','distinctMembers','hasKey','propertyChainAxiom',
    'inverseOf','equivalentProperty','propertyDisjointWith','sourceIndividual',
    'assertionProperty','targetIndividual','targetValue',
    'annotatedSource','annotatedTarget','annotatedProperty'
  ]);
  const term = t => ({termType:t.termType, value:t.value,
    ...(t.termType === 'Literal' ? {lang:t.language || null, dt:t.datatype?.value || null} : {})});
  const related = (bn, visited = new Set()) => {
    if (bn.termType !== 'BlankNode' || visited.has(bn.value)) return [];
    visited.add(bn.value);
    const quads = [];
    for (const q of store.getQuads(bn, null, null, null)) {
      quads.push({subject:term(q.subject), predicate:term(q.predicate), object:term(q.object)});
      if (q.object.termType === 'BlankNode') quads.push(...related(q.object, visited));
    }
    return quads;
  };
  for (const q of store.getQuads(null, null, null, null)) {
    if (!q.predicate.value.startsWith(OWL)) continue;
    const local = q.predicate.value.slice(OWL.length);
    if (known.has(local)) continue;
    state.unprocessedAxioms.push({
      reason:'UNRECOGNIZED_OWL_PREDICATE_REQUIRES_REVIEW',
      subject:term(q.subject), predicate:q.predicate.value, object:term(q.object),
      blankNodeGraph:related(q.object)
    });
  }
}

function makeState(prefixes = {}) {
  return {
    prefixes,
    classes: {}, individuals: {}, objectProperties: {}, dataProperties: {}, annotationProperties: {}, dataTypes: {}, allDisjointClasses: [], allDisjointProperties: [], allDifferent: [],

    unprocessedAxioms: [],
    annotatedAxioms: [],
    negativeAssertionAnnotations: [],
    _usedQuadKeys: new Set(),
	

    isAnnotationProp: new Set(),
    isObjectProp: new Set(),
    isDataProp: new Set(),
	
	qualifierAnnotationProperty: 'http://lumii.lv/2011/1.0/extended#qualifier',
  };
}

// convert IRI to prefixed name ---
function iriToPrefixed(iri, prefixes = {}) {
  if (!iri || iri.startsWith('_:')) return iri;

  // Expand RDF/XML entity-style namespace usage:
  //   &Prefix;LocalName
  // or
  //   http://.../&Prefix;LocalName
  iri = iri.replace(/&([A-Za-z_][\w.-]*);([A-Za-z_][\w.-]*)/g, (full, entityPrefix, local) => {
    return prefixes[entityPrefix] ? prefixes[entityPrefix] + local : full;
  });

  // Try existing prefixes first
  for (const [prefix, base] of Object.entries(prefixes)) {
    if (iri.startsWith(base)) {
      const local = iri.slice(base.length);

      if (prefix === '' || prefix === ':') {
        return local || ':';
      }

      return `${prefix}:${local}`;
    }
  }

  // Split unknown IRI into namespace + local name
  const parts = splitNamespaceAndLocal(iri);
  if (!parts) return iri;

  const { namespace, local } = parts;

  // Reuse prefix if same namespace already exists under another key
  for (const [prefix, base] of Object.entries(prefixes)) {
    if (base === namespace) {
      return (prefix === '' || prefix === ':') ? local : `${prefix}:${local}`;
    }
  }

  // Auto-create new readable prefix from namespace
  const newPrefix = makePrefixFromNamespace(namespace, prefixes);
  prefixes[newPrefix] = namespace;

  return `${newPrefix}:${local}`;
}

function splitNamespaceAndLocal(iri) {
  if (!iri) return null;

  const hash = iri.lastIndexOf('#');
  if (hash !== -1 && hash < iri.length - 1) {
    return {
      namespace: iri.slice(0, hash + 1),
      local: iri.slice(hash + 1)
    };
  }

  const slash = iri.lastIndexOf('/');
  if (slash !== -1 && slash < iri.length - 1) {
    return {
      namespace: iri.slice(0, slash + 1),
      local: iri.slice(slash + 1)
    };
  }

  return null;
}

function makePrefixFromNamespace(namespace, prefixes) {
  let candidate = namespace
    .replace(/[\/#]+$/, '')
    .split(/[\/#]/)
    .pop()
    .replace(/\.(owl|rdf|ttl|xml)$/i, '')
    .replace(/[^A-Za-z0-9_-]/g, '') || 'ns';

  if (!/^[A-Za-z_]/.test(candidate)) {
    candidate = `ns_${candidate}`;
  }

  let prefix = candidate;
  let i = 1;
  while (Object.prototype.hasOwnProperty.call(prefixes, prefix)) {
    prefix = `${candidate}${i++}`;
  }

  return prefix;
}



// --- helper: parse an owl:Restriction blank node into a structured object ---
function parseRestriction(store, bn) {
  if (!bn || bn.termType !== 'BlankNode') return null;

  const getO = (pIri) => store.getQuads(bn, namedNode(pIri), null, null).map(q => q.object);
  const hasTypeRestriction = store.getQuads(bn, namedNode(RDF + 'type'), namedNode(OWL + 'Restriction'), null).length > 0;
  if (!hasTypeRestriction) return null;

  // --- handle onProperty and its inverse form ---
  let onProp = null;
  let inverse = false;
  const onPropObjs = getO(OWL + 'onProperty');
  if (onPropObjs.length) {
    const pTerm = onPropObjs[0];
    if (pTerm.termType === 'NamedNode') {
      onProp = pTerm.value;
    } else if (pTerm.termType === 'BlankNode') {
      const inv = store.getQuads(pTerm, namedNode(OWL + 'inverseOf'), null, null)[0]?.object;
      if (inv && inv.termType === 'NamedNode') {
        onProp = inv.value;
        inverse = true;  // <— mark inverseOf usage
      }
    }
  }

  // fillers
  const some = getO(OWL + 'someValuesFrom')[0];
  const all  = getO(OWL + 'allValuesFrom')[0];
  const hv   = getO(OWL + 'hasValue')[0];
  const hs   = getO(OWL + 'hasSelf')[0];

  // Cardinalities
  const minCard = getO(OWL + 'minCardinality')[0];
  const maxCard = getO(OWL + 'maxCardinality')[0];
  const card    = getO(OWL + 'cardinality')[0];
  const qMinCard = getO(OWL + 'minQualifiedCardinality')[0];
  const qMaxCard = getO(OWL + 'maxQualifiedCardinality')[0];
  const qCard    = getO(OWL + 'qualifiedCardinality')[0];

  const onClass     = getO(OWL + 'onClass')[0];
  const onDataRange = getO(OWL + 'onDataRange')[0];

  const lit2num = (lit) => (lit && lit.termType === 'Literal' ? Number(lit.value) : null);

  const restriction = {
    bnode: `_:${bn.value}`,
    onProperty: onProp,
    inverse,   // <— NEW FIELD
    // ObjectHasSelf has a boolean literal; false must not be treated as true.
    hasSelf: hs?.termType === 'Literal' ? (hs.value === 'true' || hs.value === '1') : null,

    // fillers (IRIs)
    someValuesFrom: some?.termType === 'NamedNode' ? some.value : null,
    allValuesFrom:  all?.termType === 'NamedNode'  ? all.value  : null,
    hasValue: hv
      ? (hv.termType === 'NamedNode'
          ? hv.value
          : { literal: hv.value, lang: hv.language || null, dt: hv.datatype?.value || null })
      : null,

    // unqualified cardinalities
    minCardinality: lit2num(minCard),
    maxCardinality: lit2num(maxCard),
    cardinality:    lit2num(card),

    // qualified cardinalities
    minQualifiedCardinality: lit2num(qMinCard),
    maxQualifiedCardinality: lit2num(qMaxCard),
    qualifiedCardinality:    lit2num(qCard),

    onClass:     onClass?.termType === 'NamedNode' ? onClass.value : null,
    onDataRange: onDataRange?.termType === 'NamedNode' ? onDataRange.value : null
  };

  return restriction;
}



// Run before individual discovery so schema references cannot become Object boxes.
function inferRdfSchema(rows, objects, state, pushType, named) {
  const classes = new Set(Object.keys(state.classes));
  const datatypes = new Set(Object.keys(state.dataTypes ?? {}));
  const datatype = iri => isBuiltInDatatype(iri) || datatypes.has(iri);
  const generic = new Map();
  const objectEvidence = new Set();
  const dataEvidence = new Set();
  const propertyRelations = new Map();
  const propertyRelationPredicates = new Set([RDFS + 'subPropertyOf', OWL + 'equivalentProperty', OWL + 'propertyDisjointWith']);
  const annotationKind = OWL + 'AnnotationProperty';
  const lexicalLabels = new Set(['prefLabel', 'altLabel', 'hiddenLabel'].map(name => SKOS + name));
  const classAxioms = new Set([RDFS + 'subClassOf', OWL + 'equivalentClass', OWL + 'disjointWith', OWL + 'complementOf']);
  const objectCharacteristics = new Set(['InverseFunctional', 'Transitive', 'Symmetric', 'Asymmetric',
    'Reflexive', 'Irreflexive'].map(name => OWL + name + 'Property'));
  const addClass = term => {
    if (term.termType === 'NamedNode' && !datatype(term.value)) classes.add(term.value);
  };
  const addObject = term => {
    if (term.termType === 'NamedNode') objectEvidence.add(term.value);
  };
  const keyOf = term => term.termType + ':' + term.value;
  const ontologyNodes = new Set(rows.filter(q => q.predicate.value === RDF + 'type' &&
    q.object.value === OWL + 'Ontology').map(q => keyOf(q.subject)));
  const outgoing = new Map();
  const incoming = new Map();
  for (const {subject, predicate, object} of rows) {
    const s = subject.value, p = predicate.value, o = object.value;
    if (object.termType === 'BlankNode') {
      const references = incoming.get(o) ?? [];
      references.push(subject);
      incoming.set(o, references);
      const targets = outgoing.get(keyOf(subject)) ?? [];
      targets.push(o);
      outgoing.set(keyOf(subject), targets);
    }
    if (classAxioms.has(p) && ![subject, object].some(t => t.termType === 'NamedNode' && datatype(t.value))) {
      addClass(subject);
      addClass(object);
    } else if (p === OWL + 'onClass' || p === OWL + 'hasKey') {
      addClass(p === OWL + 'onClass' ? object : subject);
    } else if ((p === RDFS + 'domain' && (state.objectProperties[s] || state.dataProperties[s])) ||
               (p === RDFS + 'range' && state.objectProperties[s])) {
      addClass(object);
    } else if (p === RDF + 'type' && o === RDF + 'Property' && subject.termType === 'NamedNode') {
      generic.set(s, subject);
    }
    if (skosObjectProperties.has(p) && (object.termType === 'NamedNode' || object.termType === 'BlankNode')) {
      addObject(predicate);
    }
    if (p === OWL + 'propertyChainAxiom' || p === OWL + 'inverseOf' || p === RDF + 'type' && objectCharacteristics.has(o)) {
      addObject(subject);
      if (p === OWL + 'inverseOf') addObject(object);
      if (p === OWL + 'propertyChainAxiom') {
        const seen = new Set();
        let cell = object;
        while (cell?.termType === 'BlankNode' && !seen.has(cell.value)) {
          seen.add(cell.value);
          if (Array.isArray(cell.elements)) { cell.elements.forEach(addObject); break; }
          for (const member of objects(cell, RDF + 'first')) addObject(member);
          cell = objects(cell, RDF + 'rest')[0];
        }
      }
    }
    if (p === OWL + 'propertyChainAxiom' && Array.isArray(object.elements)) object.elements.forEach(addObject);
    if (propertyRelationPredicates.has(p) && subject.termType === 'NamedNode' && object.termType === 'NamedNode') {
      for (const [left, right] of [[s, o], [o, s]]) {
        const neighbors = propertyRelations.get(left) ?? [];
        neighbors.push(right);
        propertyRelations.set(left, neighbors);
      }
    }
    if (p === OWL + 'onProperty') {
      if (objects(subject, OWL + 'onClass').length || objects(subject, OWL + 'hasSelf').length ||
          objects(subject, OWL + 'hasValue').some(t => t.termType !== 'Literal')) addObject(object);
      if (object.termType === 'NamedNode' && (objects(subject, OWL + 'onDataRange').length ||
          objects(subject, OWL + 'hasValue').some(t => t.termType === 'Literal'))) dataEvidence.add(o);
    }
    if (lexicalLabels.has(p) && !state.objectProperties[p] && !state.dataProperties[p]) {
      pushType(predicate, named(annotationKind));
    }
  }
  const propertyKinds = iri => [state.objectProperties[iri], state.dataProperties[iri], state.annotationProperties[iri]];
  for (const [evidence, bucket] of [[objectEvidence, state.objectProperties], [dataEvidence, state.dataProperties]]) {
    const queue = [...Object.keys(bucket), ...evidence];
    const visited = new Set();
    for (const iri of queue) {
      if (visited.has(iri)) continue;
      visited.add(iri);
      for (const neighbor of propertyRelations.get(iri) ?? []) {
        if (!generic.has(neighbor) || propertyKinds(neighbor).some(Boolean)) continue;
        evidence.add(neighbor);
        queue.push(neighbor);
      }
    }
  }
  const inspectEndpoint = (term, type, expressions) => term.termType === 'NamedNode' ? type(term.value) :
    term.termType === 'BlankNode' && expressions.some(iri => objects(term, iri).length);
  const unresolved = [];
  const candidates = [];
  for (const [iri, term] of generic) {
    if (propertyKinds(iri).some(Boolean)) continue;
    const domain = objects(term, RDFS + 'domain');
    const range = objects(term, RDFS + 'range');
    const hasClassDomain = domain.length && domain.every(t => inspectEndpoint(t,
      name => !datatype(name) && !propertyKinds(name).some(Boolean),
      ['unionOf', 'intersectionOf', 'complementOf', 'onProperty'].map(field => OWL + field)));
    if (hasClassDomain) domain.forEach(addClass);
    candidates.push({iri, term, hasClassDomain, range});
  }
  for (const {iri, term, hasClassDomain, range} of candidates) {
    const objectUse = objectEvidence.has(iri);
    const dataUse = dataEvidence.has(iri);
    const classRange = range.length && range.every(t => inspectEndpoint(t,
      name => classes.has(name), [OWL + 'complementOf', OWL + 'onProperty']));
    const datatypeRange = range.length && range.every(t => inspectEndpoint(t,
      datatype, [OWL + 'onDatatype', OWL + 'datatypeComplementOf']));
    if (!dataUse && (objectUse && !datatypeRange || hasClassDomain && classRange)) {
      pushType(term, named(OWL + 'ObjectProperty'));
    } else if (!objectUse && (dataUse && !classRange || hasClassDomain && (!range.length || datatypeRange))) {
      pushType(term, named(OWL + 'DatatypeProperty'));
    } else {
      unresolved.push(iri);
    }
  }
  for (const iri of objectEvidence) {
    if (!generic.has(iri) && !propertyKinds(iri).some(Boolean) && !dataEvidence.has(iri)) {
      pushType(named(iri), named(OWL + 'ObjectProperty'));
    }
  }
  for (const iri of classes) pushType(named(iri), named(OWL + 'Class'));
  if (unresolved.length) state.unsupportedGenericProperties = unresolved;

  // A blank resource owned only by ontology annotations is not an individual.
  const descendants = new Set();
  const pending = [...ontologyNodes].flatMap(key => outgoing.get(key) ?? []);
  for (const id of pending) {
    if (descendants.has(id)) continue;
    descendants.add(id);
    pending.push(...(outgoing.get('BlankNode:' + id) ?? []));
  }
  const shared = [...descendants].filter(id => incoming.get(id).some(term =>
    !ontologyNodes.has(keyOf(term)) && (term.termType !== 'BlankNode' || !descendants.has(term.value))));
  for (const id of shared) {
    if (descendants.delete(id)) shared.push(...(outgoing.get('BlankNode:' + id) ?? []));
  }
  return [...descendants].map(id => '_:' + id);
}

function discoverEntitiesN3(store, state, prefixes = {}) {
  const type = namedNode(RDF + 'type');

  const ensure = (bucket, iri, makeFn) => {
    if (!bucket[iri]) bucket[iri] = makeFn(iri);
    return bucket[iri];
  };

  const makeEntity = (iri, kind) => ({
    iri,
    prefixed: iriToPrefixed(iri, prefixes),
    label: null,
    annotations: [],
    kind
  });

  // Quick “kind” checks to avoid misclassifying subjects as individuals
  const isAlreadySchemaEntity = (iri) =>
    !!(state.classes[iri] || state.objectProperties[iri] || state.dataProperties[iri] ||
       state.annotationProperties[iri] || state.dataTypes?.[iri]);

  const makeDatatype = (iri) => ({
    ...makeEntity(iri, 'Datatype'),
    // fields used for OWL 2 datatype definitions
    base: null,                  // IRI of owl:onDatatype
    restrictions: [],            // [{ facet, value, dt, lang }]
    equivalentDatatypes: [],     // optional: if owl:equivalentClass to a named datatype
    disjointDatatypes: []        // (rare) if you later support these
  });

  const pushType = (s, o) => {
    if (s.termType !== 'NamedNode' || o.termType !== 'NamedNode') return;

    const sIri = s.value;
    // ODRL declares some SKOS relations as annotations. Use their SKOS object-property types.
    const oIri = skosObjectProperties.has(sIri) && o.value === OWL + 'AnnotationProperty'
      ? OWL + 'ObjectProperty' : o.value;

    if (oIri === OWL + 'Class' || oIri === RDFS + 'Class') {
      ensure(state.classes, sIri, iri => ({
        ...makeEntity(iri, 'Class'),
        superClasses: [],
        equivalentClasses: [],
        disjointWith: [],
        instances: [],
        dataProperties: [],
        objectProperties: [],
		restrictions: [],
		keys: [],
		complementOf: []
      }));
      return;
    }

    if (oIri === OWL + 'ObjectProperty') {
	  ensure(state.objectProperties, sIri, iri => ({
		...makeEntity(iri, 'ObjectProperty'),
		domain: [],
		range: [],
		characteristics: {},
		inverseOf: [] ,
		propertyChains: [],
		Qualifiers: []
	  }));
	  state.isObjectProp.add(sIri);
	  return;
	}

    if (oIri === OWL + 'DatatypeProperty') {
      ensure(state.dataProperties, sIri, iri => ({
        ...makeEntity(iri, 'DatatypeProperty'),
        domain: [],
        range: [],
        characteristics: {},
		Qualifiers: []
      }));
      state.isDataProp.add(sIri);
      return;
    }


    if (oIri === OWL + 'AnnotationProperty') {
      ensure(state.annotationProperties, sIri, iri => ({
        ...makeEntity(iri, 'AnnotationProperty'),
        domain: [],
        range: [],
		superProperties: []
      }));
      state.isAnnotationProp.add(sIri);
      return;
    }

    if (oIri === RDFS + 'Datatype' || oIri === OWL + 'Datatype') {
      if (!isBuiltInDatatype(sIri) && typeof state.dataTypes !== 'undefined') {
        ensure(state.dataTypes, sIri, makeDatatype);

      }
      return;
    }

    if (oIri === OWL + 'NamedIndividual') {
      ensure(state.individuals, sIri, iri => ({
        ...makeEntity(iri, 'Individual'), types: [], dataFacts: [], objFacts: []
      }));
      return;
    }

    if (oIri === RDF + 'Property' || oIri === OWL + 'AllDisjointClasses') return;

    // A named class assertion can give an existing schema IRI an individual view.
    const classAssertion = state.classes[oIri] || oIri === OWL + 'Thing' || oIri === OWL + 'Nothing' ||
      ![RDF, RDFS, OWL, XSD].some(namespace => oIri.startsWith(namespace));
    if (oIri !== OWL + 'Ontology' && (classAssertion || state.individuals[sIri] || !isAlreadySchemaEntity(sIri))) {
	  ensure(state.individuals, sIri, iri => ({
		...makeEntity(iri, 'Individual'),
		types: [],
		dataFacts: [],
		objFacts: []
	  }));

	  // If this type IRI is being used as a class, ensure a class bucket exists
	  if (!state.classes[oIri] && !state.objectProperties[oIri] && !state.dataProperties[oIri] &&
		  !state.annotationProperties[oIri] && !state.dataTypes?.[oIri]) {
		state.classes[oIri] = {
		  iri: oIri,
		  prefixed: iriToPrefixed(oIri, prefixes),
		  label: null,
		  annotations: [],
		  kind: 'Class',
		  superClasses: [],
		  equivalentClasses: [],
		  disjointWith: [],
		  instances: [],
		  dataProperties: [],
		  objectProperties: [],
		  restrictions: [],
		  keys: [],
		  complementOf: []
		};
	  }

	  if (!state.individuals[sIri].types.includes(oIri)) {
		state.individuals[sIri].types.push(oIri);
	  }

	  if (state.classes[oIri] && !state.classes[oIri].instances.includes(sIri)) {
		state.classes[oIri].instances.push(sIri);
	  }
	}
  };

  
	const schemaTypes = new Set([
	  OWL + 'Class',
	  RDFS + 'Class',
	  OWL + 'ObjectProperty',
	  OWL + 'DatatypeProperty',
	  OWL + 'AnnotationProperty',
	  OWL + 'NamedIndividual',
	  RDFS + 'Datatype',
	  OWL + 'Datatype'
	]);

	const propertyCharacteristicTypes = new Set([
	  OWL + 'FunctionalProperty',
	  OWL + 'InverseFunctionalProperty',
	  OWL + 'TransitiveProperty',
	  OWL + 'SymmetricProperty',
	  OWL + 'AsymmetricProperty',
	  OWL + 'ReflexiveProperty',
	  OWL + 'IrreflexiveProperty'
	]);

	const typeQuads = store.getQuads(
	  null,
	  type,
	  null,
	  null
	);

	// PASS 1: Register all schema entities first.
	for (const q of typeQuads) {
	  if (
		q.object.termType === 'NamedNode' &&
		schemaTypes.has(q.object.value)
	  ) {
		pushType(q.subject, q.object);
	  }
	}

  state.ontologyAnnotationBlankNodes = inferRdfSchema(store.getQuads(null, null, null, null),
    (term, iri) => store.getObjects(term, namedNode(iri), null), state, pushType, namedNode);

	// PASS 2: Process individual class memberships.
	for (const q of typeQuads) {
	  if (q.object.termType !== 'NamedNode') continue;

	  const typeIri = q.object.value;

	  // Already processed in pass 1.
	  if (schemaTypes.has(typeIri)) continue;

	  // Property characteristics are not class memberships.
	  if (propertyCharacteristicTypes.has(typeIri)) continue;

	  pushType(q.subject, q.object);
	}



  // Final cleanup: remove accidental `owl:NamedIndividual` types if any
  for (const ind of Object.values(state.individuals)) {
    ind.types = ind.types.filter(t => t !== OWL + 'NamedIndividual');
  }
  const rdfType = namedNode(RDF + "type");
  const nonEntitySubjects = new Set(['Ontology','AllDisjointClasses'].flatMap(kind=>
    store.getQuads(null,rdfType,namedNode(OWL+kind),null).map(q=>q.subject.id)));
  const unsupportedGeneric = new Set(state.unsupportedGenericProperties);
  // Include subjects that are not schema entities
  for (const q of store.getQuads(null, null, null, null)) {
	  const s = q.subject;
	  const o = q.object;

		  if (nonEntitySubjects.has(s.id)) continue;

	  if (s.termType === "NamedNode") {
		const sIri = s.value;
        if (unsupportedGeneric.has(sIri)) continue;

		// object might not be a NamedNode (Literal/BlankNode), so guard it
		const oIri = (o.termType === "NamedNode") ? o.value : null;

		// An RDF property declaration is not an individual assertion.
		if (q.predicate.equals(rdfType) && oIri === RDF + 'Property') continue;
		if (!isAlreadySchemaEntity(sIri) && !state.individuals[sIri]) {
		  state.individuals[sIri] = {
			...makeEntity(sIri, "Individual"),
			types: [],
			dataFacts: [],
			objFacts: []
		  };
		}
	  }
  }

  return state;
}


function readNegativeAssertion(store, node, graph) {
  const one = name => store.getObjects(node, namedNode(OWL + name), graph)[0];
  const subject = one('sourceIndividual');
  const property = one('assertionProperty');
  const target = one('targetIndividual') ?? one('targetValue');
  if (!['NamedNode', 'BlankNode'].includes(subject?.termType) ||
      !['NamedNode', 'BlankNode', 'Literal'].includes(target?.termType)) return null;
  if (property?.termType === 'NamedNode') return quad(subject, property, target, graph);
  if (property?.termType === 'BlankNode' && target.termType !== 'Literal') {
    const inverse = store.getObjects(property, namedNode(OWL + 'inverseOf'), graph)[0];
    if (inverse?.termType === 'NamedNode') return quad(target, inverse, subject, graph);
  }
  return null;
}

function routeTriplesN3(store, state, prefixes = {}) {
	
 const qAll = store.getQuads(null, null, null, null);

  // Register built-in annotation properties before processing.
  for (const iri of [
    RDFS + 'comment',
    RDFS + 'seeAlso',
    RDFS + 'isDefinedBy',
    OWL + 'versionInfo',
    OWL + 'versionIRI',
    OWL + 'priorVersion',
    OWL + 'backwardCompatibleWith',
    OWL + 'incompatibleWith',
    OWL + 'deprecated'
  ]) {
    state.isAnnotationProp.add(iri);
  }
  
  const quadKey = (q) => {
	  const termKey = (t) => `${t.termType}:${t.value}`;
	  return `${termKey(q.subject)} ${termKey(q.predicate)} ${termKey(q.object)}`;
	};

	const markQuad = (q) => {
	  state._usedQuadKeys.add(quadKey(q));
	};

	const markMatches = (s, p = null, o = null) => {
	  for (const q of store.getQuads(s, p, o, null)) {
		markQuad(q);
	  }
	};
	
	const ensureAnnotationProperty = (iri) => {
	  if (!state.annotationProperties[iri]) {
		state.annotationProperties[iri] = {
		  iri,
		  prefixed: iriToPrefixed(iri, prefixes),
		  label: null,
		  annotations: [],
		  kind: 'AnnotationProperty',
		  domain: [],
		  range: [],
		  superProperties: [],
		  Qualifiers: []
		};
	  }
	  state.isAnnotationProp.add(iri);
	  return state.annotationProperties[iri];
	};

	const STRUCTURAL_EXPR_PREDS = new Set([
	  RDF + 'type',
	  RDF + 'first',
	  RDF + 'rest',
	  RDFS + 'subClassOf',
	  RDFS + 'domain',
	  RDFS + 'range',
	  OWL + 'equivalentClass',
	  OWL + 'disjointWith',
	  OWL + 'complementOf',
	  OWL + 'intersectionOf',
	  OWL + 'unionOf',
	  OWL + 'oneOf',
	  OWL + 'members',
	  OWL + 'distinctMembers',
	  OWL + 'onProperty',
	  OWL + 'someValuesFrom',
	  OWL + 'allValuesFrom',
	  OWL + 'hasValue',
	  OWL + 'minCardinality',
	  OWL + 'maxCardinality',
	  OWL + 'cardinality',
	  OWL + 'minQualifiedCardinality',
	  OWL + 'maxQualifiedCardinality',
	  OWL + 'qualifiedCardinality',
	  OWL + 'onClass',
	  OWL + 'onDataRange',
	  OWL + 'inverseOf',
	  OWL + 'onDatatype',
	  OWL + 'withRestrictions',
	  OWL + 'propertyChainAxiom',
	  OWL + 'hasKey',
	  OWL + 'sourceIndividual',
	  OWL + 'assertionProperty',
	  OWL + 'targetIndividual',
	  OWL + 'targetValue'
	]);

	const markRdfList = (head, seen = new Set()) => {
	  if (!head || head.termType !== 'BlankNode' || seen.has(head.value)) return;
	  seen.add(head.value);

	  const firstQs = store.getQuads(head, namedNode(RDF + 'first'), null, null);
	  const restQs  = store.getQuads(head, namedNode(RDF + 'rest'), null, null);

	  for (const q of firstQs) {
		markQuad(q);
		markExpressionGraph(q.object, seen);
	  }
	  for (const q of restQs) {
		markQuad(q);
		if (q.object.termType === 'BlankNode') markRdfList(q.object, seen);
	  }
	};

	const markExpressionGraph = (term, seen = new Set()) => {
	  if (!term || term.termType !== 'BlankNode') return;
	  if (seen.has(term.value)) return;
	  seen.add(term.value);

	  const outgoing = store.getQuads(term, null, null, null);
	  for (const q of outgoing) {
		if (!STRUCTURAL_EXPR_PREDS.has(q.predicate.value)) continue;
		markQuad(q);

		if (
		  q.predicate.value === RDF + 'first' ||
		  q.predicate.value === RDF + 'rest' ||
		  q.predicate.value === OWL + 'intersectionOf' ||
		  q.predicate.value === OWL + 'unionOf' ||
		  q.predicate.value === OWL + 'oneOf' ||
		  q.predicate.value === OWL + 'members' ||
		  q.predicate.value === OWL + 'distinctMembers' ||
		  q.predicate.value === OWL + 'withRestrictions' ||
		  q.predicate.value === OWL + 'hasKey' ||
		  q.predicate.value === OWL + 'propertyChainAxiom'
		) {
		  if (q.object.termType === 'BlankNode') markRdfList(q.object, seen);
		  continue;
		}

		if (q.object.termType === 'BlankNode') {
		  markExpressionGraph(q.object, seen);
		}
	  }
	};

  const isDatatype = (iri) =>
    iri.startsWith(XSD) || iri === RDFS + 'Literal' || iri === RDF + 'langString' ||
    iri === RDF + 'PlainLiteral' || iri === OWL + 'real' || iri === OWL + 'rational';

  const ensureClass = (iri) => {
	if (typeof state.classes === 'undefined') return null;
    if (!state.classes[iri]) {
      state.classes[iri] = {
        iri,
        prefixed: iriToPrefixed(iri, prefixes),
        label: null,
        annotations: [],
        kind: 'Class',
        superClasses: [],
        equivalentClasses: [],
        disjointWith: [],
        instances: [],
        dataProperties: [],
        objectProperties: [],
        restrictions: [],
        keys: [],
        complementOf: []
      };
    }
    return state.classes[iri];
  };

  // make sure we can create a datatype bucket on-the-fly
  const ensureDatatype = (iri) => {
    if (typeof state.dataTypes === 'undefined') return null; // respect caller’s choice to omit datatypes
    if (!state.dataTypes[iri]) {
      state.dataTypes[iri] = {
        iri,
        prefixed: iriToPrefixed(iri, prefixes),
        label: null,
        annotations: [],
        kind: 'Datatype',
        base: null,
        restrictions: [],
        equivalentDatatypes: [],
        disjointDatatypes: []
      };
    }
    return state.dataTypes[iri];
  };

  // Ensure an individual bucket exists (local helper)
	const ensureIndividual = (iri) => {
	  if (!state.individuals[iri]) {
		state.individuals[iri] = {
		  iri,
		  prefixed: iriToPrefixed(iri, prefixes),
		  label: null,
		  annotations: [],
		  kind: 'Individual',
		  types: [],
		  dataFacts: [],
		  objFacts: []
		};
	  }
	  return state.individuals[iri];
	};

  const propBucket = (iri) => {
    let b = state.objectProperties[iri];
    if (b) {
      b.superProperties ||= [];
      b.equivalentProperties ||= [];
      b.disjointProperties ||= [];
      b.characteristics ||= {};
      b.domain ||= [];
      b.range ||= [];
	  b.inverseOf ||= [];
      b.propertyChains ||= [];
	  b.Qualifiers ||= [];
      return b;
    }
    b = state.dataProperties[iri];
    if (b) {
      b.superProperties ||= [];
      b.equivalentProperties ||= [];
      b.disjointProperties ||= [];
      b.characteristics ||= {};
      b.domain ||= [];
      b.range ||= [];
	  b.Qualifiers ||= [];
      return b;
    }
    // allow annotation properties to use same helpers where relevant
    b = state.annotationProperties[iri];
    if (b) {
	  b.superProperties ||= [];
      b.domain ||= [];
      b.range ||= [];
      return b;
    }
    return null;
  };

  const termKey = (t) =>
    (t && t.termType === 'BlankNode') ? ('_:' + t.value) : t?.value;

  const ontologySubjects = new Set(
    store.getQuads(null, namedNode(RDF + 'type'), namedNode(OWL + 'Ontology'), null)
      .map(q => termKey(q.subject))
  );

  
    // Remove a single pair of outer parentheses ONLY if they wrap the whole expression
  // (OWLGrEd text compartments want no outer "(...)")
  const stripOuterParens = (s) => {
    if (!s) return s;
    let t = String(s).trim();
    if (t.length < 2 || t[0] !== '(' || t[t.length - 1] !== ')') return t;

    let depth = 0;
    for (let i = 0; i < t.length; i++) {
      const ch = t[i];
      if (ch === '(') depth++;
      else if (ch === ')') depth--;
      // if we closed the first '(' before the last char, outer parens don't wrap whole expr
      if (depth === 0 && i < t.length - 1) return t;
    }
    // outer parens wrap the whole string
    return t.slice(1, -1).trim();
  };

  // Create (or reuse) an anonymous class bucket for a blank-node class expression.
  // Returns the synthetic IRI used as the class key.
  const ensureAnonClassForExpr = (bn, manExpr, classAxiomOperandOnly = false) => {
    const expr = stripOuterParens(manExpr);
    const retain = cls => {
      if (!classAxiomOperandOnly) delete cls.classAxiomOperandOnly;
      return cls.iri;
    };

    // Reuse an existing anonymous class if the same expression was already seen
    if (expr) {
      if (state.anonClassByExpr instanceof Map && state.anonClassByExpr.has(expr)) {
        const existingIri = state.anonClassByExpr.get(expr);
        const existing = state.classes[existingIri];
        if (existing) {
          (existing.equivalentClassExpressions ||= []);
          if (!existing.equivalentClassExpressions.includes(expr)) existing.equivalentClassExpressions.push(expr);
          return retain(existing);
        }
      }

      // Backward-safe fallback: scan existing classes (in case anonClassByExpr wasn't populated yet)
      for (const iri of Object.keys(state.classes)) {
        const c = state.classes[iri];
        if (!c) continue;
        if (c.prefixed === '' && Array.isArray(c.equivalentClassExpressions) && c.equivalentClassExpressions.includes(expr)) {
          if (state.anonClassByExpr instanceof Map) state.anonClassByExpr.set(expr, iri);
          return retain(c);
        }
      }
    }

    // Otherwise create a new anonymous class bucket keyed by this blank node
    const anonIri = `_:${bn.value}`;
    if (!state.classes[anonIri]) {
      state.classes[anonIri] = {
        iri: anonIri,
        classAxiomOperandOnly,
        prefixed: "",          // no printable name; shows as unnamed class in diagram
        label: null,
        comment: null,
        annotations: [],
        kind: 'Class',
        superClasses: [],
        equivalentClasses: [],
        disjointWith: [],
        restrictions: [],
        keys: [],
        objectProperties: [],
        dataProperties: [],
        complementOf: [],
        instances: []
      };
    }

    const cls = state.classes[anonIri];
    if (expr) {
      (cls.equivalentClassExpressions ||= []);
      if (!cls.equivalentClassExpressions.includes(expr)) cls.equivalentClassExpressions.push(expr);
      if (state.anonClassByExpr instanceof Map) state.anonClassByExpr.set(expr, anonIri);
    }

    return retain(cls);
  };


  // Inspect the Boolean operands even when a list is malformed. The
  // serializer still validates the complete expression before displaying it.
  const inspectClassExpression = (operand,get,followFillers = false) => {
    const expressions = [operand], seen = new Set(), seenLists = new Set();
    const enumerations = [];
    let hasRestriction = false, hasValueOrSelf = false, hasDataValue = false, inverseRestriction = false;
    while (expressions.length) {
      const term = expressions.pop();
      if (term.termType!=='BlankNode' || seen.has(term.value)) continue;
      seen.add(term.value);
      for (const row of get(term,'oneOf')) enumerations.push(row.object);
      const properties = get(term,'onProperty');
      if (properties.length) hasRestriction = true;
      if (properties.some(row=>row.object.termType==='BlankNode')) inverseRestriction = true;
      const values = get(term,'hasValue');
      if (get(term,'hasSelf').length || values.length) hasValueOrSelf = true;
      if (values.some(row=>row.object.termType==='Literal')) hasDataValue = true;
      for (const row of get(term,'complementOf')) expressions.push(row.object);
      if (followFillers) {
        for (const predicate of ['onClass','someValuesFrom','allValuesFrom'])
          for (const row of get(term,predicate)) expressions.push(row.object);
      }
      const lists = ['intersectionOf','unionOf'].flatMap(op=>get(term,op).map(row=>row.object));
      while (lists.length) {
        const cell = lists.pop();
        if (cell.termType==='Collection') {
          for (const item of cell.elements ?? []) expressions.push(item);
          continue;
        }
        if (!['BlankNode','NamedNode'].includes(cell.termType) || cell.value===RDF+'nil') continue;
        const key = cell.termType+':'+cell.value;
        if (seenLists.has(key)) continue;
        seenLists.add(key);
        for (const row of get(cell,'first',RDF)) expressions.push(row.object);
        for (const row of get(cell,'rest',RDF)) lists.push(row.object);
      }
    }
    return {enumerations,hasRestriction,hasValueOrSelf,hasDataValue,inverseRestriction};
  };

  const recordAnonymousClassAxiom = statement => {
    const {subject,predicate,object,graph} = statement;
    const operands = [subject,object].map(term=>term.termType==='NamedNode'
      ? {iri:term.value}
      : {text:term.termType==='BlankNode' ? serializeClassExpressionForUI(store,term,prefixes) : null});
    (state.anonymousClassAxioms ||= []).push({
      statement:[subject.value,predicate.value,object.value,graph.value],operands
    });
    return operands;
  };

  const routeClassExpression = (statement, owner, operand, field) => {
    const get = (term,predicate,namespace=OWL) => store.getQuads(term,namedNode(namespace+predicate),null,statement.graph);
    const scan = inspectClassExpression(operand,get);
    const {enumerations,hasRestriction} = scan;
    const {hasValueOrSelf:valueRestriction,hasDataValue,inverseRestriction} = hasRestriction
      ? inspectClassExpression(operand,get,true) : scan;
    const candidate = enumerations.length ? null : ['onClass','someValuesFrom','allValuesFrom']
      .flatMap(predicate=>get(operand,predicate))
      .map(row=>({row,lists:inspectClassExpression(row.object,get).enumerations}))
      .find(({lists})=>lists.length);
    if (!enumerations.length && !candidate && !valueRestriction && !inverseRestriction) return false;

    const filler = candidate?.row.object;
    const property = candidate && get(operand,'onProperty')[0]?.object;
    const dataProperty = property?.termType==='NamedNode' && !!state.dataProperties?.[property.value];
    const hasType = kind => store.getQuads(filler,namedNode(RDF+'type'),namedNode(kind),statement.graph).length;
    const isDataRange = filler && hasType(RDFS+'Datatype');
    if (candidate && candidate.row.predicate.value!==OWL+'onClass' && !hasType(OWL+'Class') &&
        property?.termType!=='BlankNode' && !state.objectProperties?.[property?.value]) {
      // Keep data enumerations on the existing data-range path.
      const lists = candidate.lists.map(head=>readClassOperands(store,head,statement.graph,true));
      const dataLists = lists.every(items=>
        items.length ? items.every(term=>term.termType==='Literal') : dataProperty);
      if (!valueRestriction && !inverseRestriction && (isDataRange || dataLists)) return false;
    }

    const cls = ensureClass(owner);
    const expression = enumerations.length || !candidate ? serializeClassExpressionForUI(store,operand,prefixes)
      : !dataProperty && !isDataRange && serializeClassExpression(store,operand,prefixes,new Set(),filler).text;
    // A disjointness row needs stable named members for import and sync.
    const rejectedDisjointEnumeration = field==='disjointClassExpressions' &&
      (candidate?.lists ?? enumerations).some(head=>{
        const items = readClassOperands(store,head,statement.graph,true);
        return !items.length || items.some(term=>term.termType!=='NamedNode');
      });
    const text = expression && !rejectedDisjointEnumeration ? stripOuterParens(expression) : null;
    const raw = text && inverseRestriction && field==='superClassExpressions' &&
      get(operand,'onProperty').some(row=>row.object.termType==='BlankNode') && parseRestriction(store,operand);
    const direct = raw?.inverse && raw.hasValue==null && raw.hasSelf==null &&
      [raw.someValuesFrom,raw.allValuesFrom,raw.onClass].some(Boolean);
    const inventoryField = valueRestriction || inverseRestriction ? 'classValueRestrictionAxioms' : 'classEnumerationAxioms';
    (state[inventoryField] ||= []).push({
      statement:[statement.subject.value,statement.predicate.value,statement.object.value,statement.graph.value],
      owner,field,text,restriction:!!candidate || hasRestriction || valueRestriction,hasDataValue,
      inverseRestriction,...(direct ? {graphicalRestriction:raw} : {})
    });
    if (text) {
      if (direct) {
        raw.inverseExpression = text;
        (cls.restrictions ||= []).push(raw);
      }
      else if (!(cls[field] ||= []).includes(text)) cls[field].push(text);
      if ((candidate || valueRestriction || inverseRestriction) && field==='superClassExpressions')
        (cls.superClassBlankExpressions ||= {})[operand.value] = text;
      if (candidate || hasRestriction || valueRestriction || inverseRestriction)
        (cls.classExpressionRestrictions ||= []).push(text);
      if (hasDataValue) (cls.dataValueExpressions ||= []).push(text);
    } else {
      (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression',
        subject:owner,predicate:statement.predicate.value});
    }
    return true;
  };

  const routeDisjointClassGroup = statement => {
    const get = (term,predicate) => store.getQuads(term,namedNode(OWL+predicate),null,statement.graph);
    const heads = get(statement.subject,'members');
    const terms = heads.length===1 ? readClassOperands(store,heads[0].object,statement.graph,true) : [];
    if (terms.length<2) {
      (state.unprocessedAxioms ||= []).push({type:'UnresolvedDisjointClassGroup',
        subject:statement.subject.value,predicate:statement.predicate.value});
      return;
    }

    const expressions = terms.map(term=>term.termType==='BlankNode'
      ? serializeClassExpressionForUI(store,term,prefixes) : null);
    const group = terms.some(term=>term.termType==='BlankNode') ? {
      statement:[statement.subject.value,statement.predicate.value,statement.object.value,statement.graph.value],
      operands:terms.map((term,index)=>term.termType==='NamedNode' ? {iri:term.value} : {text:expressions[index]})
    } : null;
    if (group) (state.anonymousDisjointClassGroups ||= []).push(group);
    const enumerated = terms.filter(term=>term.termType==='BlankNode' && get(term,'oneOf').length);
    if (!enumerated.length) {
      if (!terms.every((term,index)=>term.termType==='NamedNode' || expressions[index])) {
        (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression',
          subject:statement.subject.value,predicate:OWL+'members'});
        return;
      }
      const members = terms.map((term,index)=>{
        if (expressions[index]) return ensureAnonClassForExpr(term,expressions[index],true);
        ensureClass(term.value);
        return term.value;
      });
      if (new Set(members).size>=2 && !state.allDisjointClasses.some(group=>
        group.length===members.length && group.every(iri=>members.includes(iri))))
        state.allDisjointClasses.push(members);
      return;
    }

    const named = terms.filter(term=>term.termType==='NamedNode').map(term=>term.value).sort();
    const distinct = new Set(named);
    const operands = new Map();
    for (const operand of enumerated) {
      const list = get(operand,'oneOf');
      const individuals = list.length===1 ? readClassOperands(store,list[0].object,statement.graph,true) : [];
      if (!individuals.length || individuals.some(term=>term.termType!=='NamedNode')) continue;
      const expression = serializeClassExpressionForUI(store,operand,prefixes);
      if (expression) {
        const members = [...new Set(individuals.map(term=>term.value))].sort();
        operands.set(JSON.stringify(members),stripOuterParens(expression));
      }
    }
    const supported = named.length+enumerated.length===terms.length && distinct.size===named.length &&
      (named.length>=2 || enumerated.length>=2) && operands.size===enumerated.length &&
      named.every(iri=>!isBuiltInDatatype(iri) && !state.dataTypes[iri]);
    const enumerations = supported ? [...operands.values()] : [];
    if (group && enumerations.length) group.hasPairProjection = true;
    (state.mixedDisjointClassGroups ||= []).push({
      statement:[statement.subject.value,statement.predicate.value,statement.object.value,statement.graph.value],
      named:[...distinct],enumerations
    });
    if (!enumerations.length) {
      (state.unprocessedAxioms ||= []).push({type:'UnresolvedMixedDisjointClassGroup',
        subject:statement.subject.value,predicate:OWL+'members'});
      return;
    }

    for (const [index,iri] of named.entries()) {
      const cls = ensureClass(iri);
      const rows = cls.disjointClassExpressions ||= [];
      for (const text of enumerations) if (!rows.includes(text)) rows.push(text);
      for (const other of named.slice(index+1)) {
        if (!cls.disjointWith.includes(other)) cls.disjointWith.push(other);
      }
    }
  };

  const addDataSuperclassRestriction = (classIri, node) => {
    const get = predicate => store.getQuads(node,namedNode(OWL+predicate),null,null);
    const property = get('onProperty')[0]?.object;
    const qualifier = get('onDataRange')[0]?.object;
    const isDataProperty = property?.termType==='NamedNode' && state.dataProperties?.[property.value];
    const dataQuantifier = isDataProperty &&
      (get('someValuesFrom').length || get('allValuesFrom').length);
    const unqualifiedDataCardinality = isDataProperty &&
      ['minCardinality','maxCardinality','cardinality'].some(bound => get(bound).length);
    if (!qualifier && !dataQuantifier && !unqualifiedDataCardinality) return false;

    const cls = ensureClass(classIri);
    const text = serializeRestrictionManchester(store,node,prefixes,new Set(),true);
    if (!text) {
      (state.unprocessedAxioms ||= []).push({type:'UnresolvedDataRestriction',
        subject:classIri, predicate:RDFS+'subClassOf'});
      return true;
    }
    if (!(cls.superClassExpressions ||= []).includes(text)) cls.superClassExpressions.push(text);
    if ((qualifier || dataQuantifier) && !(cls.dataRangeRestrictions ||= []).includes(text)) {
      cls.dataRangeRestrictions.push(text);
    }
    if (isDataProperty && !dataQuantifier) {
      const restriction = parseRestriction(store,node);
      if (restriction) {
        const onDataRangeExpression = qualifier?.termType==='BlankNode'
          ? serializeDataRangeForUI(store,qualifier,prefixes) : null;
        (cls.restrictions ||= []).push({...restriction, onDataRangeExpression, redundantDataRangeText:text});
      }
    }
    return true;
  };

  const addSuperclassRestriction = (cls, node, restriction) => {
    const text = serializeClassExpressionForUI(store, node, prefixes);
    const expression = text && stripOuterParens(text);
    // These expressions have no corresponding restriction line or multiplicity.
    const unqualified = restriction.onClass === null && restriction.onDataRange === null &&
      [restriction.minCardinality, restriction.maxCardinality, restriction.cardinality]
        .some(value => value !== null);
    if (expression && (restriction.hasValue !== null || unqualified)) {
      const expressions = (cls.superClassExpressions ||= []);
      if (!expressions.includes(expression)) expressions.push(expression);
    } else {
      (cls.restrictions ||= []).push({...restriction, fallbackExpression: expression});
    }
  };


  // RDF blank nodes also encode lists, class expressions, and axiom metadata.
  // Only resource nodes used in individual positions become Object boxes.
  const reserved = iri => [RDF, RDFS, OWL, XSD].some(namespace => iri.startsWith(namespace));
  const schemaBlankNodes = new Set(state.ontologyAnnotationBlankNodes);
  delete state.ontologyAnnotationBlankNodes;
  const unsupportedGeneric = new Set(state.unsupportedGenericProperties);
  for (const {subject, predicate, object} of qAll) {
    if (subject.termType !== 'BlankNode') continue;
    if (predicate.value === RDF + 'type') {
      if (object.termType === 'NamedNode' && reserved(object.value) &&
          ![OWL + 'Thing', OWL + 'Nothing', OWL + 'NamedIndividual'].includes(object.value)) {
        schemaBlankNodes.add(termKey(subject));
      }
    } else if (reserved(predicate.value) &&
        ![OWL + 'sameAs', OWL + 'differentFrom', RDFS + 'label'].includes(predicate.value) &&
        !state.isAnnotationProp.has(predicate.value)) {
      schemaBlankNodes.add(termKey(subject));
    }
  }
  const individualTerm = term => term?.termType === 'NamedNode' ||
    (term?.termType === 'BlankNode' && !schemaBlankNodes.has(termKey(term)));
  for (const {subject, predicate, object} of qAll) {
    if (subject.termType !== 'BlankNode' || !individualTerm(subject)) continue;
    const isClassAssertion = predicate.value === RDF + 'type' &&
      (object.termType === 'NamedNode' || object.termType === 'BlankNode');
    if (isClassAssertion || !reserved(predicate.value) || predicate.value === RDFS + 'label' ||
        state.isAnnotationProp.has(predicate.value)) {
      ensureIndividual(termKey(subject));
    }
  }

  for (const {predicate, object} of qAll) {
    if (predicate.value === OWL + 'hasValue' && object.termType === 'BlankNode' && individualTerm(object)) {
      ensureIndividual(termKey(object));
    } else if (predicate.value === OWL + 'oneOf') {
      for (const member of parseRdfList(store, object)) {
        if (member.termType === 'BlankNode' && individualTerm(member)) ensureIndividual(termKey(member));
      }
    }
  }

  const disjointGroupNode = q=>JSON.stringify([q.subject.termType,q.subject.value,q.graph.value]);
  const disjointGroupNodes = new Set(qAll.filter(q=>q.predicate.value===RDF+'type' &&
    q.object.termType==='NamedNode' && q.object.value===OWL+'AllDisjointClasses').map(disjointGroupNode));
  for (const q of qAll) {
    const s = q.subject, p = q.predicate, o = q.object;
    const subjectKey = termKey(s);
    if (unsupportedGeneric.has(s.value) || unsupportedGeneric.has(p.value)) continue;
    if (p.value===RDF+'type' && o.termType==='NamedNode' && o.value===OWL+'AllDisjointClasses' &&
        ['NamedNode','BlankNode'].includes(s.termType)) {
      routeDisjointClassGroup(q);
      continue;
    }
    // Axiom-node annotations belong to the group, including when RDF uses a named node.
    if (disjointGroupNodes.size && p.value!==RDF+'type' && disjointGroupNodes.has(disjointGroupNode(q))) continue;
    const objectKey = termKey(o);
    if (s.termType === 'BlankNode' && state.individuals[subjectKey] &&
        p.value === RDF + 'type' && o.termType === 'NamedNode' &&
        o.value !== OWL + 'NamedIndividual') {
      const person = state.individuals[subjectKey];
      const cls = ensureClass(o.value);
      if (!person.types.includes(o.value)) person.types.push(o.value);
      if (cls && !cls.instances.includes(subjectKey)) cls.instances.push(subjectKey);
      continue;
    }

    // Labels
    if (p.value === RDFS + 'label' && individualTerm(s) && o.termType === 'Literal') {
      const tgt =
        state.classes[s.value] ||
        state.objectProperties[s.value] ||
        state.dataProperties[s.value] ||
        state.individuals[subjectKey] ||
        state.annotationProperties[s.value] ||
        state.dataTypes?.[s.value];
      if (tgt) {
          // Keep the historical display label, plus every original RDF label literal.
          // Do not collapse multiple languages or discard their datatype metadata.
          (tgt.labels ||= []).push({
            p: RDFS + 'label',
            v: o.value,
            lang: o.language || null,
            dt: o.datatype?.value || null
          });
		  tgt.label = o.value;
		  markQuad(q);
	  }
      const property = state.objectProperties[s.value];
      if (property) {
        const label = {p: p.value, v: o.value, lang: o.language || null, dt: o.datatype?.value || null};
        if (!property.annotations.some(a => a.p === label.p && a.v === label.v &&
            a.lang === label.lang && a.dt === label.dt)) property.annotations.push(label);
      }
      continue;
    }


    // Individual rdf:type to an anonymous class expression: :ind a [ ... ] .
    if (p.value === RDF + 'type' && o.termType === 'BlankNode' &&
        (s.termType==='NamedNode' || state.individuals[subjectKey])) {
      const man = serializeClassExpressionForUI(store, o, prefixes);
      const anonIri = man ? ensureAnonClassForExpr(o, man, true) : null;
      const get = (term,predicate,namespace=OWL) => store.getQuads(term,namedNode(namespace+predicate),null,q.graph);
      const {hasValueOrSelf,hasDataValue,inverseRestriction} = inspectClassExpression(o,get,true);
      if (anonIri && (hasValueOrSelf || inverseRestriction))
        Object.assign(state.classes[anonIri],{hasValueOrSelf,hasDataValue,inverseRestriction});
      (state.anonymousClassAssertions ||= []).push({
        iri:subjectKey,node:o.value,graph:q.graph.value,targetIri:anonIri,text:man,hasValueOrSelf,hasDataValue,inverseRestriction
      });
      if (man) {
        const ind = ensureIndividual(subjectKey);
        (ind.types ||= []);
        if (!ind.types.includes(anonIri)) ind.types.push(anonIri);
        const cls = state.classes[anonIri];
        if (cls) {
          (cls.instances ||= []);
          if (!cls.instances.includes(subjectKey)) cls.instances.push(subjectKey);
        }
      }
      continue;
    }

    // Class axioms

    // Class axioms where the SUBJECT is an anonymous class-expression bnode.
    // We materialize it as a no-name class bucket whose EquivalentClasses text contains the Manchester expression,
    // and then attach subclass axioms/restrictions to that bucket.
    if (p.value === RDFS + 'subClassOf' && s.termType === 'BlankNode') {
      const [{text:subjMan}] = recordAnonymousClassAxiom(q);
      if (!subjMan) {
        (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression', subject:s.value, predicate:p.value});
        continue;
      }
      const subjIri = ensureAnonClassForExpr(s, subjMan, true);
      const cls = state.classes[subjIri];
      cls.anonymousClassAxiomOperand = true;

      if (o.termType === 'NamedNode') {
        ensureClass(o.value);
        (cls.superClasses ||= []).push(o.value);
      } else if (o.termType === 'BlankNode') {
        if (addDataSuperclassRestriction(subjIri,o)) continue;
        const r = parseRestriction(store, o);
        if (r) {
          addSuperclassRestriction(cls, o, r);
        } else {
          const man = serializeClassExpressionForUI(store, o, prefixes);
          if (man) (cls.superClassExpressions ||= []).push(stripOuterParens(man));
        }
      }
      continue;
    }

    if (p.value===RDFS+'subClassOf' && s.termType==='NamedNode' &&
        o.termType==='BlankNode' && !isBuiltInDatatype(s.value) && !state.dataTypes?.[s.value] &&
        routeClassExpression(q,s.value,o,'superClassExpressions')) continue;

    if (p.value===RDFS+'subClassOf' && s.termType==='NamedNode' &&
        o.termType==='BlankNode' && !state.dataTypes?.[s.value] &&
        addDataSuperclassRestriction(s.value,o)) continue;

    // A blank filler cannot be drawn as a Restriction line. Keep the full
    // axiom on its named Class, including the qualifier of a cardinality.
    if (p.value === RDFS + 'subClassOf' && s.termType === 'NamedNode' &&
        o.termType === 'BlankNode' && !state.dataTypes?.[s.value] &&
        ['someValuesFrom', 'allValuesFrom', 'onClass'].some(predicate => store.getQuads(o, namedNode(OWL + predicate), null, null)
          .some(statement => statement.object.termType === 'BlankNode'))) {
      const cls = ensureClass(s.value);
      const man = serializeClassExpressionForUI(store, o, prefixes);
      if (man) {
        const expression = stripOuterParens(man);
        (cls.superClassExpressions ||= []).push(expression);
        (cls.superClassBlankExpressions ||= {})[o.value] = expression;
      }
      else (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression', subject:s.value, predicate:p.value});
      continue;
    }

    if (p.value === RDFS + 'subClassOf' && s.termType === 'NamedNode') {
	  const cls = state.classes[s.value];
	  if (cls) {
		if (o.termType === 'NamedNode') {
		  cls.superClasses.push(o.value);
		} else if (o.termType === 'BlankNode') {
		  // Prefer restriction parsing (used for graphical restrictions/multiplicities)
		  const r = parseRestriction(store, o);
		  if (r) {
			addSuperclassRestriction(cls, o, r);
		  } else {
			// Otherwise try full class-expression import (intersection/union/oneOf/complement/restriction-as-text)
			const man = serializeClassExpressionForUI(store, o, prefixes);
			if (man) (cls.superClassExpressions ||= []).push(stripOuterParens(man));
			else {
              (cls.restrictions ||= []).push({ bnode: `_:${o.value}`, raw: true });
              (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression', subject:s.value, predicate:p.value});
            }
		  }
		}
	  }
	  continue;
	}


      // Assign named datatype definitions before the Class equivalence path
      // consumes either orientation of owl:equivalentClass.
      if (p.value===OWL+'equivalentClass' || p.value===RDFS+'range') {
        const left = s.termType==='NamedNode' && state.dataTypes?.[s.value];
        const right = p.value===OWL+'equivalentClass' && o.termType==='NamedNode' && state.dataTypes?.[o.value];
        const datatype = left || right;
        if (datatype) {
          const range = left ? o : s;
          if (p.value===OWL+'equivalentClass' && range.termType==='NamedNode') {
            if (!(datatype.equivalentDatatypes ||= []).includes(range.value))
              datatype.equivalentDatatypes.push(range.value);
          } else {
            recordImportedDataRange(state,datatype,'definitionExpression',
              serializeDataRangeForUI(store,range,prefixes),p.value);
          }
          continue;
        }
      }

      // Both RDF directions of EquivalentClasses(A, ObjectComplementOf(B))
      // identify the same binary graphic. Resolve it before the anonymous
      // expression path so reversed triples do not create an extra Class.
      const equivalent = p.value === OWL + 'equivalentClass';
      const disjoint = p.value === OWL + 'disjointWith';
      const expressionField = equivalent ? 'equivalentClassExpressions' : 'disjointClassExpressions';
      const named = s.termType === 'NamedNode' ? s : o.termType === 'NamedNode' ? o : null;
      const expression = s.termType === 'BlankNode' ? s : o.termType === 'BlankNode' ? o : null;
      if ((equivalent || disjoint) && named && expression &&
          !isBuiltInDatatype(named.value) && !state.dataTypes?.[named.value] &&
          routeClassExpression(q,named.value,expression,expressionField)) continue;
      const direct = p.value === OWL + 'complementOf' &&
        s.termType === 'NamedNode' && o.termType === 'NamedNode' &&
        state.classes[s.value] && state.classes[o.value];
      const complement = direct ? o.value :
        equivalent && named && expression ? getComplementTargetIri(store, expression) : null;
      if (named && complement && named.value !== complement && !isBuiltInDatatype(named.value) && !isBuiltInDatatype(complement) &&
          !state.dataTypes?.[named.value] && !state.dataTypes?.[complement]) {
        const left = ensureClass(named.value), right = ensureClass(complement);
        if (left.iri !== right.iri && !left.complementOf?.includes(right.iri) &&
            !right.complementOf?.includes(left.iri))
          (left.complementOf ||= []).push(right.iri);
        continue;
      }

      // In either RDF orientation these symmetric axioms belong to the
      // named Class. A separate anonymous box would duplicate that owner.
      if (named && expression && (equivalent || disjoint) &&
          !isBuiltInDatatype(named.value) && !state.dataTypes?.[named.value]) {
        const cls = ensureClass(named.value);
        const field = expressionField;
        const man = serializeClassExpressionForUI(store, expression, prefixes);
        if (man) {
          const text = stripOuterParens(man);
          if (!(cls[field] ||= []).includes(text)) cls[field].push(text);
        } else {
          (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression', subject:named.value, predicate:p.value});
        }
        continue;
      }

      if ((equivalent || disjoint) &&
          s.termType === 'BlankNode' && o.termType === 'BlankNode') {
        const [{text:left},{text:right}] = recordAnonymousClassAxiom(q);
        if (!left || !right) {
          (state.unprocessedAxioms ||= []).push({type:'UnresolvedClassExpression', subject:s.value, predicate:p.value});
          continue;
        }
        const source = ensureAnonClassForExpr(s, left, true);
        const target = ensureAnonClassForExpr(o, right, true);
        state.classes[source].anonymousClassAxiomOperand = true;
        state.classes[target].anonymousClassAxiomOperand = true;
        const field = equivalent ? 'equivalentClasses' : 'disjointWith';
        if (!state.classes[source][field].includes(target)) state.classes[source][field].push(target);
        continue;
      }

	  // Extended equivalentClass handling: capture complement-of expressions
	  if (p.value === OWL + 'equivalentClass') {
		// Case A: :NamedClass owl:equivalentClass _:bn  (we already had a subset of this block)
		if (s.termType === 'NamedNode') {
		  const cls = state.classes[s.value];
		  if (cls) {
			if (o.termType === 'NamedNode') {
			  // keep existing behavior
			  (cls.equivalentClasses ||= []).push(o.value);
			} else if (o.termType === 'BlankNode') {
			  // Try complement-of on the BN
			  const target = getComplementTargetIri(store, o);
			  if (target) {
				(cls.complementOf ||= []).push(target);
			  } else {
				// Try full class-expression import for text compartments
				const man = serializeClassExpressionForUI(store, o, prefixes);
						if (man) (cls.equivalentClassExpressions ||= []).push(stripOuterParens(man));
				// else ignore/keep raw
			  }
			}
		  }
		  continue;
		}

		// Case B: _:bn owl:equivalentClass :NamedClass
		if (o.termType === 'NamedNode') {
		  // Ensure class bucket exists (in case it wasn't typed earlier)
		  const tgtIri = o.value;
		  const cls = state.classes[tgtIri] || (state.classes[tgtIri] = {
			iri: tgtIri,
			prefixed: iriToPrefixed(tgtIri, prefixes),
			label: null,
			annotations: [],
			kind: 'Class',
			superClasses: [],
			equivalentClasses: [],
			disjointWith: [],
			instances: [],
			dataProperties: [],
			objectProperties: [],
			restrictions: [],
			keys: [],
			complementOf: []
		  });

		  if (s.termType === 'BlankNode') {
			const target = getComplementTargetIri(store, s);
			if (target) {
			  (cls.complementOf ||= []).push(target);
			} else {
			  const man = serializeClassExpressionForUI(store, s, prefixes);
			  if (man) (cls.equivalentClassExpressions ||= []).push(stripOuterParens(man));
			}
		  } else if (s.termType === 'NamedNode') {
			// symmetric equivalentClass named↔named
			(cls.equivalentClasses ||= []).push(s.value);
		  }
		  continue;
		}
	  }
    
if ((p.value === OWL + 'equivalentClass' || p.value === OWL + 'disjointWith') &&
        s.termType === 'NamedNode' && o.termType === 'NamedNode') {
      const cls = state.classes[s.value];
      if (cls) {
        const key = p.value.endsWith('equivalentClass') ? 'equivalentClasses' : 'disjointWith';
        cls[key].push(o.value);
      }
      continue;
    }


// DisjointWith with anonymous class expressions: keep as Manchester text (no graph links)
if (p.value === OWL + 'disjointWith') {
  // :A owl:disjointWith _:bnExpr
  if (s.termType === 'NamedNode' && o.termType === 'BlankNode') {
    const cls = state.classes[s.value];
    if (cls) {
      const man = serializeClassExpressionForUI(store, o, prefixes);
      if (man) (cls.disjointClassExpressions ||= []).push(stripOuterParens(man));
    }
    continue;
  }

  // _:bnExpr owl:disjointWith :A  (OWL disjointWith is symmetric, import onto the named class)
  if (o.termType === 'NamedNode' && s.termType === 'BlankNode') {
    const cls = state.classes[o.value];
    if (cls) {
      const man = serializeClassExpressionForUI(store, s, prefixes);
      if (man) (cls.disjointClassExpressions ||= []).push(stripOuterParens(man));
    }
    continue;
  }
}

	
	// Class keys where SUBJECT is an anonymous class-expression bnode
	if (p.value === OWL + 'hasKey' && s.termType === 'BlankNode') {
	  const subjMan = serializeClassExpressionForUI(store, s, prefixes);
	  if (!subjMan) continue;
	  const subjIri = ensureAnonClassForExpr(s, subjMan, true);
	  const cls = state.classes[subjIri];

	  const items = parseRdfList(store, o);
	  const parsed = items
		.map(t => parseKeyItem(store, t, state))
		.filter(x => x && typeof x.iri === 'string');

	  if (parsed.length > 0) {
		(cls.keys ||= []).push(parsed);

		// Light ensure: create buckets for mentioned properties so later code can enrich them
		for (const it of parsed) {
		  if (it.kind === 'object' || (it.kind === null && !state.dataProperties[it.iri])) {
			if (!state.objectProperties[it.iri]) {
			  state.objectProperties[it.iri] = {
				iri: it.iri,
				prefixed: iriToPrefixed(it.iri, prefixes),
				label: null,
				annotations: [],
				kind: 'ObjectProperty',
				domain: [],
				range: [],
				characteristics: {},
				superProperties: [],
				equivalentProperties: [],
				disjointProperties: [],
				inverseOf: [],
				propertyChains: [],
				Qualifiers: []
			  };
			}
			state.isObjectProp.add?.(it.iri);
		  }
		  if (it.kind === 'data') {
			if (!state.dataProperties[it.iri]) {
			  state.dataProperties[it.iri] = {
				iri: it.iri,
				prefixed: iriToPrefixed(it.iri, prefixes),
				label: null,
				annotations: [],
				kind: 'DatatypeProperty',
				domain: [],
				range: [],
				characteristics: {},
				Qualifiers: []
			  };
			}
			state.isDataProp.add?.(it.iri);
		  }
		}
	  }
	  continue;
	}

// Class keys: :C owl:hasKey ( propExpr1 propExpr2 ... )
	if (p.value === OWL + 'hasKey' && s.termType === 'NamedNode') {
	  // Ensure class bucket exists even if no prior rdf:type owl:Class
	  if (!state.classes[s.value]) {
		state.classes[s.value] = {
		  iri: s.value,
		  prefixed: iriToPrefixed(s.value, prefixes),
		  label: null,
		  annotations: [],
		  kind: 'Class',
		  superClasses: [],
		  equivalentClasses: [],
		  disjointWith: [],
		  instances: [],
		  dataProperties: [],
		  objectProperties: [],
		  restrictions: [],
		  keys: [],
		  Qualifiers: []
		};
	  }

	  const cls = state.classes[s.value];
	  const items = parseRdfList(store, o);
	  const parsed = items
		.map(t => parseKeyItem(store, t, state))
		.filter(x => x && typeof x.iri === 'string');

	  if (parsed.length > 0) {
		(cls.keys ||= []).push(parsed);

		// Light ensure: create buckets for mentioned properties so later code can enrich them
		for (const it of parsed) {
		  if (it.kind === 'object' || (it.kind === null && !state.dataProperties[it.iri])) {
			// assume object if unknown; make OP bucket if missing
			if (!state.objectProperties[it.iri]) {
			  state.objectProperties[it.iri] = {
				iri: it.iri,
				prefixed: iriToPrefixed(it.iri, prefixes),
				label: null,
				annotations: [],
				kind: 'ObjectProperty',
				domain: [],
				range: [],
				characteristics: {},
				superProperties: [],
				equivalentProperties: [],
				disjointProperties: [],
				inverseOf: [],
				propertyChains: [],
				Qualifiers: []
			  };
			}
			state.isObjectProp.add?.(it.iri);
		  }
		  if (it.kind === 'data') {
			if (!state.dataProperties[it.iri]) {
			  state.dataProperties[it.iri] = {
				iri: it.iri,
				prefixed: iriToPrefixed(it.iri, prefixes),
				label: null,
				annotations: [],
				kind: 'DatatypeProperty',
				domain: [],
				range: [],
				characteristics: {},
				Qualifiers: []
			  };
			}
			state.isDataProp.add?.(it.iri);
		  }
		}
	  }
	  continue;
	}


    // Property hierarchy
    if (p.value === RDFS + 'subPropertyOf' && s.termType === 'NamedNode' && o.termType === 'NamedNode') {
      const pb = propBucket(s.value);
      if (pb) (pb.superProperties ??= []).push(o.value);
      continue;
    }
    if (p.value === OWL + 'equivalentProperty' && s.termType === 'NamedNode' && o.termType === 'NamedNode') {
      const pb = propBucket(s.value);
      if (pb) pb.equivalentProperties.push(o.value);
      continue;
    }
    if (p.value === OWL + 'propertyDisjointWith' && s.termType === 'NamedNode' && o.termType === 'NamedNode') {
      const pb = propBucket(s.value);
      if (pb) pb.disjointProperties.push(o.value);
      continue;
    }
	
	
	// Domains / Ranges
    if (p.value === RDFS + 'domain' && s.termType === 'NamedNode') {
      // Named class domain
      if (o.termType === 'NamedNode') {
        if (state.objectProperties[s.value]) state.objectProperties[s.value].domain.push(o.value);
        if (state.dataProperties[s.value])   state.dataProperties[s.value].domain.push(o.value);
        const annotationProperty = state.isAnnotationProp.has(s.value)
          ? ensureAnnotationProperty(s.value) : null;
        annotationProperty?.domain.push(o.value);

        // An annotation property domain is an arbitrary IRI.
        if (annotationProperty &&
            !state.objectProperties[s.value] && !state.dataProperties[s.value]) continue;
        const cls = ensureClass(o.value);
        if (state.isObjectProp.has(s.value)) cls.objectProperties.push(s.value);
        if (state.isDataProp.has(s.value))   cls.dataProperties.push(s.value);

        continue;
      }

      // Anonymous class-expression domain
      if (o.termType === 'BlankNode') {
        if (state.isAnnotationProp.has(s.value) &&
            !state.objectProperties[s.value] && !state.dataProperties[s.value]) continue;
        const man = serializeClassExpressionForUI(store, o, prefixes);
        if (man) {
          const anonIri = ensureAnonClassForExpr(o, man);

          if (state.objectProperties[s.value]) state.objectProperties[s.value].domain.push(anonIri);
          if (state.dataProperties[s.value])   state.dataProperties[s.value].domain.push(anonIri);

          const cls = state.classes[anonIri];
          if (cls) {
            if (state.isObjectProp.has(s.value)) cls.objectProperties.push(s.value);
            if (state.isDataProp.has(s.value))   cls.dataProperties.push(s.value);
          }
        }
        continue;
      }

      continue;
    }
	
    if (p.value === RDFS + 'range' && s.termType === 'NamedNode') {
      // ObjectProperty range: named class OR anonymous class expression
      if (state.objectProperties[s.value]) {
        if (o.termType === 'NamedNode') {
          state.objectProperties[s.value].range.push(o.value);

          // ensure class exists even without explicit declaration axiom
          const cls = ensureClass(o.value);
          cls.objectProperties.push(s.value);

        } else if (o.termType === 'BlankNode') {
          const man = serializeClassExpressionForUI(store, o, prefixes);
          if (man) {
            const anonIri = ensureAnonClassForExpr(o, man);
            state.objectProperties[s.value].range.push(anonIri);
            const cls = state.classes[anonIri];
            if (cls) cls.objectProperties.push(s.value);
          }
        }
      }
	  
      // Named ranges also introduce their datatype if it is undeclared.
      const dataProperty = state.dataProperties[s.value];
      if (dataProperty && o.termType === 'NamedNode') ensureDatatype(o.value);

      // For annotation properties, range can be Class/IRI/Literal
      if (state.isAnnotationProp.has(s.value) && o.termType === 'NamedNode') {
        ensureAnnotationProperty(s.value).range.push(o.value);
      }
      continue;
    }


    // Property characteristics
    if (p.value === RDF + 'type' && s.termType === 'NamedNode') {
      const localName = o.value.startsWith(OWL) ? o.value.slice(OWL.length) : o.value;
      if (state.objectProperties[s.value] && localName.endsWith('Property') &&
          localName !== 'AnnotationProperty' && localName !== 'DatatypeProperty' && localName !== 'ObjectProperty') {
        state.objectProperties[s.value].characteristics[localName] = true;
      }
      if (state.dataProperties[s.value] && localName.endsWith('Property') &&
          localName !== 'AnnotationProperty' && localName !== 'DatatypeProperty' && localName !== 'ObjectProperty') {
        state.dataProperties[s.value].characteristics[localName] = true;
      }
      continue;
    }

	// Object property inverses
	if (p.value === OWL + 'inverseOf' && s.termType === 'NamedNode' && o.termType === 'NamedNode') {
	  // Mark as object properties for any downstream logic
	  state.isObjectProp.add(s.value);
	  state.isObjectProp.add(o.value);

	  // Store symmetric inverse links
	  if(s.value && state.objectProperties[s.value])state.objectProperties[s.value].inverseOf.push(o.value);
	  if(o.value && state.objectProperties[o.value])state.objectProperties[o.value].inverseOf.push(s.value);
	  continue;
	}


	// Property chain axioms: :superProp owl:propertyChainAxiom ( ...list... )
	if (p.value === OWL + 'propertyChainAxiom' && s.termType === 'NamedNode') {
	  // ensure the super property bucket exists as OP
	  const superProp = propBucket(s.value) ||
		(state.objectProperties[s.value] = {
		  iri: s.value,
		  prefixed: iriToPrefixed(s.value, prefixes),
		  label: null,
		  annotations: [],
		  kind: 'ObjectProperty',
		  domain: [],
		  range: [],
		  characteristics: {},
		  superProperties: [],
		  equivalentProperties: [],
		  disjointProperties: [],
		  inverseOf: [],
		  propertyChains: [],
		  Qualifiers: []
		});

	  state.isObjectProp.add(s.value);

	  // read the list and map items (support [owl:inverseOf :p] nodes)
	  const items = parseRdfList(store, o);
	  const chain = items
		.map(t => parseChainItem(store, t))
		.filter(x => x && typeof x.iri === 'string');

	  if (chain.length > 0) {
		// store the chain that implies this super property
		superProp.propertyChains.push(chain);

		// also mark each mentioned IRI as an object property bucket (light ensure)
		for (const it of chain) {
		  propBucket(it.iri) || (state.objectProperties[it.iri] = {
			iri: it.iri,
			prefixed: iriToPrefixed(it.iri, prefixes),
			label: null,
			annotations: [],
			kind: 'ObjectProperty',
			domain: [],
			range: [],
			characteristics: {},
			superProperties: [],
			equivalentProperties: [],
			disjointProperties: [],
			inverseOf: [],
			propertyChains: [],
			Qualifiers: []
		  });
		  state.isObjectProp.add(it.iri);
		}
	  }
	  continue;
	}

    // Annotation assertions (now include datatypes as possible targets)
    if (state.isAnnotationProp.has(p.value) && s.termType === 'NamedNode') {
      const tgt =
        state.classes[s.value] ||
        state.objectProperties[s.value] ||
        state.dataProperties[s.value] ||
        state.individuals[s.value] ||
        state.annotationProperties[s.value] ||
        state.dataTypes?.[s.value];
      if (tgt) (tgt.annotations ||= []).push({
        p: p.value,
        ...(o.termType === 'NamedNode' ? {iri: o.value} : {}),
        v: o.termType === 'Literal' ? o.value : o.value,
        lang: o.language,
        dt: o.datatype?.value
      });
      continue;
    }

    // Datatype base (owl:onDatatype)
    if (p.value === OWL + 'onDatatype' && s.termType === 'NamedNode' && o.termType === 'NamedNode') {
      const dtb = ensureDatatype(s.value);
      if (dtb) dtb.base = o.value;
      continue;
    }

    // Datatype restrictions list (owl:withRestrictions) for named datatypes (rare but easy to support)
    if (p.value === OWL + 'withRestrictions' && s.termType === 'NamedNode' && state.dataTypes?.[s.value]) {
      const dtb = ensureDatatype(s.value);
      if (dtb) {
        const items = parseRdfList(store, o);
        dtb.restrictions ||= [];
        for (const rTerm of items) {
          if (!rTerm || rTerm.termType !== 'BlankNode') continue;
          const quads = store.getQuads(rTerm, null, null, null);
          for (const q2 of quads) {
            const facet = XSD_FACET_TO_MANCHESTER[q2.predicate.value];
            if (!facet) continue;
            const vTxt = (q2.object.termType === 'Literal') ? literalToManchester(q2.object, prefixes)
                       : (q2.object.termType === 'NamedNode') ? iriToPrefixed(q2.object.value, prefixes)
                       : null;
            if (vTxt) {
              dtb.restrictions.push({ facet, value: vTxt });
              break;
            }
          }
        }
      }
      continue;
    }

	//  owl:AllDisjointProperties / owl:AllDifferent ---
    if (p.value === RDF + 'type' &&
        s.termType === 'BlankNode' && o.termType === 'NamedNode' &&
        (o.value === OWL + 'AllDisjointProperties' || o.value === OWL + 'AllDifferent')) {

      // OWL 2 uses owl:members for DifferentIndividuals; OWL 1 also used
      // owl:distinctMembers. Accept both without duplicating an equivalent
      // group if both appear on the same AllDifferent axiom node.
      const listPredicates = (o.value === OWL + 'AllDifferent')
        ? [OWL + 'members', OWL + 'distinctMembers']
        : [OWL + 'members'];
      const seenGroupsOnAxiom = new Set();
      for (const predIri of listPredicates) {
        for (const { object: head } of store.getQuads(s, namedNode(predIri), null, null)) {
          const terms = parseRdfList(store, head);
          const iris = [];
          for (const t of terms) {
            if (o.value === OWL + 'AllDifferent' ? !individualTerm(t) : t.termType !== 'NamedNode') continue;
            iris.push(termKey(t));
            if (o.value === OWL + 'AllDifferent') ensureIndividual(termKey(t));
          }
          if (new Set(iris).size < 2) continue;
          const groupKey = JSON.stringify([...new Set(iris)].sort());
          if (seenGroupsOnAxiom.has(groupKey)) continue;
          seenGroupsOnAxiom.add(groupKey);
          if (o.value === OWL + 'AllDisjointProperties') {
            state.allDisjointProperties.push(iris);
          } else if (o.value === OWL + 'AllDifferent') {
            state.allDifferent.push(iris);
          }
        }
      }
      continue;
    }


	// Negative property assertions (reified as a bnode)
	// _:n a owl:NegativePropertyAssertion ;
	//     owl:sourceIndividual :s ;
	//     owl:assertionProperty :p ;
	//     (owl:targetIndividual :o | owl:targetValue "lit"^^dt ) .
	if (p.value === RDF + 'type' &&
		s.termType === 'BlankNode' &&
		o.termType === 'NamedNode' &&
		o.value === OWL + 'NegativePropertyAssertion') {

	  const assertion = readNegativeAssertion(store, s, q.graph);
	  if (!assertion) continue;
	  const {subject, predicate, object} = assertion;
      if (!individualTerm(subject) || (object.termType !== 'Literal' && !individualTerm(object))) continue;

	  // Annotations stay attached to the negative axiom.
	  const annotations = store.getQuads(s, null, null, q.graph)
	    .filter(row => row.predicate.value === RDFS + 'comment' ||
	      row.predicate.value === RDFS + 'label' || state.isAnnotationProp.has(row.predicate.value))
	    .map(row => ({p: row.predicate.value, v: row.object.value,
	      lang: row.object.language || null, dt: row.object.datatype?.value || null}));
	  const individual = ensureIndividual(termKey(subject));
	  const fact = {p: predicate.value, negative: true, annotations, axiomNode: '_:' + s.value};
	  const target = individualTerm(object) ? termKey(object) :
	    {value: object.value, lang: object.language || null, dt: object.datatype?.value || null};
	  if (individualTerm(object)) {
        ensureIndividual(target);
        individual.objFacts.push({...fact, object: target});
      }
	  else individual.dataFacts.push({...fact, ...target});
	  if (annotations.length) state.negativeAssertionAnnotations.push({
	    source: termKey(subject), property: predicate.value, target, negative: true, annotations
	  });
	  continue;
	}
	const structuralPreds = new Set([
		RDF  + 'type',
		RDFS + 'subClassOf',
		RDFS + 'subPropertyOf',
		RDFS + 'domain',
		RDFS + 'range',
		OWL  + 'equivalentClass',
		OWL  + 'equivalentProperty',
		OWL  + 'disjointWith',
		OWL  + 'propertyDisjointWith',
		OWL  + 'inverseOf',
		OWL  + 'propertyChainAxiom',
		OWL  + 'hasKey',
		OWL  + 'sameAs',
		OWL  + 'differentFrom',
		OWL  + 'unionOf',
		OWL  + 'intersectionOf',
		OWL  + 'complementOf',
		OWL  + 'oneOf'
	  ]);

	
    if ((p.value === OWL + 'sameAs' || p.value === OWL + 'differentFrom') &&
        individualTerm(s) && individualTerm(o)) {
      const person = ensureIndividual(subjectKey);
      ensureIndividual(objectKey);
      if (!person.objFacts.some(fact => fact.p === p.value && fact.object === objectKey)) {
        person.objFacts.push({p:p.value, object:objectKey, negative:false});
      }
      const field = p.value === OWL + 'sameAs' ? 'sameAs' : 'differentFrom';
      person[field] ||= [];
      if (!person[field].includes(objectKey)) person[field].push(objectKey);
      continue;
    }

	// Positive individual property assertions:
	// :Anna :studentName "Anna" .
	// :Anna :takes :CS .
	if (
	  state.individuals[subjectKey] &&
	  !structuralPreds.has(p.value) && !state.isAnnotationProp.has(p.value)
	) {
	  const ind = ensureIndividual(subjectKey);

	  // Data property assertion
	  if (o.termType === 'Literal') {
		// If property was declared as owl:DatatypeProperty, use it.
		// If it was not declared, infer it as a data property because object is Literal.
		if (!state.dataProperties[p.value]) {
		  state.dataProperties[p.value] = {
			iri: p.value,
			prefixed: iriToPrefixed(p.value, prefixes),
			label: null,
			annotations: [],
			kind: 'DatatypeProperty',
			domain: [],
			range: [],
			characteristics: {},
			Qualifiers: []
		  };
		}

		state.isDataProp.add(p.value);

		ind.dataFacts ||= [];
		ind.dataFacts.push({
		  p: p.value,
		  value: o.value,
		  lang: o.language || null,
		  dt: o.datatype?.value || null,
		  negative: false
		});

		continue;
	  }

	  // Object property assertion
	  if (individualTerm(o)) {
		// If property was declared as owl:ObjectProperty, use it.
		// If it was not declared, infer it as object property because object is NamedNode.
		if (!state.objectProperties[p.value]) {
		  state.objectProperties[p.value] = {
			iri: p.value,
			prefixed: iriToPrefixed(p.value, prefixes),
			label: null,
			annotations: [],
			kind: 'ObjectProperty',
			domain: [],
			range: [],
			characteristics: {},
			superProperties: [],
			equivalentProperties: [],
			disjointProperties: [],
			inverseOf: [],
			propertyChains: [],
			Qualifiers: []
		  };
		}

		state.isObjectProp.add(p.value);

		// Make sure target individual exists
		ensureIndividual(objectKey);

		ind.objFacts ||= [];
		ind.objFacts.push({
		  p: p.value,
		  object: objectKey,
		  negative: false
		});

		continue;
	  }
	}

	// Built-in annotation property IRIs (in addition to declared ones)
	const builtInAnnProps = [
	  RDFS + 'comment', RDFS + 'seeAlso', RDFS + 'isDefinedBy',
	  OWL  + 'versionInfo', OWL + 'versionIRI', OWL + 'priorVersion',
	  OWL  + 'backwardCompatibleWith', OWL + 'incompatibleWith', OWL + 'deprecated'
	];

	// Annotation assertion on a named subject.
	// If predicate is built-in OR declared annotation property OR custom undeclared,
	// treat it as an annotation property and keep the assertion.
	if (s.termType === 'NamedNode') {
	   if (ontologySubjects.has(termKey(s))) {
		continue; // ontology annotation, do not create instance box
	  }
	  const isKnownAnn =
		state.isAnnotationProp.has(p.value) || builtInAnnProps.includes(p.value);

	  // Skip structural predicates here; they are handled elsewhere
	  
	  const isKnownObjectOrDataProperty =
	  state.isObjectProp.has(p.value) ||
	  state.isDataProp.has(p.value) ||
	  !!state.objectProperties[p.value] ||
	  !!state.dataProperties[p.value];

	  if ((isKnownAnn || !structuralPreds.has(p.value)) && !isKnownObjectOrDataProperty) {
		if (!isKnownAnn) {
		  ensureAnnotationProperty(p.value);
		}

		const entity =
		  state.classes[s.value] ||
		  state.objectProperties[s.value] ||
		  state.dataProperties[s.value] ||
		  state.annotationProperties[s.value] ||
		  state.dataTypes?.[s.value] ||
		  state.individuals[s.value] ||
		  ensureIndividual(s.value);

		entity.annotations.push({
		  p: p.value,
          ...(o.termType === 'NamedNode' ? {iri: o.value} : {}),
		  v: o.termType === 'Literal' ? o.value : o.value,
		  dt: o.termType === 'Literal' ? (o.datatype ? o.datatype.value : null) : undefined,
		  lang: o.termType === 'Literal' ? (o.language || null) : undefined
		});
		continue;
	  }
	}
  }

  // Fill missing endpoints from asserted endpoints on named inverse properties
  // before choosing owl:Thing. Stage the updates so property order has no effect.
  const inverseEndpoints = [];
  for (const property of Object.values(state.objectProperties)) {
    if (!property.inverseOf?.length) continue;
    for (const [endpoint, opposite] of [['domain', 'range'], ['range', 'domain']]) {
      if (property[endpoint]?.length) continue;
      const classes = new Set(property.inverseOf.flatMap(iri => state.objectProperties[iri]?.[opposite] ?? []));
      if (classes.size) inverseEndpoints.push({property, endpoint, classes: [...classes]});
    }
  }
  for (const {property, endpoint, classes} of inverseEndpoints) {
    property[endpoint] = classes;
    for (const iri of classes) {
      const properties = ensureClass(iri).objectProperties;
      if (!properties.includes(property.iri)) properties.push(property.iri);
    }
  }

  // Default missing domains/ranges to owl:Thing only when needed

  // Object properties:
  // if no domain -> owl:Thing
  // if no range  -> owl:Thing
  for (const prop of Object.values(state.objectProperties)) {
    prop.domain ||= [];
    prop.range ||= [];

    if (prop.domain.length === 0) {
      prop.domain.push(OWL + 'Thing');

      const owlThingClass = ensureClass(OWL + 'Thing');
      if (!owlThingClass.objectProperties.includes(prop.iri)) {
        owlThingClass.objectProperties.push(prop.iri);
      }
    }

    if (prop.range.length === 0) {
      prop.range.push(OWL + 'Thing');

      const owlThingClass = ensureClass(OWL + 'Thing');
      if (!owlThingClass.objectProperties.includes(prop.iri)) {
        owlThingClass.objectProperties.push(prop.iri);
      }
    }
  }

  // Data properties:
  // if no domain -> owl:Thing
  for (const prop of Object.values(state.dataProperties)) {
    prop.domain ||= [];

    // All range axioms apply together. Keep a single named range in its
    // original slot and use the existing expression slot for intersections.
    const ranges = store.getObjects(namedNode(prop.iri),namedNode(RDFS+'range'),null);
    const namedRanges = [...new Set(ranges.filter(term=>term.termType === 'NamedNode').map(term=>term.value))];
    for (const iri of namedRanges) ensureDatatype(iri);
    if (ranges.length && namedRanges.length === 1 && ranges.every(term=>term.termType === 'NamedNode')) {
      prop.range = namedRanges;
    } else if (ranges.length) {
      const operands = ranges.map(term=>serializeDataRangeForUI(store,term,prefixes));
      const expression = operands.every(Boolean) ? [...new Set(operands)].join(' and ') : null;
      prop.range = [];
      recordImportedDataRange(state,prop,'rangeExpression',expression,RDFS+'range');
    }

    if (prop.domain.length === 0) {
      prop.domain.push(OWL + 'Thing');

      const owlThingClass = ensureClass(OWL + 'Thing');
      if (!owlThingClass.dataProperties.includes(prop.iri)) {
        owlThingClass.dataProperties.push(prop.iri);
      }
    }
  }

  // De-dup arrays
  const dedup = (arr) => Array.from(new Set(arr));
  for (const m of [state.objectProperties, state.dataProperties, state.annotationProperties]) {
    for (const iri of Object.keys(m)) {
      const b = m[iri]; if (!b) continue;
      b.superProperties      = dedup(b.superProperties || []);
      b.equivalentProperties = dedup(b.equivalentProperties || []);
      b.disjointProperties   = dedup(b.disjointProperties || []);
      b.domain               = dedup(b.domain || []);
      b.range                = dedup(b.range || []);
	  if (m === state.objectProperties) {
        b.inverseOf = dedup(b.inverseOf || []);
		// dedup chains by JSON signature
		if (Array.isArray(b.propertyChains)) {
			const sig = new Set();
			b.propertyChains = b.propertyChains.filter(chain => {
			  const key = JSON.stringify(chain);
			  if (sig.has(key)) return false;
			  sig.add(key);
			  return true;
			});
		}
      }
    }
  }

  // const dedup = (arr) => Array.from(new Set(arr));

	// for (const iri of Object.keys(state.classes)) {
	  // const c = state.classes[iri]; if (!c) continue;
	  // c.superClasses      = dedup(c.superClasses || []);
	  // c.equivalentClasses = dedup(c.equivalentClasses || []);
	  // c.disjointWith      = dedup(c.disjointWith || []);
	  // c.complementOf      = dedup(c.complementOf || []);   // ← NEW
	// }

  for (const iri of Object.keys(state.classes)) {
	  const c = state.classes[iri]; if (!c) continue;
	  if (Array.isArray(c.keys)) {
		const seen = new Set();
		c.keys = c.keys.filter(keyArr => {
		  // normalize to stable signature: array of {iri,inverse,kind} sorted by iri+inverse+kind
		  const sig = JSON.stringify(keyArr.map(k => [k.iri, !!k.inverse, k.kind || null]));
		  if (seen.has(sig)) return false;
		  seen.add(sig);
		  return true;
		});
	  }
	}


  // Final safety: strip owl:NamedIndividual if any slipped in
  for (const ind of Object.values(state.individuals)) {
    ind.types = (ind.types || []).filter(t => t !== OWL + 'NamedIndividual');
  }
}

// function getDatatypeLocalName(iri) {
  // if (!iri || typeof iri !== 'string') return null;
  // if (iri.startsWith(XSD)) return iri.slice(XSD.length);
  // if (iri.startsWith(RDFS)) return iri.slice(RDFS.length);
  // if (iri.startsWith(RDF)) return iri.slice(RDF.length);
  // if (iri.startsWith(OWL)) return iri.slice(OWL.length);
  // return null;
// }

/*function formatCardinalityRange({
  cardinality = null,
  minCardinality = null,
  maxCardinality = null,
  qualifiedCardinality = null,
  minQualifiedCardinality = null,
  maxQualifiedCardinality = null
} = {}) {
  const exact = qualifiedCardinality ?? cardinality;
  if (Number.isFinite(exact)) return `${exact}..${exact}`;

  const min = minQualifiedCardinality ?? minCardinality;
  const max = maxQualifiedCardinality ?? maxCardinality;

  if (Number.isFinite(min) && Number.isFinite(max)) return `${min}..${max}`;
  if (Number.isFinite(min)) return `${min}..*`;
  if (Number.isFinite(max)) return `0..${max}`;

  return null;
}*/

function extendWithQualifierAnnotationsN3(store, structure, prefixes = {}) {
  const QUALIFIER_IRI =
    structure.qualifierAnnotationProperty ||
    'http://lumii.lv/2011/1.0/extended#qualifier';

  const annotatedPropertyPred = namedNode(OWL + 'annotatedProperty');
  const annotatedSourcePred = namedNode(OWL + 'annotatedSource');
  const annotatedTargetPred = namedNode(OWL + 'annotatedTarget');
  const rdfTypePred = namedNode(RDF + 'type');
  const owlAxiomNode = namedNode(OWL + 'Axiom');

  const getPropertyBucket = (iri) =>
    structure.objectProperties?.[iri] ||
    structure.dataProperties?.[iri] ||
    null;

  const getOrCreateQualifier = (propertyBucket, targetIri) => {
    propertyBucket.Qualifiers ||= [];

    let qualifier = propertyBucket.Qualifiers.find(q => q && q._iri === targetIri);
    if (!qualifier) {
      qualifier = {
        Property: iriToPrefixed(targetIri, prefixes),
        Type: null,
        Multiplicity: null,
        _iri: targetIri
      };
      propertyBucket.Qualifiers.push(qualifier);
    }
    return qualifier;
  };

  // direct assertions:
  // :p ex:qualifier :dateFrom , :dateTo .
  for (const q of store.getQuads(null, namedNode(QUALIFIER_IRI), null, null)) {
    if (q.subject.termType !== 'NamedNode' || q.object.termType !== 'NamedNode') continue;

    const propertyBucket = getPropertyBucket(q.subject.value);
    if (!propertyBucket) continue;

    getOrCreateQualifier(propertyBucket, q.object.value);
  }

  // annotated assertions:
  // [] a owl:Axiom ;
  //    owl:annotatedSource :p ;
  //    owl:annotatedProperty ex:qualifier ;
  //    owl:annotatedTarget :dateFrom ;
  //    rdfs:range xsd:dateTime ;
  //    owl:maxCardinality 1 .
  for (const axiomQuad of store.getQuads(null, rdfTypePred, owlAxiomNode, null)) {
    const axiomNode = axiomQuad.subject;

    const annotatedProperty =
      store.getQuads(axiomNode, annotatedPropertyPred, null, null)[0]?.object;
    if (annotatedProperty?.termType !== 'NamedNode') continue;
    if (annotatedProperty.value !== QUALIFIER_IRI) continue;

    const annotatedSource =
      store.getQuads(axiomNode, annotatedSourcePred, null, null)[0]?.object;
    const annotatedTarget =
      store.getQuads(axiomNode, annotatedTargetPred, null, null)[0]?.object;

    if (annotatedSource?.termType !== 'NamedNode') continue;
    if (annotatedTarget?.termType !== 'NamedNode') continue;

    const propertyBucket = getPropertyBucket(annotatedSource.value);
    if (!propertyBucket) continue;

    const qualifier = getOrCreateQualifier(propertyBucket, annotatedTarget.value);

    const rangeObj =
      store.getQuads(axiomNode, namedNode(RDFS + 'range'), null, null)[0]?.object;
    if (rangeObj?.termType === 'NamedNode') {
      qualifier.Type =
        getDatatypeLocalName(rangeObj.value) ||
        iriToPrefixed(rangeObj.value, prefixes);
    }

    const litToInt = (predicateIri) => {
      const lit = store.getQuads(axiomNode, namedNode(predicateIri), null, null)[0]?.object;
      return lit?.termType === 'Literal' ? Number(lit.value) : null;
    };

    const multiplicity = formatCardinalityRange({
      cardinality: litToInt(OWL + 'cardinality'),
      minCardinality: litToInt(OWL + 'minCardinality'),
      maxCardinality: litToInt(OWL + 'maxCardinality'),
      qualifiedCardinality: litToInt(OWL + 'qualifiedCardinality'),
      minQualifiedCardinality: litToInt(OWL + 'minQualifiedCardinality'),
      maxQualifiedCardinality: litToInt(OWL + 'maxQualifiedCardinality')
    });

    if (multiplicity !== null) {
      qualifier.Multiplicity = multiplicity;
    }
  }

  // cleanup helper field and dedup
  for (const bucketMap of [structure.objectProperties, structure.dataProperties]) {
    for (const iri of Object.keys(bucketMap || {})) {
      const propertyBucket = bucketMap[iri];
      if (!propertyBucket) continue;

      if (!Array.isArray(propertyBucket.Qualifiers)) {
        propertyBucket.Qualifiers = [];
        continue;
      }

      const seen = new Set();
      propertyBucket.Qualifiers = propertyBucket.Qualifiers.filter(q => {
        if (!q || !q._iri) return false;
        if (seen.has(q._iri)) return false;
        seen.add(q._iri);
        delete q._iri;
        return true;
      });
    }
  }

  return structure;
}

function extendWithAnnotationsN3(store, structure) {
  // Define built-in annotation properties to capture (in addition to those declared in the ontology)
  const builtInAnnProps = [
    RDFS + 'comment',
    RDFS + 'seeAlso',
    RDFS + 'isDefinedBy',
    OWL  + 'versionInfo',
    OWL  + 'versionIRI',
    OWL  + 'priorVersion',
    OWL  + 'backwardCompatibleWith',
    OWL  + 'incompatibleWith',
    OWL  + 'deprecated'
  ];

  // Define known structural predicates to skip (already handled by routeTriplesN3 or not annotations)
  const structuralPreds = new Set([
    RDF  + 'type',
    RDFS + 'subClassOf',
    RDFS + 'subPropertyOf',
    RDFS + 'domain',
    RDFS + 'range',
    OWL  + 'equivalentClass',
    OWL  + 'equivalentProperty',
    OWL  + 'disjointWith',
    OWL  + 'propertyDisjointWith',
    OWL  + 'inverseOf',
    OWL  + 'propertyChainAxiom',
    OWL  + 'hasKey',
    OWL  + 'sameAs',
    OWL  + 'differentFrom',
    OWL  + 'unionOf',
    OWL  + 'intersectionOf',
    OWL  + 'complementOf',
    RDF + 'first', RDF + 'rest',
    ...['oneOf', 'onProperty', 'onProperties', 'someValuesFrom', 'allValuesFrom', 'hasValue', 'hasSelf',
      'minCardinality', 'maxCardinality', 'cardinality', 'minQualifiedCardinality', 'maxQualifiedCardinality',
      'qualifiedCardinality', 'onClass', 'onDataRange', 'members', 'distinctMembers'].map(local => OWL + local)
  ]);

  // Identify the ontology node (if any) and record its annotations
  const ontologyQuads = store.getQuads(null, namedNode(RDF + 'type'), namedNode(OWL + 'Ontology'), null);
  if (ontologyQuads.length > 0) {
    const ontologyNode = ontologyQuads[0].subject;
    // Initialize ontology entry in the structure
    structure.ontology = {
      iri: ontologyNode.termType === 'NamedNode' ? ontologyNode.value : null,
      annotations: []
    };
    // Traverse all triples with the ontology as subject
    for (const { predicate: p, object: o } of store.getQuads(ontologyNode, null, null, null)) {
      if (p.value === RDF + 'type' || p.value === OWL + 'imports') continue;
      if (p.value === RDFS + 'label' && o.termType === 'Literal') {
        // The display string remains backward-compatible; preserve full RDF literals.
        (structure.ontology.labels ||= []).push({
          p: RDFS + 'label',
          v: o.value,
          lang: o.language || null,
          dt: o.datatype?.value || null
        });
        structure.ontology.label = o.value;
        continue;
      }
      // Only capture triples where predicate is an annotation property
      if (structuralPreds.has(p.value)) continue;
      if (structuralPreds.has(p.value)) continue;

	  if (!structure.isAnnotationProp.has(p.value) && !builtInAnnProps.includes(p.value)) {
		  if (!structure.annotationProperties[p.value]) {
			structure.annotationProperties[p.value] = {
			  iri: p.value,
			  prefixed: iriToPrefixed(p.value, structure.prefixes),
			  label: null,
			  annotations: [],
			  kind: 'AnnotationProperty',
			  domain: [],
			  range: [],
			  superProperties: [],
			  Qualifiers: []
			};
		  }
		  structure.isAnnotationProp.add(p.value);
	  }
      // Record the annotation on the ontology
      // The source inventory preserves blank-node annotation values and their triples.
      if (o.termType === 'BlankNode') continue;
      const ann = { p: p.value, v: o.value };
      if (o.termType === 'Literal') {
        ann.dt = o.datatype ? o.datatype.value : null;
        ann.lang = o.language || null;
      }
      structure.ontology.annotations.push(ann);
    }
  }

  // Helper to add an annotation entry to a structure entity
  const addAnnotation = (entity, propIri, obj) => {
    const annotation = { p: propIri, v: obj.termType === 'BlankNode' ? '_:' + obj.value : obj.value,
      ...(obj.termType === 'NamedNode' ? {iri: obj.value} : {}) };
    if (obj.termType === 'Literal') {
      annotation.dt = obj.datatype ? obj.datatype.value : null;
      annotation.lang = obj.language || null;
    }
    entity.annotations.push(annotation);
  };

  // Traverse all entity categories and collect annotation assertions
  const categories = ['classes', 'individuals', 'objectProperties', 'dataProperties', 'annotationProperties', 'dataTypes'];
  for (const cat of categories) {
    const entities = structure[cat];
    if (!entities) continue;
    for (const iri in entities) {
      const entity = entities[iri];
      // Determine subject term (handle blank nodes vs IRIs)
      const isBlank = iri.startsWith('_:') || iri.indexOf(':') === -1;
      const subjectTerm = isBlank
        ? (iri.startsWith('_:') ? blankNode(iri.slice(2)) : blankNode(iri))
        : namedNode(iri);
      // Get all triples for this subject
      for (const { predicate: p, object: o } of store.getQuads(subjectTerm, null, null, null)) {
        if (p.value === RDFS + 'label') continue;             // skip labels (already handled)
        // v0.14: this second pass scans *all* entity triples, including
        // normal ObjectProperty/DatatypeProperty assertions. Do not reclassify
        // their predicates as AnnotationProperty definitions: e.g. :Anna
        // :takes :Course1 must not invent annotationProperties[:takes].
        // Explicitly declared annotation properties remain annotations.
        const isOrdinaryPropertyAssertionV14 =
          (structure.isObjectProp?.has(p.value) || structure.isDataProp?.has(p.value) ||
           !!structure.objectProperties?.[p.value] || !!structure.dataProperties?.[p.value]) &&
          !structure.isAnnotationProp?.has(p.value);
        if (isOrdinaryPropertyAssertionV14) continue;

        if (structuralPreds.has(p.value)) continue;          // skip structural triples
        if (structuralPreds.has(p.value)) continue;

		if (!structure.isAnnotationProp.has(p.value) && !builtInAnnProps.includes(p.value)) {
		  if (!structure.annotationProperties[p.value]) {
			structure.annotationProperties[p.value] = {
			  iri: p.value,
			  prefixed: iriToPrefixed(p.value, structure.prefixes),
			  label: null,
			  annotations: [],
			  kind: 'AnnotationProperty',
			  domain: [],
			  range: [],
			  superProperties: [],
			  Qualifiers: []
			};
		  }
		  structure.isAnnotationProp.add(p.value);
		}
        if (structure.isAnnotationProp.has(p.value) && !isBlank) continue; // avoid duplicating annotations already handled in routeTriplesN3
        // Add the annotation assertion to the entity
        addAnnotation(entity, p.value, o);
      }
    }
  }

  return structure;
}

function getBuiltInAnnotationShortName(iri, annotationProperties) {
  const map = {
    // RDFS annotation properties
    "http://www.w3.org/2000/01/rdf-schema#label": "label",
    "http://www.w3.org/2000/01/rdf-schema#comment": "comment",
    "http://www.w3.org/2000/01/rdf-schema#seeAlso": "seeAlso",
    "http://www.w3.org/2000/01/rdf-schema#isDefinedBy": "isDefinedBy",

    // OWL annotation properties
    "http://www.w3.org/2002/07/owl#versionInfo": "versionInfo",
    "http://www.w3.org/2002/07/owl#versionIRI": "versionIRI",
    "http://www.w3.org/2002/07/owl#priorVersion": "priorVersion",
    "http://www.w3.org/2002/07/owl#backwardCompatibleWith": "backwardCompatibleWith",
    "http://www.w3.org/2002/07/owl#incompatibleWith": "incompatibleWith",
    "http://www.w3.org/2002/07/owl#deprecated": "deprecated",
  };

  // Return short name if found, otherwise try to derive from IRI
  if (map[iri]) return map[iri];

  if(annotationProperties[iri]) return annotationProperties[iri].prefixed;

  return null;

  // Fallback: extract local name after '#' or last '/'
  // const cut = Math.max(iri.lastIndexOf('#'), iri.lastIndexOf('/'));
  // return cut >= 0 ? iri.slice(cut + 1) : iri;
}


function objectPropertyAnnotationRows(property, annotationProperties) {
  const annotations = property.annotations ?? [];
  const label = RDFS + 'label';
  const withLabel = property.label != null && !annotations.some(annotation => annotation.p === label)
    ? [...annotations, {p: label, v: property.label}] : annotations;
  return withLabel.flatMap(annotation => {
    const type = getBuiltInAnnotationShortName(annotation.p, annotationProperties);
    if (type === null || annotation.v == null) return [];
    return [[
      {name: 'AnnotationType', value: type},
      {name: 'Value', value: annotation.v},
      {name: 'Language', value: annotation.lang || ''}
    ]];
  });
}

// Project rendering consumes only annotation placements that have a configured
// graphical compartment. Text-only and unsupported axiom storage is separate.
function groupAnnotatedAxiomChains(type, pairs, records, groupRemaining) {
  const pairKey = pair => JSON.stringify([...pair].sort());
  const visible = new Set(pairs.map(pairKey));
  const chains = new Map();
  for (const record of records) {
    if (record.type !== type || !visible.has(pairKey(record.operands))) continue;
    const signature = JSON.stringify(record.rows.map(row=>JSON.stringify(row)).sort());
    if (!chains.has(signature)) chains.set(signature,[]);
    chains.get(signature).push(record.operands);
  }
  const grouped = new Map();
  const used = new Set();
  for (const edges of chains.values()) {
    for (const members of identityComponentsV13(edges)) {
      if (members.length < 3) continue;
      grouped.set(pairKey(members),members);
      for (const edge of edges) {
        if (edge.every(member=>members.includes(member))) used.add(pairKey(edge));
      }
    }
  }
  return [...grouped.values(),...groupRemaining(pairs.filter(pair=>!used.has(pairKey(pair))))];
}

function importedGraphicalAxiomAnnotations(ontology,store,axiomStatements) {
  const records = [];
  const key = term => term.termType === 'BlankNode' ? '_:' + term.value : term.value;
  const classKey = term => {
    if (term.termType !== 'BlankNode' || ontology.classes[key(term)]) return key(term);
    const expression = serializeClassExpressionForUI(store, term, ontology.prefixes);
    return Object.values(ontology.classes).find(cls => cls.prefixed === '' &&
      cls.equivalentClassExpressions?.[0] === expression?.slice(1, -1))?.iri ?? key(term);
  };
  const rows = annotations => annotations.flatMap(({predicate, object}) => {
    const property = getBuiltInAnnotationShortName(predicate.value, ontology.annotationProperties) ??
      iriToPrefixed(predicate.value, ontology.prefixes);
    let value = object.value;
    if (object.termType === 'NamedNode') value = '<' + value + '>';
    else if (object.termType === 'BlankNode') value = key(object);
    else if (object.termType !== 'Literal') return [];
    else if (!object.language && object.datatype.value !== XSD + 'string') {
      value = JSON.stringify(value) + '^^<' + object.datatype.value + '>';
    } else if (!object.language && /^(?:<|_:|")/.test(value)) value = JSON.stringify(value);
    return [[{name:'AnnotationType', value:property}, {name:'Value', value},
      {name:'Language', value:object.language || ''}]];
  });
  const push = (type, operands, annotations, property) => {
    const values = rows(annotations);
    if (values.length) records.push({type, operands, rows:values, property});
  };
  const relationTypes = {
    [RDFS + 'subClassOf']:'SubClassOf', [OWL + 'equivalentClass']:'EquivalentClasses',
    [OWL + 'disjointWith']:'DisjointClasses', [OWL + 'sameAs']:'SameIndividual',
    [OWL + 'differentFrom']:'DifferentIndividuals'
  };
  const assertionRows = (predicate, annotations) => annotations.filter(q =>
    !legacyAssertionQualifier(ontology, predicate.value, q.predicate.value));
  for (const {statement, graph, annotations} of axiomStatements) {
    const {subject, predicate, object} = statement;
    if (!store.countQuads(subject,predicate,object,graph)) continue;
    const type = relationTypes[predicate.value];
    if (predicate.value === OWL+'complementOf') push('ComplementOf',[classKey(subject),classKey(object)],annotations);
    if (type === 'EquivalentClasses') {
      for (const [owner, expression] of [[subject,object],[object,subject]]) {
        if (expression.termType === 'BlankNode') {
          const complement = store.getObjects(expression,namedNode(OWL+'complementOf'),graph)[0];
          if (complement) push('ComplementOf',[classKey(owner),classKey(complement)],annotations);
        }
      }
    }
    if (type) {
      const operand = predicate.value === OWL+'sameAs' || predicate.value === OWL+'differentFrom' ? key : classKey;
      push(type,[operand(subject),operand(object)],annotations);
    } else if (predicate.value === RDF+'type' && ontology.individuals[key(subject)]?.types.includes(classKey(object))) {
      push('ClassAssertion',[key(subject),classKey(object)],annotations);
    } else if (predicate.value === RDFS+'subPropertyOf' &&
        ontology.objectProperties[key(subject)] && ontology.objectProperties[key(object)]) {
      push('SubObjectPropertyOf',[key(subject),key(object)],annotations);
    } else if (object.termType !== 'Literal' && ontology.individuals[key(subject)]?.objFacts.some(fact =>
        !fact.negative && fact.p === predicate.value && fact.object === key(object))) {
      push('ObjectPropertyAssertion',[key(subject),key(object)],assertionRows(predicate,annotations),predicate.value);
    }
  }
  for (const {subject,object,graph} of store.getQuads(null,namedNode(RDF+'type'),null,null)) {
    const groupTypes = {[OWL+'AllDisjointClasses']:'DisjointClasses',[OWL+'AllDifferent']:'DifferentIndividuals'};
    const type = groupTypes[object.value];
    if (type) {
      const structural = [RDF+'type',OWL+'members',OWL+'distinctMembers'];
      const annotations = store.getQuads(subject,null,null,graph).filter(q=>!structural.includes(q.predicate.value));
      if (!annotations.length) continue;
      for (const predicate of structural.slice(1)) {
        for (const head of store.getObjects(subject,namedNode(predicate),graph)) {
          const members = parseRdfList(store,head).map(type === 'DisjointClasses' ? classKey : key);
          if (members.length > 1) push(type,members,annotations);
        }
      }
    } else if (object.value === OWL+'NegativePropertyAssertion') {
      const fact = readNegativeAssertion(store,subject,graph);
      if (!fact || fact.object.termType === 'Literal') continue;
      const structural = [RDF+'type',OWL+'sourceIndividual',OWL+'assertionProperty',OWL+'targetIndividual',OWL+'targetValue'];
      const annotations = store.getQuads(subject,null,null,graph).filter(q=>!structural.includes(q.predicate.value));
      push('NegativeObjectPropertyAssertion',[key(fact.subject),key(fact.object)],
        assertionRows(fact.predicate,annotations),fact.predicate.value);
    }
  }
  return records;
}

function legacyAssertionQualifier(ontology, property, annotation) {
  return ((ontology.objectProperties[property] ?? ontology.dataProperties[property])?.Qualifiers ?? []).some(row =>
    row.Property === annotation || row.Property === iriToPrefixed(annotation,ontology.prefixes));
}

function prepareImportedQualifiers(ontology, settings) {
  const enabled = (group, source = '') => settings?.['show' + group + 'Qualifiers'] !== false &&
    (!source || settings?.['show' + group + 'QualifiersFrom' + source] !== false);
  if (!enabled('Property', 'Annotations')) {
    for (const properties of [ontology.objectProperties, ontology.dataProperties]) {
      for (const property of Object.values(properties)) property.Qualifiers = [];
    }
  }

  const boxes = [];
  if (!ontology.sourceRdfQuads?.length) return boxes;
  const store = new Store(ontology.sourceRdfQuads.map(row => quad(...[
    row.subject, row.predicate, row.object, row.graph
  ].map(restoreRdfTerm))));
  const prefixes = ontology.prefixes;
  const asserted = new Map();

  const qualifierCompartment = ({predicate, object}) => [
    {name: 'Property', value: iriToPrefixed(predicate.value, prefixes)},
    {name: 'Value', value: object.termType === 'NamedNode' ?
      iriToPrefixed(object.value, prefixes) : object.value},
    {name: 'Type', value: object.termType === 'NamedNode' ? 'IRI' :
      object.language ? '@' + object.language : formatDatatypeForUI(object.datatype.value, ontology)}
  ];
  function collectAssertion(statement, graph, annotations, legacy = false) {
    if (!legacy && !isPropertyAssertion(store, statement, graph)) return;
    const {subject, predicate, object} = statement;
    const source = subject.termType === 'BlankNode' ? '_:' + subject.value : subject.value;
    const target = object.termType === 'BlankNode' ? '_:' + object.value : object.value;
    const individual = ontology.individuals[source];
    if (!individual) return;
    const isData = object.termType === 'Literal';
    const fact = (isData ? individual.dataFacts : individual.objFacts)?.find(f =>
      f.negative === (legacy === 'negative') && f.p === predicate.value && (isData ?
        f.value === object.value && (f.dt || XSD + 'string') === object.datatype.value &&
          (f.lang || '') === object.language : f.object === target));
    if (!fact) return;
    const flag = 'showIndividuals' + (fact.negative ? 'Negative' : '') +
      (isData ? 'Data' : 'Object') + 'PropertyAssertions';
    if (settings?.[flag] === false) return;
    const qualifiers = annotations.filter(row => ['NamedNode', 'Literal'].includes(row.object.termType) &&
      (!legacy || legacyAssertionQualifier(ontology, predicate.value, row.predicate.value)))
      .map(qualifierCompartment);
    if (!qualifiers.length) return;

    const signature = JSON.stringify(qualifiers);
    const existing = asserted.get(fact) || new Set();
    // The alternate encoding can repeat qualifiers already read from RDF 1.2.
    // Each RDF 1.2 reifier still gets its own box, even for identical values.
    if (legacy && existing.has(signature)) return;
    existing.add(signature);
    asserted.set(fact, existing);
    fact.qualifierBox = true;
    boxes.push({
      source, target: isData ? null : target,
      property: iriToPrefixed(predicate.value, prefixes), negative: fact.negative, isData,
      value: isData ? object.value : null,
      type: isData ? (object.language ? '@' + object.language :
        formatDatatypeForUI(object.datatype.value, ontology)) : null,
      qualifiers
    });
  }

  for (const { link, statement, annotations, schema } of reifiedStatements(store, prefixes)) {
    if (schema.length) {
      if (!enabled('Property', 'Rdf12')) continue;
      const {subject,predicate,object} = statement;
      const dataProperty = ontology.dataProperties[predicate.value];
      const bucket = ontology.objectProperties[predicate.value] || dataProperty;
      if (!bucket || subject.termType !== 'NamedNode' || !bucket.domain.includes(subject.value)) continue;
      const matchesRange = bucket === dataProperty && bucket.rangeExpression
        ? store.countQuads(predicate,namedNode(RDFS+'range'),object,null) > 0
        : object.termType === 'NamedNode' && (!bucket.range.length || bucket.range.includes(object.value));
      if (!matchesRange) continue;
      for (const row of schema) {
        if (row.object.termType !== 'NamedNode') continue;
        const property = iriToPrefixed(row.object.value, prefixes);
        const range = store.getObjects(row.object, namedNode(RDFS + 'range'), row.graph)[0];
        const multiplicity = formatCardinalityRange(propertyCardinality(store, row.object, row.graph));
        const existing = bucket.Qualifiers.find(q => q.Property === property);
        const qualifier = {Property: property,
          Type: range ? formatDatatypeForUI(range.value, ontology) : existing?.Type || null,
          Multiplicity: multiplicity ?? existing?.Multiplicity ?? null};
        if (existing) Object.assign(existing, qualifier);
        else bucket.Qualifiers.push(qualifier);
      }
    } else if (enabled('Assertion', 'Rdf12')) {
      collectAssertion(statement, link.graph, annotations);
    }
  }
  if (enabled('Assertion', 'Annotations')) {
    for (const {statement, graph, annotations} of legacyAxiomStatements(store)) {
      if (!ontology.isAnnotationProp?.has(statement.predicate.value) && isPropertyAssertion(store, statement, graph)) {
        collectAssertion(statement, graph, annotations, true);
      }
    }
    const negativeType = namedNode(OWL + 'NegativePropertyAssertion');
    for (const row of store.getQuads(null, namedNode(RDF + 'type'), negativeType, null)) {
      const assertion = readNegativeAssertion(store, row.subject, row.graph);
      if (!assertion) continue;
      const structural = new Set([RDF + 'type', ...['sourceIndividual', 'assertionProperty',
        'targetIndividual', 'targetValue'].map(local => OWL + local)]);
      const annotations = store.getQuads(row.subject, null, null, row.graph)
        .filter(q => !structural.has(q.predicate.value));
      collectAssertion(assertion, row.graph, annotations, 'negative');
    }
  }
  return boxes;
}

function importedSourceStore(ontology) {
  return new Store((ontology.sourceRdfQuads ?? []).map(row =>
    quad(...[row.subject,row.predicate,row.object,row.graph].map(restoreRdfTerm))));
}

// Older exports repeated a list of named types as an anonymous intersection.
// Collapse that duplicate for display only, when the RDF graph proves it.
function redundantImportedIntersections(ontology,store,axiomStatements) {
  const type = namedNode(RDF+'type'), intersection = namedNode(OWL+'intersectionOf');
  const termKey = term => [term.termType,term.value];
  const occurrenceKey = (subject,object,graph) => JSON.stringify([subject,object,graph].map(termKey));
  const annotated = new Set(axiomStatements.filter(({statement,annotations})=>
    statement.predicate.equals(type) && annotations.length>0).map(({statement,graph})=>
    occurrenceKey(statement.subject,statement.object,graph)));
  const byIndividual = new Map();
  for (const {iri,node,targetIri} of ontology.anonymousClassAssertions ?? []) {
    if (!targetIri || !node) continue;
    const subject = iri.startsWith('_:') ? blankNode(iri.slice(2)) : namedNode(iri);
    const object = blankNode(node);
    const assertions = store.getQuads(subject,type,object,null);
    const redundant = assertions.length>0 && assertions.every(({graph})=>{
      if (annotated.has(occurrenceKey(subject,object,graph))) return false;
      const heads = store.getObjects(object,intersection,graph);
      if (heads.length!==1 || store.getQuads(object,null,null,graph).some(row=>!row.predicate.equals(intersection) &&
          !(row.predicate.equals(type) && row.object.equals(namedNode(OWL+'Class'))))) return false;
      const operands = readClassOperands(store,heads[0],graph);
      return operands.length>1 && operands.every(member=>member.termType==='NamedNode' &&
        ontology.individuals?.[iri]?.types.includes(member.value) && store.countQuads(subject,type,member,graph)>0);
    });
    if (!byIndividual.has(iri)) byIndividual.set(iri,new Map());
    const types = byIndividual.get(iri);
    // Several RDF blank nodes may resolve to the same OWLGrEd anonymous Class.
    types.set(targetIri,redundant && types.get(targetIri)!==false);
  }
  return byIndividual;
}

function visibleImportedIndividualTypes(types, classes, settings, redundant) {
  return types.filter(iri=>
    redundant?.get(iri)!==true &&
    !(settings?.showPropertyRestrictions===false && (classes[iri]?.hasValueOrSelf || classes[iri]?.inverseRestriction)) &&
    !(settings?.showDataProperties===false && classes[iri]?.hasDataValue));
}

function importedIndividualClassName(types, classes, prefixes) {
  const names = types.map(iri => {
    const cls = classes[iri];
    if (cls?.prefixed === '' && cls.equivalentClassExpressions?.[0]) {
      const expression = cls.equivalentClassExpressions[0];
      return types.length === 1 ? expression : `(${expression})`;
    }
    return iri.startsWith('_:') ? null : expressionEntityName(iri, prefixes);
  });
  if (names.length && names.every(Boolean)) return names.join(' and ');
}

function importedClassAssertionTextVisible(settings) {
  const graph = settings?.showClasses !== false && settings?.showClassAssertionsType_graph === true;
  return settings?.showIndividualClassAssertions !== false &&
    (settings?.showClassAssertionsType_text !== false ||
      (graph && settings?.showClassAssertionsGraphicsKeepText === true));
}

function importedLegacyQualifierNames(ontology) {
  const legacyQualifiers = new Map();
  for (const properties of [ontology.objectProperties, ontology.dataProperties]) {
    for (const [iri, property] of Object.entries(properties)) {
      if (!property.Qualifiers?.length) continue;
      const names = new Set();
      for (const qualifier of property.Qualifiers) {
        const name = qualifier._iri ?? qualifier.Property;
        if (typeof name !== 'string') continue;
        if (qualifier._iri || /^(https?:\/\/|urn:)/.test(name)) {
          names.add(name);
          continue;
        }
        const colon = name.indexOf(':');
        const prefix = colon<0?'':name.slice(0,colon);
        const base = ontology.prefixes[prefix] || (prefix==='' ? ontology.prefixes[':'] : undefined);
        if (base) names.add(base+name.slice(colon+1));
      }
      legacyQualifiers.set(iri,names);
    }
  }
  return legacyQualifiers;
}

function readClassifierList(store, head) {
  const values = [];
  const visited = new Set();
  const first = namedNode(RDF + 'first');
  const rest = namedNode(RDF + 'rest');
  while (head && !head.equals(namedNode(RDF + 'nil'))) {
    if (head.termType !== 'BlankNode' || visited.has(head.value)) return [];
    visited.add(head.value);
    const items = store.getObjects(head, first, null);
    const tails = store.getObjects(head, rest, null);
    if (items.length !== 1 || tails.length !== 1) return [];
    values.push(items[0]);
    head = tails[0];
  }
  return head ? values : [];
}

// Read classifier patterns before the ordinary diagram preferences filter
// individuals, class expressions, and property assertions.
function readClassifierViews(ontology, settings) {
  if (settings?.showAsClassifiers !== true || !ontology.sourceRdfQuads?.length) return [];
  const store = new Store(ontology.sourceRdfQuads.map(row => quad(
    restoreRdfTerm(row.subject), restoreRdfTerm(row.predicate), restoreRdfTerm(row.object), restoreRdfTerm(row.graph)
  )));
  const type = namedNode(RDF + 'type');
  const equivalent = namedNode(OWL + 'equivalentClass');
  const oneOf = namedNode(OWL + 'oneOf');
  const inScheme = namedNode(SKOS + 'inScheme');

  function valuesOf(iri, matches) {
    const definitions = [...store.getObjects(iri, equivalent, null), ...store.getSubjects(equivalent, iri, null)];
    if (definitions.length !== 1) return [];
    const heads = store.getObjects(definitions[0], oneOf, null);
    if (heads.length !== 1) return [];
    const terms = readClassifierList(store, heads[0]);
    return terms.every(matches) ? [...new Set(terms.map(term => term.value))] : [];
  }

  const differentGroups = store.getSubjects(type, namedNode(OWL + 'AllDifferent'), null)
    .flatMap(node => ['members', 'distinctMembers'].flatMap(key =>
      store.getObjects(node, namedNode(OWL + key), null).map(head => new Set(readClassifierList(store, head).map(t => t.value)))));
  function isDistinct(values) {
    if (values.length < 2) return false;
    if (differentGroups.some(group => values.every(iri => group.has(iri)))) return true;
    const different = namedNode(OWL + 'differentFrom');
    return values.every((left, index) => values.slice(index + 1).every(right =>
      store.countQuads(namedNode(left), different, namedNode(right), null) ||
      store.countQuads(namedNode(right), different, namedNode(left), null) ||
      differentGroups.some(group => group.has(left) && group.has(right))
    ));
  }

  const schemes = new Map();
  for (const scheme of store.getSubjects(type, namedNode(SKOS + 'ConceptScheme'), null)) {
    if (scheme.termType !== 'NamedNode') continue;
    const members = store.getSubjects(inScheme, scheme, null);
    if (!members.length || !members.every(member => member.termType === 'NamedNode' &&
        store.countQuads(member, type, namedNode(SKOS + 'Concept'), null))) continue;
    schemes.set(scheme.value, members.map(t => t.value));
  }

  const views = [];
  const pairedSchemes = new Set();
  for (const [iri, cls] of Object.entries(ontology.classes)) {
    const values = valuesOf(namedNode(iri), term => term.termType === 'NamedNode');
    if (!values.length) continue;
    const scheme = iri + 'ConceptScheme';
    const members = schemes.get(scheme);
    const combined = members?.length === values.length && values.every(value => members.includes(value));
    if (combined) pairedSchemes.add(scheme);
    const flag = combined ? 'showAsClassifiersSKOSIndividualEnumeration' : 'showAsClassifiersIndividualEnumeration';
    if (settings.showClasses === false || settings[flag] !== true) continue;
    // A classifier box cannot express additional OWL class axioms.
    if (['superClasses', 'superClassExpressions', 'disjointWith', 'restrictions', 'keys', 'complementOf']
        .some(key => cls[key]?.length)) continue;
    views.push({iri, values, mode: combined ? 'Individual enumeration + SKOS' : 'Individual enumeration',
      different: isDistinct(values), ...(combined ? {scheme} : {})});
  }
  if (settings.showAsClassifiersSKOS === true) {
    for (const [scheme, values] of schemes) {
      if (pairedSchemes.has(scheme)) continue;
      views.push({iri: scheme, scheme, values, mode: 'SKOS vocabulary',
        uses: schemeUses(store, scheme)});
    }
  }
  if (settings.showAsClassifiersDataTypes === true && settings.showDataTypes !== false) {
    for (const iri of Object.keys(ontology.dataTypes)) {
      if (isBuiltInDatatype(iri)) continue;
      const values = valuesOf(namedNode(iri), term => term.termType === 'Literal' &&
        !term.language && term.datatype.value === XSD + 'string');
      if (values.length) views.push({iri, values, mode: 'Datatype enumeration (DataOneOf)'});
    }
  }
  return views;
}

function schemeUses(store, scheme) {
  const uses = [];
  const domainPredicate = namedNode(RDFS + 'domain');
  const rangePredicate = namedNode(RDFS + 'range');
  const concept = namedNode(SKOS + 'Concept');
  const restrictionType = namedNode(OWL + 'Restriction');
  const schemeNode = namedNode(scheme);
  const inScheme = namedNode(SKOS + 'inScheme');
  const object = (node, key) => store.getObjects(node, namedNode(OWL + key), null);
  for (const {subject: domain, object: restriction} of store.getQuads(null, namedNode(RDFS + 'subClassOf'), null, null)) {
    if (domain.termType !== 'NamedNode' || !store.countQuads(restriction, namedNode(RDF + 'type'), restrictionType, null)) continue;
    const [property] = object(restriction, 'onProperty');
    const [filler] = object(restriction, 'allValuesFrom');
    if (!property || property.termType !== 'NamedNode' || !filler ||
        !store.countQuads(property, domainPredicate, domain, null) ||
        !store.countQuads(property, rangePredicate, concept, null)) continue;
    const members = readClassifierList(store, object(filler, 'intersectionOf')[0]);
    if (members.length !== 2 || !members.some(member => member.equals(concept))) continue;
    const membership = members.find(member => !member.equals(concept));
    if (object(membership, 'onProperty').some(p => p.equals(inScheme)) &&
        object(membership, 'hasValue').some(value => value.equals(schemeNode))) {
      uses.push({property: property.value, domain: domain.value, restriction: restriction.value});
    }
  }
  return uses;
}

async function createOntologyStructure(ontology, importSettings){
  ontology = projectAnonymousDisjointUnions(ontology);
  ontology = projectPropertyEquivalence(projectPropertyDisjointness(ontology).ontology).ontology;
  ontology.classifierViews = readClassifierViews(ontology, importSettings);
  ontology.ontology ??= {annotations: []};
  const showAssertionQualifiers = importSettings?.showIndividuals !== false &&
    importSettings?.showIndividualsType_object !== false &&
    importSettings?.showAssertionQualifiers !== false;
  const sourceStore = importedSourceStore(ontology);
  const axiomStatements = legacyAxiomStatements(sourceStore);
  const redundantTypes = redundantImportedIntersections(ontology,sourceStore,axiomStatements);
  ontology.graphicalAxiomAnnotations = importedGraphicalAxiomAnnotations(ontology,sourceStore,axiomStatements);
  const graphicalInverse = graphicalInverseRestrictions(ontology,importSettings);
  const {unsupported, hidden} = importAxiomInventoryOptions(importSettings);
  const legacyQualifiers = unsupported || hidden ? importedLegacyQualifierNames(ontology) : undefined;
  ontology.qualifierAssertionBoxes = prepareImportedQualifiers(ontology,
    {...importSettings, showAssertionQualifiers});
  if (legacyQualifiers) {
    ontology.importAxiomInventory = buildImportAxiomInventory(ontology, importSettings, {
      datatypeName: getDatatypeLocalName,
      legacyQualifiers,
      graphicalInverse
    });
  } else {
    delete ontology.importAxiomInventory;
  }
  delete ontology.importAxiomSpans;

	let prefixes = ontology.prefixes;
	let ontologyPrefixes = ontology.prefixes;
	let classes = ontology.classes;
	let createdClasses = {};
	let restrictions = [];
	let complementOf = [];
	let superClasses = {};
	let disjointClasses = [];
	let equivalentClasses = [];
	let differentIndivids = [];
	let sameAsIndivids = [];
	

	const dataProperties = ontology.dataProperties;
	const classOperand = iri => {
	  const cls = classes[iri];
	  const expression = cls?.prefixed === '' && cls.equivalentClassExpressions?.[0];
	  if (expression) return `(${expression})`;
	  return iri.startsWith('_:') ? null : expressionEntityName(iri, ontologyPrefixes);
	};

  const showDisjoint = importSettings?.showClasses !== false && importSettings?.showDisjointClasses !== false;
  const showDisjointGraph = showDisjoint && importSettings?.showDisjointClassesType_graph !== false;
  const showDisjointText = showDisjoint && importSettings?.showDisjointClassesType_text === true;
  const namedDisjointText = new Map();
  if (showDisjointText) {
    for (const [iri, cls] of Object.entries(classes)) {
      if (!cls.prefixed) continue;
      for (const other of cls.disjointWith) {
        if (!classes[other]?.prefixed) continue;
        if (!namedDisjointText.has(other)) namedDisjointText.set(other, []);
        namedDisjointText.get(other).push(iri);
      }
    }
  }
  const disjointGroups = ontology.allDisjointClasses;
  ontology.allDisjointClasses = [];
  for (const members of disjointGroups) {
    if (showDisjointGraph && importSettings?.showDisjointClassesGraphicsGroupAsBoxes !== false) {
      ontology.allDisjointClasses.push(members);
    } else if (showDisjointGraph) {
      for (const [index, member] of members.entries()) {
        for (const other of members.slice(index + 1)) disjointClasses.push([member, other]);
      }
    }
    if (showDisjointText) {
      for (const [index, member] of members.entries()) {
        const cls = classes[member];
        if (!cls) continue;
        const expressions = (cls.disjointClassExpressions ||= []);
        for (const other of members.slice(index + 1)) {
          const operand = classOperand(other);
          if (operand && !expressions.includes(operand)) expressions.push(operand);
        }
      }
    }
  }

	// normalize multi-domain data properties BEFORE class rendering
	if ((importSettings?.showDataProperties ?? true) === true) {
	  for (const iri in dataProperties) {
		const dp = dataProperties[iri];

		if (Array.isArray(dp.domain) && dp.domain.length > 1) {
		  const oldDomains = [...dp.domain];

		  const classExpr = oldDomains.map(classOperand);

		  if (classExpr.every(Boolean)) {
			const foundUnion = findClassByEquivalentExpression(classes, classExpr, 'and');
			const classExprString = classExpr.join(" and ");

			// remove from old classes
			for (const oldDomainIri of oldDomains) {
			  const oldCls = classes[oldDomainIri];
			  if (oldCls?.dataProperties) {
				oldCls.dataProperties = oldCls.dataProperties.filter(pIri => pIri !== dp.iri);
			  }
			}

			let anonIri;

			if (foundUnion) {
			  anonIri = foundUnion.iri;
			} else {
			  anonIri = classExprString;
			  classes[anonIri] = {
				iri: anonIri,
				prefixed: "",
				label: null,
				comment: null,
				annotations: [],
				kind: "Class",
				superClasses: [],
				equivalentClasses: [],
				disjointWith: [],
				restrictions: [],
				keys: [],
				objectProperties: [],
				dataProperties: [],
				complementOf: [],
				instances: [],
				equivalentClassExpressions: [classExprString]
			  };
			}

			dp.domain = [anonIri];

			classes[anonIri].dataProperties ||= [];
			if (!classes[anonIri].dataProperties.includes(dp.iri)) {
			  classes[anonIri].dataProperties.push(dp.iri);
			}
		  }
		}
	  }
	}

  const attributeMultiplicities = projectAttributeMultiplicities(ontology, importSettings);
  for (const [iri, {multiplicity}] of attributeMultiplicities) dataProperties[iri].multiplicity = multiplicity;

  // Save RDF-level source annotations independently of display preferences.
  // The graphical annotations[] remain legacy UI compartments. This extra
  // metadata MUST be persisted/exported by the live server to be roundtrip-safe.
  if (ontology.ontology && Array.isArray(ontology.ontology.annotations)) {
    ontology.ontology.sourceAnnotations ||= ontology.ontology.annotations
      .filter(a => a && !Array.isArray(a))
      .map(a => ({...a}));
  }
  for (const cls of Object.values(ontology.classes || {})) {
    if (Array.isArray(cls.annotations)) {
      cls.sourceAnnotations ||= cls.annotations
        .filter(a => a && !Array.isArray(a))
        .map(a => ({...a}));
    }
  }

  if((importSettings?.showOntoAnnotations ?? true) === true && ontology.ontology && ontology.ontology.annotations){
	  for(let an = 0; an < ontology.ontology.annotations.length; an++){
		  let annotation = ontology.ontology.annotations[an];
		  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
		  let value = annotation.v;
		  let language = annotation.lang || "";
		  if(value !== null && annotationType !== null){
				ontology.ontology.annotations[an] = [
				  {name:"AnnotationType",value:annotationType},
				  {name:"Value",value:value},
				  {name:"Language",value:language},
				]
		  }
	  }
  } else {ontology.ontology.annotations = []}
  
  
  if((importSettings?.showClasses ?? true) === true){
	for (const iri in classes) {
	  const cls = classes[iri];

	  if ((importSettings?.showClassAnnotations ?? true) === true) {
		const annotations = [];
		let firstComment = false;
		for (const annotation of cls.annotations ?? []) {
		  if (annotation?.v == null) continue;
		  const annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
		  if (annotationType == null) continue;
		  if ((importSettings?.showClassAnnotationsEnableSpecComments ?? true) === true && annotationType === "comment" && !firstComment) {
			firstComment = true;
			cls.comment = annotation.v;
			continue;
		  }
		  annotations.push([
			{name: "AnnotationType", value: annotationType},
			{name: "Value", value: annotation.v},
			{name: "Language", value: annotation.lang || ""}
		  ]);
		}
		cls.annotations = annotations;
	  } else {cls.annotations = [], cls.label = null}
	  
      const representedRestrictions = new Set();
      if (importSettings?.showPropertyRestrictions !== false) {
        for (const restriction of cls.restrictions) {
          if (restriction.raw || !restriction.onProperty) continue;
          if (restriction.inverseExpression) {
            if (graphicalInverse.has(restriction)) restrictions.push({...restriction,subject:iri,
              onClass:restriction.onClass || restriction.someValuesFrom || restriction.allValuesFrom});
            else if (!(cls.superClassExpressions ||= []).includes(restriction.inverseExpression))
              cls.superClassExpressions.push(restriction.inverseExpression);
            continue;
          }
          const property = restriction.onProperty;
          const objectProperty = ontology.objectProperties[property];
          const dataProperty = ontology.dataProperties[property];
          const useGraph = importSettings?.showPropertyRestrictionsGraphically !== false;
          const rememberText = () => {
            const text = restriction.redundantDataRangeText || restriction.fallbackExpression;
            if (text) representedRestrictions.add(text);
          };
          const addFallback = () => {
            const text = restriction.redundantDataRangeText || restriction.fallbackExpression;
            if (text && !(cls.superClassExpressions ||= []).includes(text)) {
              cls.superClassExpressions.push(text);
            }
          };

          const filler = restriction.allValuesFrom ?? restriction.someValuesFrom;
          if (filler !== null) {
            if (useGraph && objectProperty && !dataProperty && classes[filler] &&
                !(iri === filler && importSettings?.showPropertyRestrictionsGraphicallyNoLineToSelf === true)) {
              restrictions.push({...restriction, subject: iri, onClass: filler});
            } else {
              addFallback();
            }
            continue;
          }

          if (attributeMultiplicities.get(property)?.restrictions.has(restriction)) {
            rememberText();
            continue;
          }
          const multiplicity = formatCardinalityRange(restriction);
          const target = restriction.onClass;
          const domain = objectProperty?.domain;
          const range = objectProperty?.range;
          const objectMultiplicity = importSettings?.showObjectProperties !== false &&
            importSettings?.showObjectCardinalityRestrictionsAsMultiplicity !== false &&
            !restriction.inverse && target && domain?.length === 1 && domain[0] === iri &&
            range?.length === 1 && range[0] === target;
          const owner = objectMultiplicity ? objectProperty : null;
          if (owner && multiplicity && multiplicity !== '0..*' &&
              (!owner.multiplicity || owner.multiplicity === multiplicity)) {
            owner.multiplicity = multiplicity;
            rememberText();
          } else if (multiplicity && multiplicity !== '0..*' && useGraph && objectProperty && classes[target] &&
              (restriction.inverse ? iri === range?.[0] && target === domain?.[0] :
                iri === domain?.[0] && target !== range?.[0]) &&
              !(iri === target && importSettings?.showPropertyRestrictionsGraphicallyNoLineToSelf === true)) {
            restrictions.push({...restriction, subject: iri});
            rememberText();
          } else {
            addFallback();
          }
        }
      }

      if (importSettings?.showEquivalentClasses !== false && importSettings?.showEquivalentClassesType_graph !== false) {
        for (const target of cls.complementOf) complementOf.push({subject:iri,object:target});
      }

	  ontology.complementOf = complementOf;
	
	

	  
	  if((importSettings?.showDataProperties ?? true) === true){
	    for(let dp = 0; dp < cls.dataProperties.length; dp++){
		  let equivelentResult = [];
		  let superResult = [];
		  let disjointResult = [];
		  let dataProperty = ontology.dataProperties[cls.dataProperties[dp]];
		  
		  if((importSettings?.showDataPropertiesSubDataProperties ?? true) === true){
		    for(let sc = 0; sc < dataProperty.superProperties.length; sc++){
				let superProperty = dataProperty.superProperties[sc];
				const propertyValue = ontology.dataProperties[superProperty]?.prefixed || iriToPrefixed(superProperty, ontologyPrefixes);

				if (propertyValue) {
					superResult.push({
					  name: "super",
					  value: propertyValue,
					  input: "\u2286"+propertyValue,

					});
				}
		    }
		  }
			  if((importSettings?.showDataPropertiesDisjointDataProperties ?? true) === true){
			  for(let dc = 0; dc < dataProperty.disjointProperties.length; dc++){
				let disjointProperty = dataProperty.disjointProperties[dc];
				const propertyValue = ontology.dataProperties[disjointProperty]?.prefixed || iriToPrefixed(disjointProperty, ontologyPrefixes);

				if (propertyValue) {
					disjointResult.push({
					  name: "disjoint",
					  value: propertyValue,
					  input: "\u27C2"+propertyValue,

					});
				}
			  }
		  }
		  if((importSettings?.showDataPropertiesEquivalentDataProperties ?? true) === true){
			  for(let ec = 0; ec < dataProperty.equivalentProperties.length; ec++){
				let equivalentProperty = dataProperty.equivalentProperties[ec];
				const propertyValue = ontology.dataProperties[equivalentProperty]?.prefixed || iriToPrefixed(equivalentProperty, ontologyPrefixes);
				if (propertyValue) {
					equivelentResult.push({
					  name: "equivalent",
					  value: propertyValue,
					  input: "\u2261"+propertyValue,

					});
				}
			  }
		  }
		  
		  for(let sp = 0; sp < dataProperty.Qualifiers.length; sp++){
			  if (Array.isArray(dataProperty.Qualifiers[sp])) continue;
			  let mult = dataProperty.Qualifiers[sp].Multiplicity;
			  if(mult === "0..*" || mult === null) mult = "";
			  dataProperty.Qualifiers[sp] = [
				{name: "Property", value: dataProperty.Qualifiers[sp].Property},
				{name: "Type", value: dataProperty.Qualifiers[sp].Type},
				{name: "Multiplicity", value: mult}
		      ]
		  }
	  
		let equivalentProperties = `${equivelentResult.map(item => item.input).join(', ')}`;
		let superProperties = `${superResult.map(item => item.input).join(', ')}`;
		let disjointProperties = `${disjointResult.map(item => item.input).join(', ')}`;
		let ch = dataProperty.characteristics;
		let multiplicity = dataProperty.multiplicity || "";
		let functionalProperty = "false";
		
		if((importSettings?.showDataPropertiesIsFunctional ?? true) === true && ch.FunctionalProperty) functionalProperty = "true";

		let annotationsResult = [];
		
		if((importSettings?.showDataPropertyAnnotations ?? true) === true){
		
			if(dataProperty.label){
				let annotationType = "label";
				let value = dataProperty.label;
				let language = "";
			  annotationsResult.push({
				  name: "Annotation",
				  annotationType,
				  value,
				  language,
				  input: value
				});
		   }
			for(let an = 0; an < dataProperty.annotations.length; an++){
			  let annotation = dataProperty.annotations[an];
			  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
			  let value = annotation.v;
			  let language = annotation.lang || "";

			  if (value !== null && annotationType !== null) {
				annotationsResult.push({
				  name: "Annotation",
				  annotationType,
				  value,
				  language,
				  input: value
				});
			  }
			}
		} else {
			dataProperty.annotations = [];
			dataProperty.label = null;
		}

		let annotationsInput = annotationsResult.map(item => {
		  const lang = item.language ? `@${item.language}` : '';
		  return `${item.annotationType} : ${item.value}${lang}`;
		}).join(', ');

		let attrName = dataProperty.prefixed || " ";
		if(dataProperty.Qualifiers.length === 0){
		    cls.dataProperties[dp] = [
				  {name:"Name",value:attrName},
				  {name:"Type",value:dataProperty.rangeExpressionIssue ? "" :
                    (dataProperty.rangeExpression || formatDatatypeForUI(dataProperty.range[0], ontology) || "").trim()},
				  {name:"Multiplicity",value:multiplicity},
				  {name:"Annotation",input:annotationsInput, value:JSON.stringify(annotationsResult)},
				  {name:"IsFunctional",value:functionalProperty},
				  {name:"EquivalentProperties",input:equivalentProperties, value:JSON.stringify(equivelentResult)},
				  {name:"SuperProperties",input:superProperties, value:JSON.stringify(superResult)},
				  {name:"DisjointProperties",input:disjointProperties, value:JSON.stringify(disjointResult)}
				]
	        }
		}
	   
	   
	   	if((importSettings?.showObjectProperties ?? true) === true && (importSettings?.showObjectPropertiesType_text) === true){
			for(let op = 0; op < cls.objectProperties.length; op++){
	
			  let equivelentResult = [];
			  let superResult = [];
			  let disjointResult = [];
			  let dataProperty = ontology.objectProperties[cls.objectProperties[op]];
			  if (dataProperty.Qualifiers.length) continue;
			  
			  if((importSettings?.showObjectPropertiesSubObjectProperties ?? true) === true){
				for(let sc = 0; sc < dataProperty.superProperties.length; sc++){
					let superProperty = dataProperty.superProperties[sc];
					const propertyValue = ontology.objectProperties[superProperty]?.prefixed || iriToPrefixed(superProperty, ontologyPrefixes);

					if (propertyValue) {
						superResult.push({
						  name: "super",
						  value: propertyValue,
						  input: "\u2286"+propertyValue,

						});
					}
				}
			  }
			  if((importSettings?.showObjectPropertiesDisjointObjectProperties ?? true) === true){
				  for(let dc = 0; dc < dataProperty.disjointProperties.length; dc++){
					let disjointProperty = dataProperty.disjointProperties[dc];
					const propertyValue = ontology.objectProperties[disjointProperty]?.prefixed || iriToPrefixed(disjointProperty, ontologyPrefixes);

					if (propertyValue) {
						disjointResult.push({
						  name: "disjoint",
						  value: propertyValue,
						  input: "\u27C2"+propertyValue,

						});
					}
				  }
			  }
			  if((importSettings?.showObjectPropertiesEquivalentObjectProperties ?? true) === true){
				  for(let ec = 0; ec < dataProperty.equivalentProperties.length; ec++){
					let equivalentProperty = dataProperty.equivalentProperties[ec];
					const propertyValue = ontology.objectProperties[equivalentProperty]?.prefixed || iriToPrefixed(equivalentProperty, ontologyPrefixes);
					if (propertyValue) {
						equivelentResult.push({
						  name: "equivalent",
						  value: propertyValue,
						  input: "\u2261"+propertyValue,

						});
					}
				  }
			  }
			  let equivalentProperties = `${equivelentResult.map(item => item.input).join(', ')}`;
			  let superProperties = `${superResult.map(item => item.input).join(', ')}`;
			  let disjointProperties = `${disjointResult.map(item => item.input).join(', ')}`;
			  let ch = dataProperty.characteristics;
			  let multiplicity = dataProperty.multiplicity || "";
			  let functionalProperty = "false";
			
			  if((importSettings?.showDataPropertiesIsFunctional ?? true) === true && ch.FunctionalProperty) functionalProperty = "true";

			  let annotationsResult = [];
			
			  if((importSettings?.showDataPropertyAnnotations ?? true) === true){
			
				if(dataProperty.label){
					let annotationType = "label";
					let value = dataProperty.label;
					let language = "";
				  annotationsResult.push({
					  name: "Annotation",
					  annotationType,
					  value,
					  language,
					  input: value
					});
				}
				for(let an = 0; an < dataProperty.annotations.length; an++){
				  let annotation = dataProperty.annotations[an];
				  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
				  let value = annotation.v;
				  let language = annotation.lang || "";

				  if (value !== null && annotationType !== null) {
					annotationsResult.push({
					  name: "Annotation",
					  annotationType,
					  value,
					  language,
					  input: value
					});
				  }
				}
			  }
				
			  let annotationsInput = annotationsResult.map(item => {
				const lang = item.language ? `@${item.language}` : '';
				return `${item.annotationType} : ${item.value}${lang}`;
			  }).join(', ');
				

			  let attrName = dataProperty.prefixed || " ";
			  cls.dataProperties.push([
					  {name:"Name",value:attrName},
					  {name:"Type",value:ontology.classes[dataProperty.range[0]].prefixed},
					  {name:"Multiplicity",value:multiplicity},
					  {name:"Annotation",input:annotationsInput, value:JSON.stringify(annotationsResult)},
					  {name:"IsFunctional",value:functionalProperty},
					  {name:"EquivalentProperties",input:equivalentProperties, value:JSON.stringify(equivelentResult)},
					  {name:"SuperProperties",input:superProperties, value:JSON.stringify(superResult)},
					  {name:"DisjointProperties",input:disjointProperties, value:JSON.stringify(disjointResult)}
			  ])
			}
		  }
	   
	   
      }

      const relationText = target => classes[target]?.prefixed ||
        classes[target]?.equivalentClassExpressions?.[0];
      const definition = cls.prefixed === '' ? cls.equivalentClassExpressions?.[0] : null;
      const rows = (field, values) => [...new Set(values.filter(Boolean))].map(value => [{name:field, value}]);

      const superclassRows = [];
      if (importSettings?.showSubclasses !== false) {
        for (const target of new Set(cls.superClasses)) {
          if (!classes[target]) continue;
          if (importSettings?.showSubclassesType_graph !== false) (superClasses[target] ||= []).push(iri);
          if (importSettings?.showSubclassesType_text === true) superclassRows.push(relationText(target));
        }
        for (const expression of cls.superClassExpressions || []) {
          if (!representedRestrictions.has(expression) && showImportedSuperExpression(expression, importSettings, cls)) {
            superclassRows.push(expression);
          }
        }
      }
      cls.superClasses = rows('SuperClass', superclassRows);
      ontology.superClasses = superClasses;

      const disjointRows = [];
      if (showDisjoint) {
        for (const target of new Set(cls.disjointWith)) {
          if (!classes[target]) continue;
          if (showDisjointGraph) disjointClasses.push([iri,target]);
          if (showDisjointText) disjointRows.push(relationText(target));
        }
        for (const target of namedDisjointText.get(iri) || []) disjointRows.push(relationText(target));
        disjointRows.push(...importedDisjointExpressions(cls,ontology,importSettings));
      }
      cls.disjointWith = rows('DisjointClass', disjointRows);

      const equivalentRows = definition ? [definition] : [];
      if (importSettings?.showEquivalentClasses !== false) {
        for (const target of new Set(cls.equivalentClasses)) {
          if (!classes[target]) continue;
          if (importSettings?.showEquivalentClassesType_graph !== false) equivalentClasses.push([iri,target]);
          if (importSettings?.showEquivalentClassesType_text === true) equivalentRows.push(relationText(target));
        }
        if (importSettings?.showEquivalentClassesType_graph === false &&
            importSettings?.showEquivalentClassesType_text === true) {
          equivalentRows.push(...cls.complementOf.map(classOperand).filter(Boolean).map(operand=>'not '+operand));
        }
        equivalentRows.push(...(cls.equivalentClassExpressions || []).filter(expression=>
          showImportedClassExpressionRestriction(expression,importSettings,cls)));
      }
      cls.equivalentClasses = rows('EquivalentClass', equivalentRows);

	  if((importSettings?.showKeys ?? true) === true){
	    for(let k = 0; k < cls.keys.length; k++){
		  let key = cls.keys[k];
		  let result = [];
		  for(let p = 0; p < key.length; p++){
			  let chain = key[p];
			  let chainValue;
			  if(chain.kind === "data") chainValue = ontology.dataProperties[chain.iri]?.prefixed || null;
			  else chainValue = ontology.objectProperties[chain.iri]?.prefixed || null;
			  if(chainValue !== null){
				  let chainInput = chainValue;
				  if(chain.inverse === true) chainInput = "inv("+ chainInput+")";
				  result.push(
					{
						name: "Key",
						value: chainValue,
						input: chainInput,
						delimiter: " + ",
						subCompartments: [
							{ name: "Property", value: chainValue, input: chainInput },
							{ name: "Inverse", value: chain.inverse, input: "" }
						]
					})
			  }

		  }

		  let chainProperties = `${result.map(item => item.input).join(' + ')}`;
		  cls.keys[k] = [{name:"Key",input:chainProperties, value:JSON.stringify(result)}]
	    }
      } else cls.keys = [];
	}
  }
  
	const createdLinks = {};
	// v0.13: identity relations are assembled only AFTER individual objFacts
	// have been examined. Finalizing them here yielded empty graphical sets.
	if ((importSettings?.showEquivalentClassesGraphicsGroupAsBoxes ?? true) === true) {
    equivalentClasses = groupAnnotatedAxiomChains('EquivalentClasses',equivalentClasses,
      ontology.graphicalAxiomAnnotations,groupDisjointClasses);
  }
	else equivalentClasses = uniqueUndirectedPairs(equivalentClasses);
	ontology.equivalentClasses = equivalentClasses;
	let dc;
	if((importSettings?.showDisjointClassesGraphicsGroupAsBoxes ?? true) === true) dc = groupDisjointClasses(disjointClasses);
	else dc = uniqueUndirectedPairs(disjointClasses);
	ontology.allDisjointClasses = ontology.allDisjointClasses.concat(dc);

	// before the loop
	const objectProperties = ontology.objectProperties;
  ontology.graphicalSuperProperties = importSettings?.showObjectProperties !== false &&
    importSettings?.showObjectPropertiesSubObjectProperties !== false ?
    Object.entries(objectProperties).flatMap(([sub, property]) => property.superProperties.flatMap(sup =>
      property.Qualifiers.length && objectProperties[sup]?.Qualifiers.length ? [[sub,sup]] : [])) : [];

	const handled = new Set(); // to skip creating a second link for the inverse partner



	// main loop
  if((importSettings?.showObjectProperties ?? true) === true){
	for (const iri in objectProperties) {
	  if (handled.has(iri)) continue;

	  const ob = objectProperties[iri];
	  if (!ob.Qualifiers.length && importSettings?.showObjectPropertiesType_graph !== true) continue;
	  
	  if(ob.domain.length > 1){
		const classExpr = ob.domain.map(classOperand);
		if (!classExpr.every(Boolean)) continue;
		const foundUnion = findClassByEquivalentExpression(classes, classExpr, 'and');
		let classExprString = classExpr.join(" and ");
		if(foundUnion){
			ob.domain = [];
			ob.domain.push(foundUnion.iri);
		} else {
			classes[classExprString] = {
				"iri": classExprString,
				"prefixed": "",
				"label": null,
				"comment": null,
				"annotations": [],
				"kind": "Class",
				"superClasses": [],
				"equivalentClasses": [
					[
						{
							"name": "EquivalentClass",
							"value": classExprString
						}
					]
				],
				"disjointWith": [],
				"restrictions": [],
				"keys": [],
				"objectProperties": [
					ob.iri
				],
				"dataProperties": [],
				"complementOf": [],
				"instances": [],
				"equivalentClassExpressions": [
					classExprString
				]
			}
			ob.domain = [];
			ob.domain.push(classExprString);
		}	
	  }
	  if(ob.range.length > 1){
		const classExpr = ob.range.map(classOperand);
		if (!classExpr.every(Boolean)) continue;
		const foundUnion = findClassByEquivalentExpression(classes, classExpr, 'and');
		let classExprString = classExpr.join(" and ");
		if(foundUnion){
			ob.range = [];
			ob.range.push(foundUnion.iri);
		} else {
			classes[classExprString] = {
				"iri": classExprString,
				"prefixed": "",
				"label": null,
				"comment": null,
				"annotations": [],
				"kind": "Class",
				"superClasses": [],
				"equivalentClasses": [
					[
						{
							"name": "EquivalentClass",
							"value": classExprString
						}
					]
				],
				"disjointWith": [],
				"restrictions": [],
				"keys": [],
				"objectProperties": [
					ob.iri
				],
				"dataProperties": [],
				"complementOf": [],
				"instances": [],
				"equivalentClassExpressions": [
					classExprString
				]
			}
			ob.range = [];
			ob.range.push(classExprString);
		}
	  }
	  
	  if (!(ob.domain?.length === 1 && ob.range?.length === 1)) continue;

	  // Detect an inverse partner with swapped domain/range
	  const invIri = Array.isArray(ob.inverseOf) && ob.inverseOf.length ? ob.inverseOf[0] : null;
	  let inv = null, collapseWithInverse = false;
	  // showObjectPropertiesMergeInverse
	  if((importSettings?.showObjectPropertiesMergeInverse ?? true) === true && ob.Qualifiers.length === 0){
		  if (invIri && objectProperties[invIri] && !objectProperties[invIri].Qualifiers.length) {
			inv = objectProperties[invIri];

			const obD = ob.domain[0], obR = ob.range[0];
			const invHasSingleDR = inv.domain?.length === 1 && inv.range?.length === 1;
			if (invHasSingleDR) {
			  const invD = inv.domain[0], invR = inv.range[0];
			  // same types, swapped positions
			  collapseWithInverse = (obD === invR) && (obR === invD);
			}
		  }
	  }
	  // Choose a primary to avoid creating two links (use lexicographic IRI order)
	  if (collapseWithInverse) {
		const primary = iri < invIri ? iri : invIri;
		const secondary = iri < invIri ? invIri : iri;

		if (iri !== primary) {
		  // The secondary one is skipped; the primary will create the link
		  handled.add(iri);

		  continue;
		}
		// Ensure we don't process secondary later
		handled.add(secondary);
		objectProperties[secondary].handled = true;
	  } else { ob.inverseOf = []}
	
		
	  // createdLinks[iri] = cl;
	  if((importSettings?.showObjectPropertiesSubObjectProperties ?? true) === true){
		  for(let sp = 0; sp < ob.superProperties.length; sp++){
			ob.superProperties[sp] = [{ name: "SuperProperty", value: objectProperties[ob.superProperties[sp]]?.prefixed || iriToPrefixed(ob.superProperties[sp], ontologyPrefixes)}];
		  }
	  } else ob.superProperties = [];
	  if((importSettings?.showObjectPropertiesDisjointObjectProperties ?? true) === true){
		  for(let dp = 0; dp < ob.disjointProperties.length; dp++){
			ob.disjointProperties[dp] = [{ name: "DisjointProperty", value: objectProperties[ob.disjointProperties[dp]]?.prefixed || iriToPrefixed(ob.disjointProperties[dp], ontologyPrefixes)}];
		  }
	  } else ob.disjointProperties = [];
	  if((importSettings?.showObjectPropertiesEquivalentObjectProperties ?? true) === true){
		  for(let ep = 0; ep < ob.equivalentProperties.length; ep++){
			ob.equivalentProperties[ep] = [{ name: "EquivalentProperty", value: objectProperties[ob.equivalentProperties[ep]]?.prefixed || iriToPrefixed(ob.equivalentProperties[ep], ontologyPrefixes)}];
		  }
	  } else ob.equivalentProperties = [];
	  
	  for(let sp = 0; sp < ob.Qualifiers.length; sp++){
		  let mult = ob.Qualifiers[sp].Multiplicity;
		  if(mult === "0..*" || mult === null) mult = "";
		ob.Qualifiers[sp] = [
			{name: "Property", value: ob.Qualifiers[sp].Property},
			{name: "Type", value: ob.Qualifiers[sp].Type},
			{name: "Multiplicity", value: mult}
	   ]
	  }

	  ob.annotations = importSettings?.showObjectPropertyAnnotations === false ? [] :
        objectPropertyAnnotationRows(ob, ontology.annotationProperties);
	  if((importSettings?.showObjectPropertiesPropertyChains ?? true) === true){
	    for(let pc = 0; pc < ob.propertyChains.length; pc++){
		  let propertyChain = ob.propertyChains[pc];
		  let result = [];
		  for(let p = 0; p < propertyChain.length; p++){
			  let chain = propertyChain[p];
			  let chainValue = objectProperties[chain.iri]?.prefixed || null;
			  if(chainValue !== null){
				  let chainInput = chainValue;
				  if(chain.inverse === true) chainInput = "inv("+ chainInput+")";
				  result.push(
					{
						name: "PropertyChain",
						value: chainValue,
						input: chainInput,
						delimiter: " o ",
						subCompartments: [
							{ name: "Property", value: chainValue, input: chainInput },
							{ name: "Inverse", value: chain.inverse, input: "" }
						]
					})
			  }

		  }

		  let chainProperties = `${result.map(item => item.input).join(' o ')}`;
		  ob.propertyChains[pc] = [{name:"PropertyChain",input:chainProperties, value:JSON.stringify(result)}]
	    }
	  }
	  
	  if (ob.characteristics.FunctionalProperty && (importSettings?.showObjectPropertiesIsFunctional ?? true) === true)        ob.FunctionalProperty = true;
	  if (ob.characteristics.InverseFunctionalProperty && (importSettings?.showObjectPropertiesIsInverSefunctional ?? true) === true) ob.InverseFunctionalProperty = true;
	  if (ob.characteristics.TransitiveProperty && (importSettings?.showObjectPropertiesIsTransitive ?? true) === true)        ob.TransitiveProperty = true;
	  if (ob.characteristics.SymmetricProperty && (importSettings?.showObjectPropertiesIsSymmetric ?? true) === true)         ob.SymmetricProperty = true;
	  if (ob.characteristics.AsymmetricProperty && (importSettings?.showObjectPropertiesIsAsymmetric ?? true) === true)        ob.AsymmetricProperty = true;
	  if (ob.characteristics.ReflexiveProperty && (importSettings?.showObjectPropertiesIsReflexive ?? true) === true)         ob.ReflexiveProperty = true;
	  if (ob.characteristics.IrreflexiveProperty && (importSettings?.showObjectPropertiesIsIrreflexive ?? true) === true)       ob.IrreflexiveProperty = true;
	  
	  // If collapsing with inverse, record its info into *Inv compartments
	  if (collapseWithInverse && inv) {
		ob.prefixedInv = inv.prefixed;
		// CharacteristicsInv
	  if (inv.characteristics.FunctionalProperty && (importSettings?.showObjectPropertiesIsFunctional ?? true) === true)        ob.FunctionalPropertyInv = true;
	  if (inv.characteristics.InverseFunctionalProperty && (importSettings?.showObjectPropertiesIsInverSefunctional ?? true) === true) ob.InverseFunctionalPropertyInv = true;
	  if (inv.characteristics.TransitiveProperty && (importSettings?.showObjectPropertiesIsTransitive ?? true) === true)        ob.TransitivePropertyInv = true;
	  if (inv.characteristics.SymmetricProperty && (importSettings?.showObjectPropertiesIsSymmetric ?? true) === true)         ob.SymmetricPropertyInv = true;
	  if (inv.characteristics.AsymmetricProperty && (importSettings?.showObjectPropertiesIsAsymmetric ?? true) === true)        ob.AsymmetricPropertyInv = true;
	  if (inv.characteristics.ReflexiveProperty && (importSettings?.showObjectPropertiesIsReflexive ?? true) === true)         ob.ReflexivePropertyInv = true;
	  if (inv.characteristics.IrreflexiveProperty && (importSettings?.showObjectPropertiesIsIrreflexive ?? true) === true)       ob.IrreflexivePropertyInv = true;

		// MultiplicityInv (if you compute/display inverse multiplicity)
		if (inv.multiplicity) { ob.multiplicityInv = inv.multiplicity;}
		 
		ob.superPropertiesInv = [];
		if((importSettings?.showObjectPropertiesSubObjectProperties ?? true) === true){
		  for (const sp of inv.superProperties || []) {
			ob.superPropertiesInv.push([{ name: "SuperProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes) } ])
		  }
		}
		ob.disjointPropertiesInv = [];
		if((importSettings?.showObjectPropertiesDisjointObjectProperties ?? true) === true){
		  for (const sp of inv.disjointProperties || []) {
			ob.disjointPropertiesInv.push([{ name: "DisjointProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes)}])
		  }
		}
		ob.equivalentPropertiesInv = [];
		if((importSettings?.showObjectPropertiesEquivalentObjectProperties ?? true) === true){
		  for (const sp of inv.equivalentProperties || []) {
		    ob.equivalentPropertiesInv.push([{ name: "EquivalentProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes) }])
		  }
		}
		ob.annotationsInv = importSettings?.showObjectPropertyAnnotations === false ? [] :
          objectPropertyAnnotationRows(inv, ontology.annotationProperties);
		ob.propertyChainsInv = [];
		if((importSettings?.showObjectPropertiesPropertyChains ?? true) === true){
			for(let pc = 0; pc < inv.propertyChains.length; pc++){
			  let propertyChain = inv.propertyChains[pc];
			  let result = [];
			  for(let p = 0; p < propertyChain.length; p++){
				  let chain = propertyChain[p];
				  let chainValue = objectProperties[chain.iri]?.prefixed || null;
				  if(chainValue !== null){
					  let chainInput = chainValue;
					  if(chain.inverse === true) chainInput = "inv("+ chainInput+")";
					  result.push(
						{
							name: "PropertyChainInv",
							value: chainValue,
							input: chainInput,
							delimiter: " o ",
							subCompartments: [
								{ name: "Property", value: chainValue, input: chainInput },
								{ name: "Inverse", value: chain.inverse, input: "" }
							]
						})
				  }

			  }

			  let chainProperties = `${result.map(item => item.input).join(' o ')}`;
			  ob.propertyChainsInv[pc] = [{name:"PropertyChain",input:chainProperties, value:JSON.stringify(result)}]
			}
		}
	  }
		// objectProperties[iri] = ob;
	}
	}
	
	

	restrictions = combineRestrictions(restrictions)
	ontology.restrictions = restrictions;
	ontology.individualList = {};
	
	if((importSettings?.showIndividuals ?? true) === true){
		let individuals = ontology.individuals;
		let objectPropertyAssertions = [];
		for (const iri in individuals) {
		  const individ = individuals[iri];
		  
		  // if((importSettings?.showIndividualsType_object ?? true) === true || individ.types.length > 1){
		  if(iri.startsWith('_:') || (importSettings?.showIndividualsType_object ?? true) === true){
			  
			  if((importSettings?.showIndividualClassAssertions ?? true) === true){
                const graph = importSettings?.showClasses !== false && importSettings?.showClassAssertionsType_graph === true;
                const types = visibleImportedIndividualTypes(individ.types, classes, importSettings,redundantTypes.get(iri));
                if (graph) individ.classID = types;
                if (importedClassAssertionTextVisible(importSettings)) {
                  individ.className = importedIndividualClassName(types, classes, ontology.prefixes);
                }
			  }
			 if((importSettings?.showIndividualAnnotations ?? true) === true){
			   for(let an = 0; an < individ.annotations.length; an++){
				  let annotation = individ.annotations[an];
				  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
				  let value = annotation.v;
				  let language = annotation.lang || "";
				  if(value !== null && annotationType !== null){
						individ.annotations[an] = [
						  {name:"AnnotationType",value:annotationType},
						  {name:"Value",value:value},
						  {name:"Language",value:language},
						]
				  }
				}
			 } else {individ.label = null; individ.annotations = []}
			 let dataFacts = individ.dataFacts;
			 individ.dataPropertyAssertions = [];
			 individ.negativeDataPropertyAssertions = [];
			 individ.differentIndividuals = [];
			 individ.sameIndividuals = [];
			 for(let df = 0; df < dataFacts.length; df++){
				let dataFact = dataFacts[df];
				if (dataFact.qualifierBox) continue;
				let dp = ontology.dataProperties[dataFact.p]?.prefixed || iriToPrefixed(dataFact.p, ontologyPrefixes);
				let t = dataFact.lang ? `@${dataFact.lang}` : getDatatypeLocalName(dataFact.dt);
				let value = dataFact.value;
				let negative = dataFact.negative

				if(dp || value){
					if((importSettings?.showIndividualsDataPropertyAssertions ?? true) === true && !negative){
						individ.dataPropertyAssertions.push([
					   {name:"Property",value:dp},
					   {name:"Value",value:value},
						{name:"Type",value:t}])
					} else if(negative && (importSettings?.showIndividualsNegativeDataPropertyAssertions ?? true) === true) {
						individ.negativeDataPropertyAssertions.push([
					   {name:"Property",value:dp},
					   {name:"Value",value:value},
						{name:"Type",value:t}])
					}
				}
			 }
			 let objFacts = individ.objFacts;
			 for(let df = 0; df < objFacts.length; df++){
				let objFact = objFacts[df];
				if (objFact.qualifierBox && !ontology.graphicalAxiomAnnotations.some(record =>
                  record.type === (objFact.negative ? 'NegativeObjectPropertyAssertion' : 'ObjectPropertyAssertion') &&
                  record.property === objFact.p && record.operands[0] === iri && record.operands[1] === objFact.object)) continue;
				let op = objFact.p;
				let ontologyPrefixes = ontology.prefixes;
				let ob = individuals[objFact.object]?.prefixed || iriToPrefixed(objFact.object, ontologyPrefixes);
				if(op || ob){

					if(op === OWL + 'differentFrom'){
						if (importSettings?.showDifferentIndividuals === false) continue;
						if((importSettings?.showDifferentIndividualsType_graph ?? true) === true){
							differentIndivids.push([objFact.object, iri]);
						}
						if((importSettings?.showDifferentIndividualsType_text ?? true) === true){
							individ.differentIndividuals.push([
								{name:"Individual",value:ob}])
						}
					} else if(op === OWL + 'sameAs'){
						if (importSettings?.showSameIndividuals === false) continue;
						if((importSettings?.showSameIndividualsType_graph ?? true) === true){
							sameAsIndivids.push([objFact.object, iri]);
						}
						if((importSettings?.showSameIndividualsType_text ?? true) === true){
						  individ.sameIndividuals.push([
							{name:"Individual",value:ob}])
							// Horizontal line belongs to the UI element, not the DTO.
						}
					} else {
						let prefixedOP = ontology.objectProperties[op]?.prefixed || iriToPrefixed(op, ontologyPrefixes);
						if((importSettings?.showIndividualsObjectPropertyAssertions ?? true) === true && objFact.negative !== true){
							objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative})
						}
						if((importSettings?.showIndividualsNegativeObjectPropertyAssertions ?? true) === true && objFact.negative === true){
							objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative})
						}
					}
				}
			 }
		  } else if(importSettings?.showSameIndividualsType_class_list  === true && typeof individ.types[0] !== "undefined"){

			for(let c = 0; c < individ.types.length; c++){
			
				const classObject = ontology.classes[individ.types[c]];
				if (!classObject) continue;
				if(!classObject.individuals)classObject.individuals = [];
				let classInstances = classObject.individuals;
				let classInstanceList = [];
				classInstanceList.push({
					"id": "IRI",
					"name": "IRI",
					"value": individ.prefixed,
					"input": individ.prefixed
				})
				classInstances.push([{name:"Individual", input:individ.prefixed, value:JSON.stringify(classInstanceList)}])
			}
			
			let objFacts = individ.objFacts;
			 for(let df = 0; df < objFacts.length; df++){
				let objFact = objFacts[df];
				if (objFact.qualifierBox) continue;
				let op = objFact.p;
				let ontologyPrefixes = ontology.prefixes;
				let ob = individuals[objFact.object]?.prefixed || iriToPrefixed(objFact.object, ontologyPrefixes);
				if(op || ob){

					if(op === "http://www.w3.org/2002/07/owl#differentFrom" && (importSettings?.showDifferentIndividuals ?? true) === true){
						
					} else if(op === "http://www.w3.org/2002/07/owl#sameAs" && (importSettings?.showSameIndividuals ?? true) === true){
					
					} else {
						let prefixedOP = ontology.objectProperties[op]?.prefixed || iriToPrefixed(op, ontologyPrefixes);
						if((importSettings?.showIndividualsObjectPropertyAssertions ?? true) === true && objFact.negative !== true){
							objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative, createLink:false})
						}
						if((importSettings?.showIndividualsNegativeObjectPropertyAssertions ?? true) === true && objFact.negative === true){
							objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative, createLink:false})
						}
					}
				}
			 }
			
		  } else if(importSettings?.showSameIndividualsType_object_list  === true && typeof individ.types[0] !== "undefined"){
			
			let instanceList = []
			
			for(let c = 0; c < individ.types.length; c++){
				
				const classObject = ontology.classes[individ.types[c]];
				let individClass = individ.types[c];
				
				if(!ontology.individualList[individClass]) ontology.individualList[individClass] = [];
				 ontology.individualList[individClass].push(individ);
				
					
				// ontology.individualList = {}
				// if(!classObject.individuals)classObject.individuals = [];
				// let classInstances = classObject.individuals;
				// let classInstanceList = [];
				// classInstanceList.push({
					// "id": "IRI",
					// "name": "IRI",
					// "value": individ.prefixed,
					// "input": individ.prefixed
				// })
				// classInstances.push([{name:"Individual", input:individ.prefixed, value:JSON.stringify(classInstanceList)}])
			}
			
			 let objFacts = individ.objFacts;
			 for(let df = 0; df < objFacts.length; df++){
				let objFact = objFacts[df];
				if (objFact.qualifierBox) continue;
				let op = objFact.p;
				let ontologyPrefixes = ontology.prefixes;
				let ob = individuals[objFact.object]?.prefixed || iriToPrefixed(objFact.object, ontologyPrefixes);
				if(op || ob){

					if(op === "http://www.w3.org/2002/07/owl#differentFrom" && (importSettings?.showDifferentIndividuals ?? true) === true){
						
					} else if(op === "http://www.w3.org/2002/07/owl#sameAs" && (importSettings?.showSameIndividuals ?? true) === true){
					
					} else {
						let prefixedOP = ontology.objectProperties[op]?.prefixed || iriToPrefixed(op, ontologyPrefixes);
						if((importSettings?.showIndividualsObjectPropertyAssertions ?? true) === true && objFact.negative !== true){
							objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative, createLink:false})
						}
						if((importSettings?.showIndividualsNegativeObjectPropertyAssertions ?? true) === true && objFact.negative === true){
							objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative, createLink:false})
						}
					}
				}
			 }
		  }
		}
		if(importSettings?.showSameIndividualsType_class_list  === true || importSettings?.showSameIndividualsType_object_list  === true ){
			ontology.individuals = Object.fromEntries(Object.entries(individuals).filter(([iri]) => iri.startsWith('_:')));
		}
		ontology.objectPropertyAssertions = objectPropertyAssertions;
	} else {ontology.individuals = {}}

	// v0.13: OWL identity pairs were collected inside the individual loop.
	// Keep explicit owl:AllDifferent lists even when graph display is disabled.
	const importedAllDifferentV13 = Array.isArray(ontology.allDifferent)
	  ? ontology.allDifferent.filter(g => Array.isArray(g) && new Set(g).size >= 2).map(g => [...new Set(g)])
	  : [];
	const pairsDifferentV13 = (importSettings?.showDifferentIndividualsGraphicsGroupAsBoxes ?? true)
	  ? groupDisjointClasses(differentIndivids) : uniqueUndirectedPairs(differentIndivids);
	const seenDifferentV13 = new Set(importedAllDifferentV13.map(g => JSON.stringify([...g].sort())));
	for (const group of pairsDifferentV13) {
	  const key = JSON.stringify([...new Set(group)].sort());
	  if (!seenDifferentV13.has(key)) {
	    importedAllDifferentV13.push(group); seenDifferentV13.add(key);
	  }
	}
	ontology.allDifferent = importedAllDifferentV13;
	// owl:sameAs is transitive. In grouped-box mode, connected components
	// represent equivalence classes even when the input only has A=B, B=C.
	ontology.sameAsIndivids = (importSettings?.showSameIndividualsGraphicsGroupAsBoxes ?? true)
	  ? groupAnnotatedAxiomChains('SameIndividual',sameAsIndivids,ontology.graphicalAxiomAnnotations,identityComponentsV13)
    : uniqueUndirectedPairs(sameAsIndivids);

	if ((importSettings?.showDataTypes ?? true) === true) {
	  for (const dt of Object.values(ontology.dataTypes)) {
	    dt.definitionExpression = buildDatatypeDefinitionForUI(dt,ontology);
	  }
	} else {
	  ontology.dataTypes = {};
	}
	
	if((importSettings?.showAnnotationPropertyDefs ?? true) === true){
		
	} else {
		ontology.annotationProperties = {};
	}
  const visibleAnonymousOperands = new Set([
    ...Object.keys(superClasses), ...Object.values(superClasses).flat(),
    ...ontology.equivalentClasses.flat(), ...ontology.allDisjointClasses.flat(),
    ...restrictions.flatMap(item => [item.subject, item.onClass]),
    ...complementOf.flatMap(item => [item.subject, item.object]),
    ...Object.values(ontology.individuals).flatMap(individual => individual.classID || []),
    ...Object.keys(ontology.individualList)
  ]);
  for (const property of [...Object.values(ontology.objectProperties), ...Object.values(ontology.dataProperties)]) {
    for (const iri of [...(property.domain || []), ...(property.range || [])]) visibleAnonymousOperands.add(iri);
  }
  for (const [iri, cls] of Object.entries(classes)) {
    if (cls.classAxiomOperandOnly && !visibleAnonymousOperands.has(iri) &&
        !cls.superClasses.length && !cls.disjointWith.length && cls.equivalentClasses.length <= 1 &&
        !cls.keys.length && !cls.annotations.length) delete classes[iri];
  }
	return ontology;
}

async function getImportParameters(projectId = Session.get("activeProject")){
  try {
	const proj = await Projects.findOneAsync({ _id: projectId });
    // const res = await fetch("/OWLGrEd_ImportSettings/ontology-loading-preferences.json", {
      // cache: "no-store",
    // });
    // if (!res.ok) throw new Error("HTTP " + res.status);
    const jsonString = proj?.OWLGrEdimportParameters;
	const json = JSON.parse(jsonString);
    return json && typeof json === 'object' && !Array.isArray(json) ? json : {};
  } catch (err) {
    console.error("Failed to load ontology loading preferences", err);
    return {};
  }
}

async function visualizeOntology(ontology, importSettings){
  const graphicalInverse = graphicalInverseRestrictions(ontology,importSettings);
  ontology = projectAnonymousDisjointUnions(ontology);
  ontology = projectPropertyEquivalence(projectPropertyDisjointness(ontology).ontology).ontology;
    	
	// console.log("OOOOOO", ontology, importSettings)
	let prefixes = ontology.prefixes;
	let newPosition = { height: 150, width: 400, x: 10, y: 10};
	let pr = await Create_New_OWLGrEd_Element(newPosition, "Namespaces", false)
	for (const iri in prefixes) {
		if(iri === "") pr.setCompartmentValue("Dafault Namespace", prefixes[iri], "Default: <"+ prefixes[iri] + ">")
		else {
			await pr.addCompartmentSubCompartments2("Namespaces declarations",[
			{name:"Prefix",value:iri},
			{name:"Namespace",value:prefixes[iri]}
			])
		}
	}

	let classes = ontology.classes;
	let createdClasses = {};
	let restrictions = [];
	let complementOf = [];
	let superClasses = {};
	let disjointClasses = [];
	let equivalentClasses = [];
	let differentIndivids = [];
	let sameAsIndivids = [];
	let x = 300;
	let y = 300;
	
  const attributeMultiplicities = projectAttributeMultiplicities(ontology, importSettings);
  for (const [iri, {multiplicity}] of attributeMultiplicities) ontology.dataProperties[iri].multiplicity = multiplicity;
  const representedAttributeText = new Set([...attributeMultiplicities.values()]
    .flatMap(({classIri,restrictions}) => [...restrictions].map(restriction =>
      JSON.stringify([classIri, restriction.redundantDataRangeText || restriction.fallbackExpression]))));

  if((importSettings?.showClasses ?? true) === true){
	for (const iri in classes) {
	  const cls = classes[iri];

	  newPosition = { height: 150, width: 150, x: x, y: y};
	  y = y + 20;
	  let cl = await Create_New_OWLGrEd_Element(newPosition, "Class", false)
	  cl.setCompartmentValue("Name", cls.prefixed, cls.prefixed)
	  createdClasses[iri] = cl;
	  if((importSettings?.showClassAnnotations ?? true) === true){
		if(cls.label){
		  await cl.addCompartmentSubCompartments2("Annotation",[
				  {name:"AnnotationType",value:"label"},
				  {name:"Value",value:cls.label},
				  {name:"Language",value:""},
				])
		}

		for(let an = 0; an < cls.annotations.length; an++){
		  let annotation = cls.annotations[an];
		  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
		  let value = annotation.v;
		  let language = annotation.lang || "";
		  if(value !== null && annotationType !== null){
			await cl.addCompartmentSubCompartments2("Annotation",[
				  {name:"AnnotationType",value:annotationType},
				  {name:"Value",value:value},
				  {name:"Language",value:language},
				])
		  }
		}
	  }
	  
	  // Same restriction decisions as createOntologyStructure(), but render
	  // text directly into the Class box instead of rewriting cls.superClasses.
	  if ((importSettings?.showPropertyRestrictions ?? true) === true) {
		let hasTextualRestrictions = false;
		const ontologyPrefixes = ontology.prefixes;

		for (const restriction of (cls.restrictions || [])) {
		  // parseRestriction() may also leave { bnode, raw: true } placeholders.
		  if (!restriction || restriction.raw === true) continue;
          if (restriction.inverseExpression) {
            if (graphicalInverse.has(restriction)) restrictions.push({...restriction,subject:iri,
              onClass:restriction.onClass || restriction.someValuesFrom || restriction.allValuesFrom});
            else if (importSettings?.showSubclasses!==false) {
              await cl.addCompartmentSubCompartments2('SuperClasses', [
                {name:'SuperClass',value:restriction.inverseExpression}
              ]);
              hasTextualRestrictions = true;
            }
            continue;
          }

		  const propertyIri = restriction.onProperty;
		  const objectProperty = ontology.objectProperties?.[propertyIri];
		  const dataProperty = ontology.dataProperties?.[propertyIri];
		  const propertyText =
			objectProperty?.prefixed || dataProperty?.prefixed ||
			(propertyIri ? iriToPrefixed(propertyIri, ontologyPrefixes) : null);

		  // 1. someValuesFrom / allValuesFrom
		  // Data-property restrictions and datatype fillers must be text;
		  // object-property restrictions can be graphical if enabled.
		  const fillerIri = restriction.allValuesFrom ?? restriction.someValuesFrom;
		  if (fillerIri != null) {
			const fillerIsDatatype =
			  termLooksLikeDatatypeIri(fillerIri) || !!ontology.dataTypes?.[fillerIri];

			const useGraph =
			  (importSettings?.showPropertyRestrictionsGraphically ?? true) === true &&
			  !!objectProperty && !dataProperty && !fillerIsDatatype &&
			  !!ontology.classes?.[fillerIri];

			if (useGraph) {
			  // Respect the "no line to self" setting.
			  if (!(iri === fillerIri &&
				importSettings?.showPropertyRestrictionsGraphicallyNoLineToSelf === true)) {
				restrictions.push({ ...restriction, subject: iri, onClass: fillerIri });
			  }
			} else {
			  const quantifier = restriction.allValuesFrom != null ? 'only' : 'some';
			  const fillerText = ontology.classes?.[fillerIri]?.prefixed ||
				formatDatatypeForUI(fillerIri, ontology);
			  const roleText = restriction.inverse === true
				? `inverse (${propertyText})` : propertyText;

			  if (roleText && fillerText) {
				await cl.addCompartmentSubCompartments2('SuperClasses', [
				  { name: 'SuperClass', value: `${roleText} ${quantifier} ${fillerText}` }
				]);
				hasTextualRestrictions = true;
			  }
			}
			continue;
		  }

		  // 2. Data-property hasValue -> Manchester text (pr value "...").
		  if (restriction.hasValue != null && dataProperty) {
			let valueText = null;
			const hasValue = restriction.hasValue;

			if (typeof hasValue === 'string') {
			  valueText = iriToPrefixed(hasValue, ontologyPrefixes);
			} else if (typeof hasValue === 'object' && hasValue.literal !== undefined) {
			  const escaped = String(hasValue.literal)
				.replace(/\\/g, '\\\\').replace(/"/g, '\\"');

			  if (hasValue.lang) {
				valueText = `"${escaped}"@${hasValue.lang}`;
			  } else if (hasValue.dt && hasValue.dt !== XSD + 'string') {
				valueText = `"${escaped}"^^${iriToPrefixed(hasValue.dt, ontologyPrefixes)}`;
			  } else {
				valueText = `"${escaped}"`;
			  }
			}

			if (propertyText && valueText != null) {
			  await cl.addCompartmentSubCompartments2('SuperClasses', [
				{ name: 'SuperClass', value: `${propertyText} value ${valueText}` }
			  ]);
			  hasTextualRestrictions = true;
			}
			continue;
		  }

		  // 3. Qualified/unqualified cardinalities for ordinary associations.
		  // Check against their declared domain/range, matching createOntologyStructure().
		  const targetClass = restriction.onClass;
		  const hasNamedClass = targetClass != null && !!classes[targetClass];
		  const domain = objectProperty?.domain?.[0];
		  const range = objectProperty?.range?.[0];

		  if ((importSettings?.showObjectCardinalityRestrictionsAsMultiplicity ?? true) === true &&
			hasNamedClass && objectProperty && iri === domain && targetClass === range) {
			const multiplicity = formatCardinalityRange(restriction);
			if (multiplicity != null) objectProperty.multiplicity = multiplicity;
			continue;
		  }

          if (dataProperty && restriction.redundantDataRangeText) continue;

		  // 4. Cardinality to another class -> graphical Restriction line.
		  if (hasNamedClass && objectProperty && iri === domain && targetClass !== range) {
			if ((importSettings?.showPropertyRestrictionsGraphically ?? true) === true) {
			  restrictions.push({ ...restriction, subject: iri });
			}
			// Same as createOntologyStructure(): text fallback is still TODO.
			continue;
		  }

		  // 5. Inverse cardinality (range -> domain) -> graphical line.
		  if (restriction.inverse === true && hasNamedClass && objectProperty &&
			iri === range && targetClass === domain) {
			if ((importSettings?.showPropertyRestrictionsGraphically ?? true) === true) {
			  restrictions.push({ ...restriction, subject: iri });
			}
		  }
		}

		// Text restrictions are in the SuperClasses compartment; reveal separator.
		if (hasTextualRestrictions) {
		  await cl.setHorizontalLine('HorizontalLine3');
		}
	  }


	 for(let r = 0; r < cls.complementOf.length; r++){
		  let complement = {
			  subject:iri,
			  object:cls.complementOf[r]
		  }
		 complementOf.push(complement);

	  }
	 let ontologyPrefixes = ontology.prefixes;
	  
	 if((importSettings?.showDataProperties ?? true) === true){
	  for(let dp = 0; dp < cls.dataProperties.length; dp++){
		  let equivelentResult = [];
		  let superResult = [];
		  let disjointResult = [];
		  let dataProperty = ontology.dataProperties[cls.dataProperties[dp]];
		  if((importSettings?.showDataPropertiesSubDataProperties ?? true) === true){
			  for(let sc = 0; sc < dataProperty.superProperties.length; sc++){
				let superProperty = dataProperty.superProperties[sc];
				const propertyValue = ontology.dataProperties[superProperty]?.prefixed || iriToPrefixed(superProperty, ontologyPrefixes);

				if (propertyValue) {
					superResult.push({
					  name: "super",
					  value: propertyValue,
					  input: "\u2286"+propertyValue,

					});
				}

			  }
		  }
		  if((importSettings?.showDataPropertiesDisjointDataProperties ?? true) === true){
			  for(let dc = 0; dc < dataProperty.disjointProperties.length; dc++){
				let disjointProperty = dataProperty.disjointProperties[dc];
				const propertyValue = ontology.dataProperties[disjointProperty]?.prefixed || iriToPrefixed(disjointProperty, ontologyPrefixes);

				if (propertyValue) {
					disjointResult.push({
					  name: "disjoint",
					  value: propertyValue,
					  input: "\u27C2"+propertyValue,

					});
				}
			  }
		  }
		  if((importSettings?.showDataPropertiesEquivalentDataProperties ?? true) === true){
			  for(let ec = 0; ec < dataProperty.equivalentProperties.length; ec++){
				let equivalentProperty = dataProperty.equivalentProperties[ec];
				const propertyValue = ontology.dataProperties[equivalentProperty]?.prefixed || iriToPrefixed(equivalentProperty, ontologyPrefixes);
				if (propertyValue) {
					equivelentResult.push({
					  name: "equivalent",
					  value: propertyValue,
					  input: "\u2261"+propertyValue,

					});
				}
			  }
		  }

		let equivalentProperties = `${equivelentResult.map(item => item.input).join(', ')}`;
		let superProperties = `${superResult.map(item => item.input).join(', ')}`;
		let disjointProperties = `${disjointResult.map(item => item.input).join(', ')}`;
		let ch = dataProperty.characteristics;
		let multiplicity = dataProperty.multiplicity || "";
		let functionalProperty = "false";
		if((importSettings?.showDataPropertiesIsFunctional ?? true) === true && ch.FunctionalProperty) functionalProperty = "true";

		let annotationsResult = [];
		if((importSettings?.showDataPropertyAnnotations ?? true) === true){
			if(dataProperty.label){
				let annotationType = "label";
				let value = dataProperty.label;
				let language = "";
			  annotationsResult.push({
				  name: "Annotation",
				  annotationType,
				  value,
				  language,
				  input: value
				});
		   }

			for(let an = 0; an < dataProperty.annotations.length; an++){
			  let annotation = dataProperty.annotations[an];
			  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
			  let value = annotation.v;
			  let language = annotation.lang || "";

			  if (value !== null && annotationType !== null) {
				annotationsResult.push({
				  name: "Annotation",
				  annotationType,
				  value,
				  language,
				  input: value
				});
			  }
			}
	    }
		let annotationsInput = annotationsResult.map(item => {
		  const lang = item.language ? `@${item.language}` : '';
		  return `${item.annotationType} : ${item.value}${lang}`;
		}).join(', ');


		  let attrName = dataProperty.prefixed || " ";
		  await cl.addCompartmentSubCompartments2("Attributes",[
				  {name:"Name",value:attrName},
				  {name:"Type",value:dataProperty.rangeExpressionIssue ? "" :
                    (dataProperty.rangeExpression || formatDatatypeForUI(dataProperty.range[0], ontology) || "").trim()},
				  {name:"Multiplicity",value:multiplicity},
				  {name:"Annotation",input:annotationsInput, value:JSON.stringify(annotationsResult)},
				  {name:"IsFunctional",value:functionalProperty},
				  {name:"EquivalentProperties",input:equivalentProperties, value:JSON.stringify(equivelentResult)},
				  {name:"SuperProperties",input:superProperties, value:JSON.stringify(superResult)},
				  {name:"DisjointProperties",input:disjointProperties, value:JSON.stringify(disjointResult)}
				])

		  // await cl.addCompartmentSubCompartments2("Attributes",[
				  // {name:"Name",value:attrName},
				  // {name:"Type",value:((dataProperty.rangeExpressionIssue ? null : dataProperty.rangeExpression || formatDatatypeForUI(dataProperty.range[0], ontology))) || " "},
				  // {name:"Multiplicity",value:multiplicity},
				  // {name:"Annotation",input:"", value:"[]"},
				  // {name:"IsFunctional",value:functionalProperty},
				  // {name:"EquivalentProperties",input:"", value:"[]"},
				  // {name:"SuperProperties",input:superProperties, value:superProperties},
				  // {name:"DisjointProperties",input:"", value:"[]"}
				// ])
	    }
      }
	  if(cls.dataProperties.length>0){
		 await cl.setHorizontalLine("HorizontalLine6")
	  }
	  if((importSettings?.showSubclasses ?? true) === true){
	    for(let sc = 0; sc < cls.superClasses.length; sc++){
		  let superClass = cls.superClasses[sc];
		  if((importSettings?.showSubclassesType_graph ?? true) === true){
		    if(classes[superClass]){
			  if(!superClasses[superClass])  superClasses[superClass] = [];
			  superClasses[superClass].push(iri)
		    }
		  }
		  if((importSettings?.showSubclassesType_text ?? true) === true && classes[superClass]){
			await cl.addCompartmentSubCompartments2("SuperClasses",[
			{name:"SuperClass",value:classes[superClass].prefixed}])
		  }
	    }
	  }
	  if((importSettings?.showSubclassesType_text === true) && cls.superClasses.length>0){
		 await cl.setHorizontalLine("HorizontalLine3")
	  }
	  
	  if((importSettings?.showDisjointClasses ?? true) === true){
	    for(let dc = 0; dc < cls.disjointWith.length; dc++){
		  let disjointClass = cls.disjointWith[dc];
		  if((importSettings?.showDisjointClassesType_graph ?? true) === true){  
			  disjointClasses.push([iri, disjointClass]);
		  }
		  if((importSettings?.showDisjointClassesType_text ?? true) === true) {
			await cl.addCompartmentSubCompartments2("DisjointClasses",[
				  {name:"DisjointClass",value:classes[disjointClass].prefixed}])
		  }
		}
	  }  
	  if(importSettings?.showDisjointClassesType_text === true && cls.disjointWith.length>0){
		 await cl.setHorizontalLine("HorizontalLine4")
	  }
	  
	  if((importSettings?.showEquivalentClasses ?? true) === true){
	    for(let ec = 0; ec < cls.equivalentClasses.length; ec++){
		  let equivalentClass = cls.equivalentClasses[ec];
		  if((importSettings?.showEquivalentClassesType_graph ?? true) === true){
			equivalentClasses.push([iri, equivalentClass]);
		  }
		  if((importSettings?.showEquivalentClassesType_text ?? true) === true){
			  await cl.addCompartmentSubCompartments2("EquivalentClasses",[
				  {name:"EquivalentClass",value:classes[equivalentClass].prefixed}])
		  }
	    }
	  }
	  
	  if(importSettings?.showEquivalentClassesType_text === true && cls.equivalentClasses.length>0){
		 await cl.setHorizontalLine("HorizontalLine2")
	  }
	  
	  
	  // Also include imported Manchester expressions for text-mode compartments (no graph links for these)
	  if(Array.isArray(cls.superClassExpressions) && cls.superClassExpressions.length){
		for(let i = 0; i < cls.superClassExpressions.length; i++){
			const expression = cls.superClassExpressions[i];
			if (!representedAttributeText.has(JSON.stringify([iri,expression])) &&
                showImportedSuperExpression(expression, importSettings, cls)) {
			  await cl.addCompartmentSubCompartments2("SuperClasses",[{name:"SuperClass",value:expression}]);
			  await cl.setHorizontalLine("HorizontalLine3");
			}
		}
	  }
	  if((importSettings?.showDisjointClasses ?? true) === true){
		for (const expression of importedDisjointExpressions(cls,ontology,importSettings)) {
			await cl.addCompartmentSubCompartments2("DisjointClasses",[
				  {name:"DisjointClass",value:expression}])
			await cl.setHorizontalLine("HorizontalLine4");
		}
	  }
	  if((importSettings?.showEquivalentClasses ?? true) === true && Array.isArray(cls.equivalentClassExpressions) && cls.equivalentClassExpressions.length){
		for(let i = 0; i < cls.equivalentClassExpressions.length; i++){
            const expression = cls.equivalentClassExpressions[i];
            if (!showImportedClassExpressionRestriction(expression,importSettings,cls)) continue;
			await cl.addCompartmentSubCompartments2("EquivalentClasses",[
				  {name:"EquivalentClass",value:expression}])
			await cl.setHorizontalLine("HorizontalLine2");
		}
	  }
	  
	  if((importSettings?.showKeys ?? true) === true){
	    for(let k = 0; k < cls.keys.length; k++){
		  let key = cls.keys[k];
		  let result = [];
		  for(let p = 0; p < key.length; p++){
			  let chain = key[p];
			  let chainValue;
			  if(chain.kind === "data") chainValue = ontology.dataProperties[chain.iri]?.prefixed || null;
			  else chainValue = ontology.objectProperties[chain.iri]?.prefixed || null;
			  if(chainValue !== null){
				  let chainInput = chainValue;
				  if(chain.inverse === true) chainInput = "inv("+ chainInput+")";
				  result.push(
					{
						name: "Key",
						value: chainValue,
						input: chainInput,
						delimiter: " + ",
						subCompartments: [
							{ name: "Property", value: chainValue, input: chainInput },
							{ name: "Inverse", value: chain.inverse, input: "" }
						]
					})
			  }

		  }

		  let chainProperties = `${result.map(item => item.input).join(' + ')}`;
			await cl.addCompartmentSubCompartments2("Keys",[
				 {name:"Key",input:chainProperties, value:JSON.stringify(result)}
		 ])
	    }
	     if(cls.keys.length>0){
		   await cl.setHorizontalLine("HorizontalLine5")
	    }
	  }

	}
  }
  
	const createdLinks = {};
	if((importSettings?.showSubclasses ?? true) === true && (importSettings?.showSubclasses ?? true) === true){
	  for (const iri in superClasses) {
		let subClasses = superClasses[iri];
		if((importSettings?.showSubclassesGraphicsType_forks ?? true) === true && subClasses.length > 1){
		  newPosition = { height: 150, width: 150, x: x, y: y};
		  y = y + 20;
		  let horizontalFork = await Create_New_OWLGrEd_Element(newPosition, "HorizontalFork", false)
		  createdClasses[horizontalFork.obj._id] = horizontalFork;
		  const locLink2 = [x+50, y+150, x+50, y+350];
		  let genF = await Create_New_OWLGrEd_Element(locLink2, "GeneralizationToFork", true, horizontalFork, createdClasses[iri])
		  createdLinks[genF.obj._id] = genF;
		  for(let sc = 0; sc < subClasses.length; sc++){
			  const locLink = [x+50, y+150, x+50, y+350];
			  let cl = await Create_New_OWLGrEd_Element(locLink, "AssocToFork", true, createdClasses[subClasses[sc]], horizontalFork)
			  createdLinks[cl.obj._id] = cl;
		  }
		} else {
			 const locLink = [x+50, y+150, x+50, y+350];
			  let cl = await Create_New_OWLGrEd_Element(locLink, "Generalization", true, createdClasses[subClasses[0]], createdClasses[iri])
			  createdLinks[cl.obj._id] = cl;
		}
	  }
	}

	let di = groupDisjointClasses(differentIndivids)
	// ontology.allDifferent = ontology.allDifferent.concat(di)
	sameAsIndivids = groupDisjointClasses(sameAsIndivids)
	equivalentClasses = groupDisjointClasses(equivalentClasses)
	let dc = groupDisjointClasses(disjointClasses)
	ontology.allDisjointClasses = ontology.allDisjointClasses.concat(dc)

	// before the loop
	const objectProperties = ontology.objectProperties;




	const handled = new Set(); // to skip creating a second link for the inverse partner

	// small helper to stamp characteristics with optional suffix ("", "Inv")
	
	function setCharacteristicsCompartments(cl, ch, suffix = "") {
	  if (!ch) return;

	  if (ch.FunctionalProperty && (importSettings?.showObjectPropertiesIsFunctional ?? true) === true)
		cl.setCompartmentValueAuto("Functional" + suffix, "true");

	  if (ch.InverseFunctionalProperty && (importSettings?.showObjectPropertiesIsInverSefunctional ?? true) === true)
		cl.setCompartmentValueAuto("InverseFunctional" + suffix, "true");

	  if (ch.TransitiveProperty && (importSettings?.showObjectPropertiesIsTransitive ?? true) === true)
		cl.setCompartmentValueAuto("Transitive" + suffix, "true");

	  if (ch.SymmetricProperty && (importSettings?.showObjectPropertiesIsSymmetric ?? true) === true)
		cl.setCompartmentValueAuto("Symmetric" + suffix, "true");

	  if (ch.AsymmetricProperty && (importSettings?.showObjectPropertiesIsAsymmetric ?? true) === true)
		cl.setCompartmentValueAuto("Asymmetric" + suffix, "true");

	  if (ch.ReflexiveProperty && (importSettings?.showObjectPropertiesIsReflexive ?? true) === true)
		cl.setCompartmentValueAuto("Reflexive" + suffix, "true");

	  if (ch.IrreflexiveProperty && (importSettings?.showObjectPropertiesIsIrreflexive ?? true) === true)
		cl.setCompartmentValueAuto("Irreflexive" + suffix, "true");
	}


  // main loop
  if((importSettings?.showObjectProperties ?? true) === true && importSettings?.showObjectPropertiesType_graph === true){
	 for (const iri in objectProperties) {
	  if (handled.has(iri)) continue;

	  const ob = objectProperties[iri];
	  if (!(ob.domain?.length === 1 && ob.range?.length === 1)) continue;

	  // Detect an inverse partner with swapped domain/range
	  const invIri = Array.isArray(ob.inverseOf) && ob.inverseOf.length ? ob.inverseOf[0] : null;
	  let inv = null, collapseWithInverse = false;

	  if (invIri && objectProperties[invIri]) {
		inv = objectProperties[invIri];

		const obD = ob.domain[0], obR = ob.range[0];
		const invHasSingleDR = inv.domain?.length === 1 && inv.range?.length === 1;
		if (invHasSingleDR) {
		  const invD = inv.domain[0], invR = inv.range[0];
		  // same types, swapped positions
		  collapseWithInverse = (obD === invR) && (obR === invD);
		}
	  }

	  // Choose a primary to avoid creating two links (use lexicographic IRI order)
	  if (collapseWithInverse) {
		const primary = iri < invIri ? iri : invIri;
		const secondary = iri < invIri ? invIri : iri;

		if (iri !== primary) {
		  // The secondary one is skipped; the primary will create the link
		  handled.add(iri);
		  continue;
		}
		// Ensure we don't process secondary later
		handled.add(secondary);
	  }

	  // Create the link for 'ob' (or for the primary in the pair)
	  const d = ob.domain[0], r = ob.range[0];
	  const locLink = [x + 50, y + 150, x + 50, y + 350];
	  const cl = await Create_New_OWLGrEd_Element(locLink, "Association", true, createdClasses[d], createdClasses[r]);

	  // Forward (normal) compartments
	  cl.setCompartmentValue("Name", ob.prefixed, ob.prefixed);
	  createdLinks[iri] = cl;

	  setCharacteristicsCompartments(cl, ob.characteristics, "");

	  if (ob.multiplicity) {
		cl.setCompartmentValueAuto("Multiplicity", ob.multiplicity);
	  }
	  let ontologyPrefixes = ontology.prefixes;
	  // Super / Disjoint / Equivalent (forward)
	  if((importSettings?.showObjectPropertiesSubObjectProperties ?? true) === true){
		  for (const sp of ob.superProperties || []) {
			await cl.addCompartmentSubCompartments2("SuperProperties", [
			  { name: "SuperProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes)}
			]);
		  }
	  }
	  if((importSettings?.showObjectPropertiesDisjointObjectProperties ?? true) === true){
		  for (const dp of ob.disjointProperties || []) {
			await cl.addCompartmentSubCompartments2("DisjointProperties", [
			  { name: "DisjointProperty", value: objectProperties[dp]?.prefixed || iriToPrefixed(dp, ontologyPrefixes)}
			]);
		  }
	  }
	  if((importSettings?.showObjectPropertiesEquivalentObjectProperties ?? true) === true){
		  for (const ep of ob.equivalentProperties || []) {
			await cl.addCompartmentSubCompartments2("EquivalentProperties", [
			  { name: "EquivalentProperty", value: objectProperties[ep]?.prefixed || iriToPrefixed(ep, ontologyPrefixes) }
			]);
		  }
	  }
	  
	  if (importSettings?.showObjectPropertyAnnotations !== false) {
        for (const row of objectPropertyAnnotationRows(ob, ontology.annotationProperties)) {
          await cl.addCompartmentSubCompartments2('Annotation', row);
        }
      }

	  if((importSettings?.showObjectPropertiesPropertyChains ?? true) === true){
	    for(let pc = 0; pc < ob.propertyChains.length; pc++){
		  let propertyChain = ob.propertyChains[pc];
		  let result = [];
		  for(let p = 0; p < propertyChain.length; p++){
			  let chain = propertyChain[p];
			  let chainValue = objectProperties[chain.iri]?.prefixed || null;
			  if(chainValue !== null){
				  let chainInput = chainValue;
				  if(chain.inverse === true) chainInput = "inv("+ chainInput+")";
				  result.push(
					{
						name: "PropertyChain",
						value: chainValue,
						input: chainInput,
						delimiter: " o ",
						subCompartments: [
							{ name: "Property", value: chainValue, input: chainInput },
							{ name: "Inverse", value: chain.inverse, input: "" }
						]
					})
			  }

		  }

		  let chainProperties = `${result.map(item => item.input).join(' o ')}`;
			await cl.addCompartmentSubCompartments2("PropertyChains",[
				 {name:"PropertyChain",input:chainProperties, value:JSON.stringify(result)}
		 ])
	    }
	  }
	  // If collapsing with inverse, record its info into *Inv compartments
	  if (collapseWithInverse && inv) {
		// NameInv (the inverse property name)
		cl.setCompartmentValue("NameInv", inv.prefixed, inv.prefixed);

		// CharacteristicsInv
		setCharacteristicsCompartments(cl, inv.characteristics, "Inv");

		// MultiplicityInv (if you compute/display inverse multiplicity)
		if (inv.multiplicity) {
		  cl.setCompartmentValueAuto("MultiplicityInv", inv.multiplicity);
		}
		
		if((importSettings?.showObjectPropertiesSubObjectProperties ?? true) === true){
		  for (const sp of ob.superProperties || []) {
			await cl.addCompartmentSubCompartments2("SuperProperties", [
			  { name: "SuperProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes)}
			]);
		  }
	  }
	  
	  if((importSettings?.showObjectPropertiesDisjointObjectProperties ?? true) === true){
		for (const sp of inv.disjointProperties || []) {
		  await cl.addCompartmentSubCompartments2("DisjointPropertiesInv", [
		    { name: "DisjointProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes)}
		  ]);
		}
	  }
	  if((importSettings?.showObjectPropertiesEquivalentObjectProperties ?? true) === true){
		for (const sp of inv.equivalentProperties || []) {
		  await cl.addCompartmentSubCompartments2("EquivalentPropertiesInv", [
		    { name: "EquivalentProperty", value: objectProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes) }
		  ]);
		}
	  }
	  if (importSettings?.showObjectPropertyAnnotations !== false) {
        for (const row of objectPropertyAnnotationRows(inv, ontology.annotationProperties)) {
          await cl.addCompartmentSubCompartments2('AnnotationInv', row);
        }
      }
	 if((importSettings?.showObjectPropertiesPropertyChains ?? true) === true){
		for(let pc = 0; pc < inv.propertyChains.length; pc++){
		  let propertyChain = inv.propertyChains[pc];
		  let result = [];
		  for(let p = 0; p < propertyChain.length; p++){
			  let chain = propertyChain[p];
			  let chainValue = objectProperties[chain.iri]?.prefixed || null;
			  if(chainValue !== null){
				  let chainInput = chainValue;
				  if(chain.inverse === true) chainInput = "inv("+ chainInput+")";
				  result.push(
					{
						name: "PropertyChainInv",
						value: chainValue,
						input: chainInput,
						delimiter: " o ",
						subCompartments: [
							{ name: "Property", value: chainValue, input: chainInput },
							{ name: "Inverse", value: chain.inverse, input: "" }
						]
					})
			  }

		  }

		  let chainProperties = `${result.map(item => item.input).join(' o ')}`;
			await cl.addCompartmentSubCompartments2("PropertyChainsInv",[
				 {name:"PropertyChain",input:chainProperties, value:JSON.stringify(result)}
		 ])
	  }
	 }
	}

	    const elem = Elements.findOne({_id: Session.get("activeElement")});
		const elemType = ElementTypes.findOne({name: "Association"});
		let assocStyles = elemType.styles;
		let style;

		if(collapseWithInverse){
			style = assocStyles.find(s => s.name === 'Association_both_end');
		} else {
			style = assocStyles.find(s => s.name === 'Association_direct');
		}
		// Example usage:
		style = flattenObjectToArray(style);
		cl.setCustomStyle(style);
	  }
	}

	restrictions = combineRestrictions(restrictions)

	let ontologyPrefixes = ontology.prefixes;
	for (const iri in restrictions) {
		if(typeof restrictions[iri] !== "function"){
		  const ob = restrictions[iri];

		  const locLink = [x+50, y+150, x+50, y+350];
		  let object;
		  let isAllValuesFrom = false;
		  if(ob.allValuesFrom !== null) {
			object = ob.allValuesFrom;
			isAllValuesFrom = true;
		  } else if(ob.someValuesFrom !== null) object = ob.someValuesFrom;
		  else object = ob.onClass;
		  if( ob.subject && object && createdClasses[ob.subject] && createdClasses[object]){
			  let cl = await Create_New_OWLGrEd_Element(locLink, "Restriction", true, createdClasses[ob.subject], createdClasses[object]);

			  let roleName = objectProperties[ob.onProperty].prefixed || iriToPrefixed(ob.onProperty, ontologyPrefixes);
			  let roleNameInput = roleName;
			  if(ob.inverse) {
				cl.setCompartmentValueAuto("IsInverse", "true");
				roleNameInput = "inverse("+ roleNameInput + ")";
			  }
			  cl.setCompartmentValue("Role", roleName, roleNameInput);
			  createdLinks[iri] = cl;

			  if(ob.allValuesFrom) cl.setCompartmentValueAuto("Only", "true");
			  if(ob.someValuesFrom) cl.setCompartmentValueAuto("Some", "true")



			  let multiplicity = formatCardinalityRange(ob);
			  if(multiplicity !== null && multiplicity !== "0..*"){
				cl.setCompartmentValueAuto("Multiplicity", multiplicity);
			  }
		  }
		}
	}

	// complementOf
	for (const iri in complementOf) {
		if(typeof complementOf[iri] !== "function"){
		  const ob = complementOf[iri];

		  const locLink = [x+50, y+150, x+50, y+350];
		  let object;
		  let cl = await Create_New_OWLGrEd_Element(locLink, "ComplementOf", true, createdClasses[ob.subject], createdClasses[ob.object])
		  await cl.setCompartmentValue("Label", "<<complementOf>>", "<<complementOf>>");
		  createdLinks[iri] = cl;
		}
	}
	
	

  let individuals = ontology.individuals;
  let objectPropertyAssertions = [];
  if((importSettings?.showIndividuals ?? true) === true){
	for (const iri in individuals) {
	  const individ = individuals[iri];
	  if(iri.startsWith('_:') || (importSettings?.showIndividualsType_object ?? true) === true){
		  newPosition = { height: 150, width: 150, x: x, y: y};
		  y = y + 20;
		  let indiv = await Create_New_OWLGrEd_Element(newPosition, "Object", false)
		  indiv.setCompartmentValue("Name", individ.prefixed, individ.prefixed)
		  createdClasses[iri] = indiv;
          if (importedClassAssertionTextVisible(importSettings)) {
            const types = visibleImportedIndividualTypes(individ.types, ontology.classes, importSettings);
            const className = importedIndividualClassName(types, ontology.classes, ontology.prefixes);
            if (className) await indiv.setCompartmentValue("ClassName", className, ": " + className);
          }
		  if((importSettings?.showIndividualAnnotations ?? true) === true){
			  if(individ.label){
				  await indiv.addCompartmentSubCompartments2("Annotation",[
					  {name:"AnnotationType",value:"label"},
					  {name:"Value",value:individ.label},
					  {name:"Language",value:""},
					])
			  }
			  for(let an = 0; an < individ.annotations.length; an++){
				  let annotation = individ.annotations[an];
				  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
				  let value = annotation.v;
				  let language = annotation.lang || "";
				  if(value !== null && annotationType !== null){
					await indiv.addCompartmentSubCompartments2("Annotation",[
						  {name:"AnnotationType",value:annotationType},
						  {name:"Value",value:value},
						  {name:"Language",value:language},
						])
				  }
			  }
		  }
		 let dataFacts = individ.dataFacts;
		 for(let df = 0; df < dataFacts.length; df++){
			let dataFact = dataFacts[df];
			let dp = ontology.dataProperties[dataFact.p]?.prefixed || iriToPrefixed(dataFact.p, ontologyPrefixes);
			let t = dataFact.lang ? `@${dataFact.lang}` : getDatatypeLocalName(dataFact.dt);
			let value = dataFact.value;
			let lang = dataFact.lang;
			let negative = dataFact.negative
			if(dp || value){
				if((importSettings?.showIndividualsDataPropertyAssertions ?? true) === true && !negative){
					await indiv.addCompartmentSubCompartments2("DataPropertyAssertion",[
				   {name:"Property",value:dp},
				   {name:"Value",value:value},
					{name:"Type",value:t}])
					indiv.setHorizontalLine("HorizontalLine10");
				} else if((importSettings?.showIndividualsNegativeDataPropertyAssertions ?? true) === true) {
					await indiv.addCompartmentSubCompartments2("NegativeDataPropertyAssertion",[
				   {name:"Property",value:dp},
				   {name:"Value",value:value},
					{name:"Type",value:t}])
					indiv.setHorizontalLine("HorizontalLine9");
				}
			}
		 }
		 let objFacts = individ.objFacts;
		 for(let df = 0; df < objFacts.length; df++){
			let objFact = objFacts[df];
			// let op = ontology.objectProperties[objFact.p].prefixed;
			let op = objFact.p;
			let ontologyPrefixes = ontology.prefixes;
			let ob = individuals[objFact.object]?.prefixed || iriToPrefixed(objFact.object, ontologyPrefixes);
			if(op || ob){

				if(op === "http://www.w3.org/2002/07/owl#differentFrom" && (importSettings?.showDifferentIndividuals ?? true) === true){
					if((importSettings?.showDifferentIndividualsType_graph ?? true) === true){
						differentIndivids.push([ob, iri]);
					}
					if((importSettings?.showDifferentIndividualsType_text ?? true) === true){
						await indiv.addCompartmentSubCompartments2("DifferentIndividuals",[
							{name:"Individual",value:ob}])
						indiv.setHorizontalLine("HorizontalLine11");
					}
				} else if(op === "http://www.w3.org/2002/07/owl#sameAs" && (importSettings?.showSameIndividuals ?? true) === true){
					if((importSettings?.showSameIndividualsType_graph ?? true) === true){
						sameAsIndivids.push([ob, iri]);
					}
					if((importSettings?.showSameIndividualsType_text ?? true) === true){
						await indiv.addCompartmentSubCompartments2("SameIndividuals",[
						{name:"Individual",value:ob}])
						indiv.setHorizontalLine("HorizontalLine11");
					}
				// } else if(typeof ontology.objectProperties[op] !== "undefined"){
					// objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:ontology.objectProperties[op].prefixed, negative:objFact.negative})
				} else {
					let prefixedOP = ontology.objectProperties[op]?.prefixed || iriToPrefixed(op, ontologyPrefixes);
					if((importSettings?.showIndividualsObjectPropertyAssertions ?? true) === true && objFact.negative !== true){
						objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative})
					}
					if((importSettings?.showIndividualsNegativeObjectPropertyAssertions ?? true) === true && objFact.negative === true){
						objectPropertyAssertions.push({iri: op, source:iri, target:objFact.object, prefixed:prefixedOP, negative:objFact.negative})
					}
				}
			}
		 }
	 }
	}
	
	}


	for (const iri in objectPropertyAssertions) {
		if(typeof objectPropertyAssertions[iri] !== "function"){
		  const ob = objectPropertyAssertions[iri];

		  const locLink = [x+50, y+150, x+50, y+350];
		  let cl = await Create_New_OWLGrEd_Element(locLink, "LinkObject", true, createdClasses[ob.source], createdClasses[ob.target])
		  let propertyInput = ob.prefixed;
		  if(ob.negative === true){
			cl.setCompartmentValueAuto("IsNegativeAssertion", "true");
			propertyInput = "\u27C2"+propertyInput;
		  }

		  cl.setCompartmentValue("Property", ob.prefixed, propertyInput)
		  createdLinks[iri] = cl;

		 const elemType = ElementTypes.findOne({name: "LinkObject"});
		 let assocStyles = elemType.styles;
		 let style = assocStyles.find(s => s.name === 'Link_direct');

		 // Example usage:
		 style = flattenObjectToArray(style);
		 cl.setCustomStyle(style);
	  }
	}

	if((importSettings?.showAnnotationPropertyDefs ?? true) === true){
		let annotationProperties = ontology.annotationProperties;

		for (const iri in annotationProperties) {
		  const annotationProperty = annotationProperties[iri];

		  newPosition = { height: 150, width: 150, x: x, y: y};
		  y = y + 20;
		  let annotProp = await Create_New_OWLGrEd_Element(newPosition, "AnnotationProperty", false)
		  annotProp.setCompartmentValue("Name", annotationProperty.prefixed, annotationProperty.prefixed)
		  createdClasses[iri] = annotProp;
		  let ontologyPrefixes = ontology.prefixes;
          for (const [field, values] of [['Domain', annotationProperty.domain], ['Range', annotationProperty.range]]) {
            const type = await CompartmentTypes.findOneAsync({name: field, elementTypeId: annotProp.obj.elementTypeId});
            if (!type) continue;
            const names = [...new Set(values ?? [])]
              .map(endpoint => annotationPropertyEndpointName(endpoint, field, ontologyPrefixes)).filter(Boolean);
            if (type.inputType?.templateName === 'multiField') {
              for (const name of names) {
                await annotProp.addCompartmentSubCompartments2(field, [{name: field, value: name}]);
              }
            } else if (names.length === 1) {
              await annotProp.setCompartmentValue(field, names[0], field + ': ' + names[0]);
            }
          }

		  for (const sp of annotationProperty.superProperties || []) {
			  await annotProp.addCompartmentSubCompartments2("SuperProperties", [
				{ name: "SuperProperty", value: annotationProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes) }
			  ]);
			}

		 if(annotationProperty.superProperties.length>0){
			 await annotProp.setHorizontalLine("HorizontalLine7")
			 await annotProp.setHorizontalLine("HorizontalLine8")
		  }

		   if(annotationProperty.label){
			  await annotProp.addCompartmentSubCompartments2("Annotation",[
					  {name:"AnnotationType",value:"label"},
					  {name:"Value",value:annotationProperty.label},
					  {name:"Language",value:""},
					])
		  }

		  for(let an = 0; an < annotationProperty.annotations.length; an++){
			  let annotation = annotationProperty.annotations[an];
			  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
			  let value = annotation.v;
			  let language = annotation.lang || "";
			  if (value != null && value !== "" && annotationType != null) {
				await annotProp.addCompartmentSubCompartments2("Annotation",[
					  {name:"AnnotationType",value:annotationType},
					  {name:"Value",value:value},
					  {name:"Language",value:language},
					])
			  }
		  }
		}
	}

	if((importSettings?.showDataTypes ?? true) === true){
		let dataTypes = ontology.dataTypes;

		for (const iri in dataTypes) {
		  if (isBuiltInDatatype(iri)) continue;
		  const dataType = dataTypes[iri];

		  newPosition = { height: 150, width: 150, x: x, y: y};
		  y = y + 20;
		  let dt = await Create_New_OWLGrEd_Element(newPosition, "DataType", false)
		  dt.setCompartmentValue("Name", dataType.prefixed, dataType.prefixed)
		  createdClasses[iri] = dt;
		  const dtDef = buildDatatypeDefinitionForUI(dataType, ontology);
		  if(dtDef) dt.setCompartmentValue("DataTypeDefinition", dtDef, dtDef)

		  for(let an = 0; an < dataType.annotations.length; an++){
			  let annotation = dataType.annotations[an];
			  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
			  let value = annotation.v;
			  let language = annotation.lang || "";
			  if(value !== null && annotationType !== null){
				await dt.addCompartmentSubCompartments2("Annotation",[
					  {name:"AnnotationType",value:annotationType},
					  {name:"Value",value:value},
					  {name:"Language",value:language},
					])
			  }
		  }
		}
	}


	if((importSettings?.showClasses ?? true) === true && 
	(importSettings?.showDisjointClasses ?? true) === true && 
	(importSettings?.showDisjointClassesType_graph ?? true) === true){
		let allDisjointClasses = ontology.allDisjointClasses;

		for (let dc = 0; dc < allDisjointClasses.length; dc++) {
		  const disjointClasses = allDisjointClasses[dc];
		  if((importSettings?.showDisjointClassesGraphicsGroupAsBoxes ?? true) === true && disjointClasses.length > 2){
			  newPosition = { height: 150, width: 150, x: x, y: y};
			  y = y + 20;
			  let dt = await Create_New_OWLGrEd_Element(newPosition, "DisjointClasses", false)
			  createdClasses[dt.obj._id] = dt;
			  for (let c = 0; c < disjointClasses.length; c++) {
				  if(createdClasses[disjointClasses[c]]){
					  const locLink = [x+50, y+150, x+50, y+350];
					  let cl = await Create_New_OWLGrEd_Element(locLink, "Line", true, dt, createdClasses[disjointClasses[c]])
					  createdLinks[cl.obj._id] = cl;
				  }
			  }
		  } else if(disjointClasses.length === 2 && createdClasses[disjointClasses[0]] && createdClasses[disjointClasses[1]]){
			  if(createdClasses[disjointClasses[0]] && createdClasses[disjointClasses[1]]){
				const locLink = [x+50, y+150, x+50, y+350];
				let cl = await Create_New_OWLGrEd_Element(locLink, "Disjoint", true, createdClasses[disjointClasses[0]], createdClasses[disjointClasses[1]])
				createdLinks[cl.obj._id] = cl;
			  }
		  }
		}
	}

	if((importSettings?.showClasses ?? true) === true && 
	(importSettings?.showEquivalentClasses ?? true) === true && 
	(importSettings?.showEquivalentClassesType_graph ?? true) === true){
		for (let dc = 0; dc < equivalentClasses.length; dc++) {
		  const eqClasses = equivalentClasses[dc];
		  if((importSettings?.showEquivalentClassesGraphicsGroupAsBoxes ?? true) === true && eqClasses.length > 2){
			  newPosition = { height: 150, width: 150, x: x, y: y};
			  y = y + 20;
			  let dt = await Create_New_OWLGrEd_Element(newPosition, "EquivalentClasses", false)
			  createdClasses[dt.obj._id] = dt;
			  for (let c = 0; c < eqClasses.length; c++) {
				  if(createdClasses[eqClasses[c]]){
					  const locLink = [x+50, y+150, x+50, y+350];
					  let cl = await Create_New_OWLGrEd_Element(locLink, "Line", true, dt, createdClasses[eqClasses[c]])
					  createdLinks[cl.obj._id] = cl;
				  }
			  }
		  } else if(eqClasses.length === 2 && createdClasses[eqClasses[0]] && createdClasses[eqClasses[1]]){
			const locLink = [x+50, y+150, x+50, y+350];
			let cl = await Create_New_OWLGrEd_Element(locLink, "EquivalentClass", true, createdClasses[eqClasses[0]], createdClasses[eqClasses[1]])
			createdLinks[cl.obj._id] = cl;
		  }
		}
	}

	if((importSettings?.showIndividuals ?? true) === true && 
	(importSettings?.showDifferentIndividuals ?? true) === true && 
	(importSettings?.showDifferentIndividualsType_graph ?? true) === true){
	
		let allDifferent = ontology.allDifferent;

		for (let dc = 0; dc < allDifferent.length; dc++) {
		  const differentIndivids = allDifferent[dc];
		  if((importSettings?.showDifferentIndividualsGraphicsGroupAsBoxes ?? true) === true && differentIndivids.length > 2){
			  newPosition = { height: 150, width: 150, x: x, y: y};
			  y = y + 20;
			  let dt = await Create_New_OWLGrEd_Element(newPosition, "DifferentIndivids", false)
			  createdClasses[dt.obj._id] = dt;
			  for (let c = 0; c < differentIndivids.length; c++) {
				  if(createdClasses[differentIndivids[c]]){
					  const locLink = [x+50, y+150, x+50, y+350];
					  let cl = await Create_New_OWLGrEd_Element(locLink, "Line", true, dt, createdClasses[differentIndivids[c]])
					  createdLinks[cl.obj._id] = cl;
				  }
			  }
		  } else if(differentIndivids.length === 2 && createdClasses[differentIndivids[0]] && createdClasses[differentIndivids[1]]){
			const locLink = [x+50, y+150, x+50, y+350];
			let cl = await Create_New_OWLGrEd_Element(locLink, "DifferentIndivid", true, createdClasses[differentIndivids[0]], createdClasses[differentIndivids[1]])
			createdLinks[cl.obj._id] = cl;
		  }
		}
	}
	
	if(ontology.sameAsIndivids && (importSettings?.showIndividuals ?? true) === true && (importSettings?.showSameIndividuals ?? true) === true && (importSettings?.showSameIndividualsType_graph ?? true) === true){
	
		let allSameAs = ontology.sameAsIndivids;

		for (let dc = 0; dc < allSameAs.length; dc++) {
		  const sameAsIndivids = allSameAs[dc];
		  if((importSettings?.showSameIndividualsGraphicsGroupAsBoxes ?? true) === true && sameAsIndivids.length > 2){
			  newPosition = { height: 150, width: 150, x: x, y: y};
			  y = y + 20;
			  let dt = await Create_New_OWLGrEd_Element(newPosition, "SameAsIndivids", false)
			  createdClasses[dt.obj._id] = dt;
			  for (let c = 0; c < sameAsIndivids.length; c++) {
				  if(createdClasses[sameAsIndivids[c]]){
					  const locLink = [x+50, y+150, x+50, y+350];
					  let cl = await Create_New_OWLGrEd_Element(locLink, "Line", true, dt, createdClasses[sameAsIndivids[c]])
					  createdLinks[cl.obj._id] = cl;
				  }
			  }
		  } else if(sameAsIndivids.length === 2 && createdClasses[sameAsIndivids[0]] && createdClasses[sameAsIndivids[1]]){
			const locLink = [x+50, y+150, x+50, y+350];
			let cl = await Create_New_OWLGrEd_Element(locLink, "SameAsIndivid", true, createdClasses[sameAsIndivids[0]], createdClasses[sameAsIndivids[1]])
			createdLinks[cl.obj._id] = cl;
		  }
		}
	}

	let editor = Interpreter.editor;

		let element_list = editor.getElements();
		var boxes = [element_list[pr.obj._id]];
		var lines = [];
		for(let elem_id in createdClasses){
			let element  = element_list[createdClasses[elem_id].obj._id];
			boxes.push(element)
		}

		for(let elem_id in createdLinks){
			let element  = element_list[createdLinks[elem_id].obj._id];
			lines.push(element)
		}

		// console.log(boxes, lines)
		// await delay(1500);
		Interpreter.execute("ComputeLayout", [200, 200, boxes, lines]);

}

function combineRestrictions(restrictions) {
  if (!Array.isArray(restrictions) || restrictions.length === 0) return [];

  const keyOf = r => JSON.stringify([r.subject,r.onProperty,r.onClass,r.inverse===true]);

  // Keep the property direction when combining quantifiers and cardinality.
  const groups = new Map();
  for (const r of restrictions) {
    const k = keyOf(r);
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(r);
  }

  const out = [];

  for (const [key, arr] of groups) {
    if (arr.length === 1) {
      out.push(arr[0]);
      continue;
    }

    // collect exacts (value + type)
    const exacts = arr
      .map(r => {
        if (Number.isInteger(r.qualifiedCardinality)) {
          return { type: 'qualified', value: r.qualifiedCardinality, r };
        }
        if (Number.isInteger(r.cardinality)) {
          return { type: 'unqualified', value: r.cardinality, r };
        }
        return null;
      })
      .filter(Boolean);

    // rule: do not combine if there are DIFFERENT exact cardinalities
    if (exacts.length > 1) {
      const first = exacts[0];
      const conflict = exacts.some(e => e.value !== first.value || e.type !== first.type);
      if (conflict) {
        // push all as-is, unmerged
        out.push(...arr);
        continue;
      }
    }

    // start combined from a shallow clone of the first, then normalize/merge
    const base = { ...arr[0] };

    // helper to merge a numeric field by fn across all defined integers
    const pick = (field, reducer) => {
      const vals = arr.map(r => r[field]).filter(v => Number.isInteger(v));
      return vals.length ? vals.reduce(reducer) : null;
    };

    // helpers for agreement on fillers
    const agree = (field) => {
      const vals = arr.map(r => r[field]).filter(v => v !== null);
      if (vals.length === 0) return null;
      const first = vals[0];
      return vals.every(v => v === first) ? first : null;
    };

    // Build merged object
    const merged = {
      // identifiers
      subject: base.subject ?? null,
      onProperty: base.onProperty ?? null,
      inverse: base.inverse === true,
      onClass: base.onClass ?? null,
      onDataRange: base.onDataRange ?? null,

      // keep all source bnodes for traceability
      bnode: arr.map(r => r.bnode).filter(Boolean),

      // fillers: keep only if all non-null agree
      someValuesFrom: agree('someValuesFrom'),
      allValuesFrom:  agree('allValuesFrom'),
      hasValue:       agree('hasValue'),

      // exacts: prefer the one that exists in the group (qualified beats unqualified if both present & equal)
      cardinality: null,
      qualifiedCardinality: null,

      // mins: take MIN across present values (your rule)
      minCardinality:            pick('minCardinality',            (a, b) => Math.min(a, b)),
      minQualifiedCardinality:   pick('minQualifiedCardinality',   (a, b) => Math.min(a, b)),

      // maxs: take MAX across present values (your rule)
      maxCardinality:            pick('maxCardinality',            (a, b) => Math.max(a, b)),
      maxQualifiedCardinality:   pick('maxQualifiedCardinality',   (a, b) => Math.max(a, b)),
    };

    // set exact if present (we already ensured no conflict)
    if (exacts.length >= 1) {
      // prefer qualified over unqualified if both present and equal
      const hasQualified = exacts.find(e => e.type === 'qualified');
      if (hasQualified) {
        merged.qualifiedCardinality = hasQualified.value;
      } else {
        merged.cardinality = exacts[0].value;
      }
    }

    out.push(merged);
  }

  return out;
}



function getDatatypeLocalName(iri) {
  if (!iri) return null;

  const builtInDatatypePrefixes = {
    "http://www.w3.org/2000/01/rdf-schema#": [
      "Literal"
    ],
    "http://www.w3.org/2001/XMLSchema#": [
      "NCName", "NMTOKEN", "Name", "anyURI", "base64Binary", "boolean",
      "byte", "dateTime", "dateTimeStamp", "decimal", "double", "float",
      "hexBinary", "int", "integer", "language", "long", "negativeInteger",
      "nonNegativeInteger", "nonPositiveInteger", "normalizedString",
      "positiveInteger", "short", "string", "token", "unsignedByte",
      "unsignedInt", "unsignedLong", "unsignedShort", "date", "time"
    ],
    "http://www.w3.org/1999/02/22-rdf-syntax-ns#": [
      "PlainLiteral", "XMLLiteral"
    ],
    "http://www.w3.org/2002/07/owl#": [
      "rational", "real"
    ]
  };

  // Find which prefix matches
  for (const [prefix, names] of Object.entries(builtInDatatypePrefixes)) {
    if (iri.startsWith(prefix)) {
      const localName = iri.substring(prefix.length);
      if (names.includes(localName)) {
        return localName;
      }
    }
  }

  return null; // or iri if you prefer returning unchanged
}

// Format a datatype IRI for OWLGrEd UI compartments.
// - built-ins -> short local name (integer, string, ...)
// - named custom datatypes -> prefixed name if known
// - fallback -> iriToPrefixed
function formatDatatypeForUI(iri, ontologyOrPrefixes) {
  if (!iri) return null;
  const local = getDatatypeLocalName(iri);
  if (local) return local;

  // Allow passing either full ontology object (preferred) or prefixes map
  const prefixes = ontologyOrPrefixes?.prefixes || ontologyOrPrefixes || {};
  const prefixed = (ontologyOrPrefixes?.dataTypes?.[iri]?.prefixed) || null;
  return prefixed || iriToPrefixed(iri, prefixes);
}

function buildDatatypeDefinitionForUI(dt, ontology) {
  if (!dt || dt.definitionRangeIssue) return null;
  if (dt.definitionExpression) return dt.definitionExpression;

  if (dt.base) {
    const baseName = formatDatatypeForUI(dt.base, ontology);
    if (dt.restrictions && dt.restrictions.length) {
      const parts = dt.restrictions
        .map(r => (r && r.facet && r.value) ? `${r.facet} ${r.value}` : null)
        .filter(Boolean);
      if (parts.length) return `(${baseName}[${parts.join(', ')}])`;
    }
    return baseName;
  }
  return null;
}



function formatCardinalityRange(restriction = {}) {
  // Convert numbers, strings, or N3.js RDF literals
  // to non-negative integer strings.
  const toCardinality = (value) => {
    if (value?.termType === "Literal") {
      value = value.value;
    }

    if (typeof value === "number") {
      return Number.isSafeInteger(value) && value >= 0
        ? String(value)
        : null;
    }

    if (typeof value !== "string" || !/^\+?\d+$/.test(value)) {
      return null;
    }

    return BigInt(value).toString();
  };

  // Prefer qualified cardinality when available
  const exact =
    toCardinality(restriction.qualifiedCardinality) ??
    toCardinality(restriction.cardinality);

  if (exact !== null) {
    return exact;
  }

  const min =
    toCardinality(restriction.minQualifiedCardinality) ??
    toCardinality(restriction.minCardinality);

  const max =
    toCardinality(restriction.maxQualifiedCardinality) ??
    toCardinality(restriction.maxCardinality);

  if (min === null && max === null) {
    return null;
  }

  return `${min ?? "0"}..${max ?? "*"}`;
}

/*
// Returns a string like "0..n", "1..*", or "n..m"
function formatCardinalityRange(restriction) {
  // 1) Exact cardinality dominates (qualified preferred)
  const exact =
    (Number.isInteger(restriction.qualifiedCardinality) ? restriction.qualifiedCardinality : null) ??
    (Number.isInteger(restriction.cardinality) ? restriction.cardinality : null);

  if (exact !== null) {
    return exact;
  }

  // 2) Otherwise use min/max (qualified preferred)
  let min =
    (Number.isInteger(restriction.minQualifiedCardinality) ? restriction.minQualifiedCardinality : null) ??
    (Number.isInteger(restriction.minCardinality) ? restriction.minCardinality : null);

  let max =
    (Number.isInteger(restriction.maxQualifiedCardinality) ? restriction.maxQualifiedCardinality : null) ??
    (Number.isInteger(restriction.maxCardinality) ? restriction.maxCardinality : null);

  // 3) Existential-style fillers imply at least 1
  //    - someValuesFrom(C) ⇒ ∃R.C ⇒ min ≥ 1
  //    - hasValue(v)       ⇒ ∃R.{v} ⇒ min ≥ 1
  // if ((restriction.someValuesFrom || restriction.hasValue) && (min === null || min < 1)) {
    // min = 1;
  // }

  // 4) Defaults for missing bounds
  if (min === null) min = 0;
  const maxStr = (max === null) ? '*' : String(max);

  return `${min}..${maxStr}`;
  // return null;
}*/

// Read an RDF list (rdf:first/rest ... rdf:nil) into an array of terms
function parseRdfList(store, head) {
  const RDF_FIRST = namedNode(RDF + 'first');
  const RDF_REST  = namedNode(RDF + 'rest');
  const RDF_NIL   = namedNode(RDF + 'nil');

  const out = [];
  let cur = head;

  // If it's not a BNode, treat as single-item list
  if (cur.termType !== 'BlankNode') return [cur];

  // defensive loop breaker
  const seen = new Set();

  while (cur && cur.termType === 'BlankNode' && !seen.has(cur.value)) {
    seen.add(cur.value);

    const first = store.getQuads(cur, RDF_FIRST, null, null)[0]?.object;
    if (!first) break;
    out.push(first);

    const rest = store.getQuads(cur, RDF_REST, null, null)[0]?.object;
    if (!rest || (rest.termType === 'NamedNode' && rest.value === RDF_NIL.value)) break;
    cur = rest;
  }
  return out;
}

// -------------------------
// Datatype (data range) expression import helpers
//   Supports OWL 2 datatype expressions serialized as blank nodes, including:
//   - owl:onDatatype + owl:withRestrictions
//   - owl:intersectionOf / owl:unionOf
//   - owl:datatypeComplementOf
//   - owl:oneOf
// Produces Manchester-style datatype expressions compatible with data_range_grammar_OWLGrEd.pegjs
// -------------------------

const XSD_FACET_TO_MANCHESTER = {
  [XSD + 'minExclusive']: '>',
  [XSD + 'minInclusive']: '>=',
  [XSD + 'maxExclusive']: '<',
  [XSD + 'maxInclusive']: '<=',
  [XSD + 'length']: 'length',
  [XSD + 'maxLength']: 'maxLength',
  [XSD + 'minLength']: 'minLength',
  [XSD + 'pattern']: 'pattern',
  // OWL2 uses rdf:langRange for language-range restrictions; grammar uses 'langPattern'
  [RDF + 'langRange']: 'langPattern',
};

function datatypeIriToManchester(iri, prefixes = {}) {
  if (!iri) return null;
  const builtIn = getDatatypeLocalName(iri);
  if (builtIn) return builtIn;
  const name = expressionEntityName(iri,prefixes);
  return [XSD,RDF,RDFS,OWL].some(namespace=>getDatatypeLocalName(namespace+name)) ? `<${iri}>` : name;
}

function escapeQuotedString(s) {
  return String(s).replace(/\\/g, '\\\\').replace(/"/g, '\\"');
}

function literalToManchester(lit, prefixes = {}) {
  if (!lit) return null;

  if (lit.termType !== 'Literal') {
    // Some lists may (non-standardly) contain IRIs; fall back
    if (lit.termType === 'NamedNode') return iriToPrefixed(lit.value, prefixes);
    return null;
  }

  const dtIri = lit.datatype?.value;
  const lang = lit.language || '';

  // If language tag present, always emit "..."@lang
  if (lang) {
    return `"${escapeQuotedString(lit.value)}"@${lang}`;
  }

  // Un-typed or xsd:string-like: emit simple quoted string
  if (!dtIri || dtIri === XSD + 'string' || dtIri === RDF + 'langString') {
    return `"${escapeQuotedString(lit.value)}"`;
  }

  // Numeric-like literals: prefer bare token if it looks like a number
  const v = String(lit.value).trim();
  if (/^[+-]?\d+$/.test(v) || /^[+-]?\d+\.\d+$/.test(v) || /^[+-]?(?:\d+\.)?\d+[eE][+-]?\d+(?:[fF])?$/.test(v)) {
    return v;
  }

  // Otherwise: "v"^^datatype
  const dtName = datatypeIriToManchester(dtIri, prefixes);
  return `"${escapeQuotedString(lit.value)}"^^${dtName}`;
}

// Serialize an OWL2 datatype expression node to Manchester datatype expression (no outer parentheses added here).
// Returns { text, needsParens }
function recordImportedDataRange(state,entity,field,text,predicate) {
  const issue = field==='definitionExpression' ? 'definitionRangeIssue' : 'rangeExpressionIssue';
  if (!text || (entity[field] && entity[field]!==text) || entity[issue]) {
    if (!entity[issue])
      (state.unprocessedAxioms ||= []).push({type:'UnresolvedDataRange',subject:entity.iri,predicate});
    entity[issue] = true;
    delete entity[field];
    return;
  }
  entity[field] = text;
}

function dataRangeLiteral(lit,prefixes) {
  if (lit?.termType!=='Literal') return null;
  const value = lit.value;
  const datatype = lit.datatype?.value;
  const quoted = `"${escapeQuotedString(value)}"`;
  if (lit.language) return `${quoted}@${lit.language.toLowerCase()}`;
  if (!datatype || datatype===XSD+'string') return quoted;
  if (datatype===XSD+'integer' && /^[+-]?\d+$/.test(value)) return value;
  if (datatype===XSD+'decimal' && /^[+-]?\d+\.\d+$/.test(value)) return value;
  return `${quoted}^^${datatypeIriToManchester(datatype,prefixes)}`;
}

// The whole range must be representable. For example, an unsupported facet
// must never turn a bounded integer definition into an unrestricted integer.
function serializeDataRange(store,term,prefixes = {},visited = new Set()) {
  const invalid = {text:null,needsParens:false};
  if (term?.termType==='NamedNode')
    return {text:datatypeIriToManchester(term.value,prefixes),needsParens:false};
  if (term?.termType!=='BlankNode' || visited.has(term.value)) return invalid;
  const ancestors = new Set(visited).add(term.value);
  const get = predicate => store.getQuads(term,namedNode(OWL+predicate),null,null);
  const constructors = ['intersectionOf','unionOf','datatypeComplementOf','oneOf','onDatatype']
    .flatMap(get);
  const restrictionLists = get('withRestrictions');
  if (constructors.length!==1) return invalid;
  const {predicate,object} = constructors[0];
  const operator = predicate.value.slice(OWL.length);
  if (operator==='onDatatype') {
    if (object.termType!=='NamedNode' || restrictionLists.length!==1) return invalid;
    const entries = readClassOperands(store,restrictionLists[0].object);
    const facets = entries.map(item=>{
      if (item.termType!=='BlankNode') return null;
      const statements = store.getQuads(item,null,null,null);
      if (statements.length!==1) return null;
      const [statement] = statements;
      const facet = XSD_FACET_TO_MANCHESTER[statement.predicate.value];
      const value = dataRangeLiteral(statement.object,prefixes);
      return facet && value ? `${facet} ${value}` : null;
    });
    if (!facets.length || facets.some(value=>!value)) return invalid;
    return {text:`${datatypeIriToManchester(object.value,prefixes)}[${facets.join(', ')}]`,needsParens:true};
  }
  if (restrictionLists.length) return invalid;
  const childText = child=>{
    const childRange = serializeDataRange(store,child,prefixes,ancestors);
    return childRange.text && (childRange.needsParens ? `(${childRange.text})` : childRange.text);
  };
  if (operator==='datatypeComplementOf') {
    const inner = childText(object);
    return inner ? {text:`not ${inner}`,needsParens:true} : invalid;
  }
  const items = readClassOperands(store,object);
  if (operator==='oneOf') {
    const literals = items.map(item=>dataRangeLiteral(item,prefixes));
    if (!literals.length || literals.some(value=>!value)) return invalid;
    return {text:`{ ${literals.join(', ')} }`,needsParens:true};
  }
  const parts = items.map(childText);
  if (parts.length<2 || parts.some(item=>!item)) return invalid;
  return {text:parts.join(operator==='intersectionOf' ? ' and ' : ' or '),needsParens:true};
}

// Convenience: wrap complex expressions with parentheses for UI compartments where OWLGrEd expects "( ... )"
function serializeDataRangeForUI(store, term, prefixes = {}) {
  const res = serializeDataRange(store, term, prefixes, new Set());
  if (!res.text) return null;
  return res.needsParens ? `(${res.text})` : res.text;
}



/* =========================
   Class expression import helpers (Manchester)
   Supports OWL 2 class expressions serialized as blank nodes, including:
   - owl:complementOf
   - owl:intersectionOf / owl:unionOf
   - owl:oneOf (enumeration)
   - owl:Restriction (some/only/value/Self/min/max/exactly, incl. qualified)
   Also supports datatype/data-range fillers by delegating to serializeDataRange().
   Produces Manchester-style class expressions compatible with class_expression_grammar_OWLGrEd.pegjs
========================= */

function termLooksLikeDatatypeIri(iri) {
  if (!iri) return false;
  return (
    iri.startsWith(XSD) ||
    iri === RDFS + 'Literal' ||
    iri === RDF + 'langString' ||
    iri === RDF + 'PlainLiteral' ||
    iri === OWL + 'real' ||
    iri === OWL + 'rational' ||
    !!getDatatypeLocalName(iri)
  );
}

function serializeSomePrimary(store, term, prefixes = {}, visited = new Set()) {
  if (!term) return null;

  // Named resources (class / datatype / individual)
  if (term.termType === 'NamedNode') {
    return termLooksLikeDatatypeIri(term.value)
      ? formatDatatypeForUI(term.value, prefixes)
      : expressionEntityName(term.value, prefixes);
  }

  // Literals (for value / literal list)
  if (term.termType === 'Literal') {
    return literalToManchester(term, prefixes);
  }

  // Blank nodes: could be class expr, restriction, or datatype expression
  if (term.termType !== 'BlankNode') return null;

  // Object class operators and data-range operators can share RDF list
  // predicates. Use the Class serializer for Boolean operands so nested
  // grouping is preserved and malformed operand lists fail as a whole.
  const classOperators = ['intersectionOf','unionOf','complementOf','onProperty'];
  const isClassExpression = classOperators.some(predicate =>
    store.getQuads(term,namedNode(OWL+predicate),null,null).length);
  const result = isClassExpression ? serializeClassExpression(store,term,prefixes,visited)
    : serializeDataRange(store,term,prefixes,new Set(visited));
  if (!result?.text) return null;
  return result.needsParens ? `(${result.text})` : result.text;
}

// Manchester aliases have a narrower syntax than Turtle prefixed names.
function expressionEntityName(iri, prefixes, individual = false) {
  const canUse = name => /^(?:[A-Za-z](?:[\w-]|\.(?=[\w-]))*:)?[A-Za-z_][\w.-]*$/.test(name) &&
    (!/^(?:and|or|not|that|inverse|some|only|value|self|min|max|exactly|Thing|Nothing|true|false)$/i.test(name) ||
      (!individual && ['Thing','Nothing'].includes(name) && iri===OWL+name));
  const base = prefixes[''] ?? prefixes[':'];
  if (base && iri.startsWith(base)) {
    const local = iri.slice(base.length);
    if (!local.includes(':') && canUse(local)) return local;
  }
  const name = iriToPrefixed(iri, prefixes);
  return canUse(name) ? name : `<${iri}>`;
}

function readClassOperands(store, head, graph = null, allowNamedCells = false) {
  const items = [], visited = new Set();
  let node = head;
  while ((node?.termType === 'BlankNode' || allowNamedCells && node?.termType==='NamedNode' &&
      node.value!==RDF+'nil') && !visited.has(node.id)) {
    visited.add(node.id);
    const [first, rest] = ['first', 'rest'].map(predicate =>
      store.getQuads(node, namedNode(RDF + predicate), null, graph));
    if (first.length !== 1 || rest.length !== 1) return [];
    items.push(first[0].object);
    node = rest[0].object;
  }
  return node?.termType === 'NamedNode' && node.value === RDF + 'nil' ? items : [];
}

function serializeRestrictionManchester(store, bn, prefixes = {}, visited = new Set(), dataProperty = false, enumerationFiller = null) {
  const get = predicate => store.getQuads(bn,namedNode(OWL+predicate),null,null);
  const properties = get('onProperty');
  const restrictions = ['someValuesFrom','allValuesFrom','hasValue','hasSelf',
    'minCardinality','maxCardinality','cardinality',
    'minQualifiedCardinality','maxQualifiedCardinality','qualifiedCardinality'];
  if (properties.length!==1 || restrictions.flatMap(get).length!==1 ||
      get('onClass').length+get('onDataRange').length>1) return null;
  const onProp = properties[0].object;
  let inverse = false;
  let propIri = null;

  if (onProp?.termType === 'NamedNode') {
    propIri = onProp.value;
  } else if (onProp?.termType === 'BlankNode') {
    const inverseRows = store.getQuads(onProp, namedNode(OWL + 'inverseOf'), null, null);
    const inv = inverseRows[0]?.object;
    if (inverseRows.length===1 && inv?.termType === 'NamedNode') {
      inverse = true;
      propIri = inv.value;
    }
  }

  if (!propIri) return null;

  const propTxt = expressionEntityName(propIri, prefixes);
  const headTxt = inverse ? `inverse (${propTxt})` : propTxt;

  // Fillers
  const some = store.getQuads(bn, namedNode(OWL + 'someValuesFrom'), null, null)[0]?.object || null;
  const all  = store.getQuads(bn, namedNode(OWL + 'allValuesFrom'), null, null)[0]?.object || null;
  const hv   = store.getQuads(bn, namedNode(OWL + 'hasValue'), null, null)[0]?.object || null;
  const hs   = store.getQuads(bn, namedNode(OWL + 'hasSelf'), null, null)[0]?.object || null;

  // Cardinalities
  const minCard  = store.getQuads(bn, namedNode(OWL + 'minCardinality'), null, null)[0]?.object || null;
  const maxCard  = store.getQuads(bn, namedNode(OWL + 'maxCardinality'), null, null)[0]?.object || null;
  const card     = store.getQuads(bn, namedNode(OWL + 'cardinality'), null, null)[0]?.object || null;
  const qMinCard = store.getQuads(bn, namedNode(OWL + 'minQualifiedCardinality'), null, null)[0]?.object || null;
  const qMaxCard = store.getQuads(bn, namedNode(OWL + 'maxQualifiedCardinality'), null, null)[0]?.object || null;
  const qCard    = store.getQuads(bn, namedNode(OWL + 'qualifiedCardinality'), null, null)[0]?.object || null;

  const onClass     = store.getQuads(bn, namedNode(OWL + 'onClass'), null, null)[0]?.object || null;
  const onDataRange = store.getQuads(bn, namedNode(OWL + 'onDataRange'), null, null)[0]?.object || null;

  if ((onClass || onDataRange) && (some || all || hv || hs) || dataProperty && onClass) return null;

  const cardinality = lit => lit?.termType==='Literal' && /^\+?[0-9]+$/.test(lit.value)
    ? lit.value.replace(/^\+/,'').replace(/^0+(?=[0-9])/,'') : null;

  const declared = kind => store.getQuads(namedNode(propIri),namedNode(RDF+'type'),namedNode(OWL+kind),null).length > 0;

  if (inverse && (dataProperty || onDataRange || declared('DatatypeProperty'))) return null;
  if (inverse && [some,all,onClass].some(term=>term && (term.termType==='Literal' ||
      (term.termType==='NamedNode' && termLooksLikeDatatypeIri(term.value))))) return null;

  const serializeFiller = (term, asData) => {
    asData ||= term.termType==='BlankNode' && declared('DatatypeProperty');
    if (enumerationFiller) {
      if (asData || !term.equals(enumerationFiller)) return null;
      const result = serializeClassExpression(store,term,prefixes,visited);
      return result.text && (result.needsParens && !result.isEnumeration ? `(${result.text})` : result.text);
    }
    if (!asData) return serializeSomePrimary(store,term,prefixes,visited);
    const range = serializeDataRange(store,term,prefixes,visited);
    return range.text && (range.needsParens ? `(${range.text})` : range.text);
  };

  // some / only
  if (some) {
    const v = serializeFiller(some,dataProperty);
    return v ? `${headTxt} some ${v}` : null;
  }
  if (all) {
    const v = serializeFiller(all,dataProperty);
    return v ? `${headTxt} only ${v}` : null;
  }

  if (hv || hs) {
    const isDataProperty = dataProperty || declared('DatatypeProperty');
    if (hv?.termType==='Literal') {
      // Preserve the RDF term. Only xsd:integer and xsd:decimal can safely
      // use the corresponding bare Manchester numeric forms.
      const lang = hv.language;
      if (inverse || declared('ObjectProperty') ||
          /[\u0000\uD800-\uDFFF]/u.test(hv.value) || hv.direction ||
          (lang ? !/^[a-z]+(?:-[a-z0-9]+)*$/i.test(lang) : [RDF+'langString',RDF+'dirLangString'].includes(hv.datatype?.value))) return null;
      const value = dataRangeLiteral(hv,prefixes);
      return value ? `${headTxt} value ${value}` : null;
    }
    if (isDataProperty) return null;
    if (hv?.termType==='NamedNode')
      return `${headTxt} value ${expressionEntityName(hv.value,prefixes,true)}`;
    if (hs?.termType==='Literal' && hs.datatype?.value===XSD+'boolean' && ['true','1'].includes(hs.value))
      return `${headTxt} Self`;
    return null;
  }

  // Cardinalities (prefer qualified when present)
  const exact = cardinality(qCard) ?? cardinality(card);
  const min   = cardinality(qMinCard) ?? cardinality(minCard);
  const max   = cardinality(qMaxCard) ?? cardinality(maxCard);

  const fillerTerm = onClass || onDataRange || null;
  const fillerTxt = fillerTerm ? serializeFiller(fillerTerm,!!onDataRange) : null;
  if (Boolean(fillerTerm)!==Boolean(qMinCard || qMaxCard || qCard) ||
      (fillerTerm && !fillerTxt)) return null;

  if (exact!==null) {
    return fillerTxt ? `${headTxt} exactly ${exact} ${fillerTxt}` : `${headTxt} exactly ${exact}`;
  }
  if (min!==null) {
    return fillerTxt ? `${headTxt} min ${min} ${fillerTxt}` : `${headTxt} min ${min}`;
  }
  if (max!==null) {
    return fillerTxt ? `${headTxt} max ${max} ${fillerTxt}` : `${headTxt} max ${max}`;
  }

  return null;
}

function serializeClassExpression(store, term, prefixes = {}, visited = new Set(), enumerationFiller = null) {
  if (!term) return { text: null, needsParens: false };

  // Avoid cycles
  if (term.termType === 'BlankNode') {
    if (visited.has(term.value)) return { text: null, needsParens: false };
    visited = new Set(visited).add(term.value);
  }

  // Named class (or named datatype used as filler)
  if (term.termType === 'NamedNode') {
    const t = termLooksLikeDatatypeIri(term.value)
      ? formatDatatypeForUI(term.value, prefixes)
      : expressionEntityName(term.value, prefixes);
    return { text: t, needsParens: false };
  }

  // Restriction bnodes
  if (term.termType === 'BlankNode') {
    const constructors = ['onProperty','complementOf','intersectionOf','unionOf','oneOf'];
    if (constructors.flatMap(predicate =>
      store.getQuads(term,namedNode(OWL+predicate),null,null)).length!==1)
      return {text:null,needsParens:false};
    // If this looks like a Restriction, serialize it
    const hasOnProp = store.getQuads(term, namedNode(OWL + 'onProperty'), null, null).length > 0;
    if (hasOnProp) {
      const rTxt = serializeRestrictionManchester(store, term, prefixes, visited, false, enumerationFiller);
      return { text: rTxt, needsParens: true };
    }
    if (enumerationFiller) return {text:null,needsParens:false};

    // complementOf
    const comp = store.getQuads(term, namedNode(OWL + 'complementOf'), null, null)[0]?.object || null;
    if (comp) {
      const inner = serializeClassExpression(store, comp, prefixes, visited);
      const innerTxt = inner.text ? (inner.needsParens ? `(${inner.text})` : inner.text) : null;
      return { text: innerTxt ? `not ${innerTxt}` : null, needsParens: true };
    }

    // intersectionOf / unionOf
    const inter = store.getQuads(term,namedNode(OWL+'intersectionOf'),null,null)[0];
    if (inter) {
      const items = readClassOperands(store,inter.object,inter.graph,true);
      const parts = items.map(t => {
        const r = serializeClassExpression(store, t, prefixes, visited);
        return r.text ? (r.needsParens ? `(${r.text})` : r.text) : null;
      });
      return { text: parts.length >= 2 && parts.every(Boolean) ? parts.join(' and ') : null,
        needsParens: true };
    }

    const uni = store.getQuads(term,namedNode(OWL+'unionOf'),null,null)[0];
    if (uni) {
      const items = readClassOperands(store,uni.object,uni.graph,true);
      const parts = items.map(t => {
        const r = serializeClassExpression(store, t, prefixes, visited);
        return r.text ? (r.needsParens ? `(${r.text})` : r.text) : null;
      });
      return { text: parts.length >= 2 && parts.every(Boolean) ? parts.join(' or ') : null,
        needsParens: true };
    }

    // oneOf (class enumeration)
    const enumeration = store.getQuads(term,namedNode(OWL+'oneOf'),null,null)[0];
    if (enumeration) {
      const items = readClassOperands(store,enumeration.object,enumeration.graph,true);
      if (!items.length || items.some(item=>!['NamedNode','BlankNode'].includes(item.termType)))
        return {text:null,needsParens:false};
      const parts = items.map(item=>item.termType==='BlankNode' ? '_:'+item.value :
        expressionEntityName(item.value,prefixes,true));
      return {text:`{ ${parts.join(', ')} }`,needsParens:true,isEnumeration:true};
    }

    // Unknown/unsupported bnode form
    return { text: null, needsParens: false };
  }

  return { text: null, needsParens: false };
}

function importedDisjointExpressions(cls, ontology, settings) {
  const seen = new Set();
  return (cls.disjointClassExpressions ?? []).filter(text=>{
    if (!showImportedClassExpressionRestriction(text,settings,cls)) return false;
    const expression = (text.includes('{') || cls.dataValueExpressions?.includes(text)) &&
      normalizeClassExpression(text,ontology);
    if (!expression?.objectEnumeration && !expression?.hasDataValue) return true;
    if (seen.has(expression.text)) return false;
    seen.add(expression.text);
    return true;
  });
}

function showImportedClassExpressionRestriction(text, settings, cls) {
  return (settings?.showPropertyRestrictions!==false || !cls.classExpressionRestrictions?.includes(text)) &&
    (settings?.showDataProperties!==false || !cls.dataValueExpressions?.includes(text));
}

function showImportedSuperExpression(text, settings, cls) {
  if (settings?.showSubclasses === false || !showImportedClassExpressionRestriction(text,settings,cls)) return false;
  if (cls.dataRangeRestrictions?.includes(text) && settings?.showDataProperties === false) return false;
  const restriction = /^(?:inverse\s+\([^)]*\)|<[^<>]*>|[^\s()]+)\s+(?:some|only|value|self|min|max|exactly)\b/iu;
  return settings?.showPropertyRestrictions !== false || !restriction.test(text);
}

function serializeClassExpressionForUI(store, term, prefixes = {}) {
  const res = serializeClassExpression(store, term, prefixes, new Set());
  if (!res.text) return null;
  return res.needsParens ? `(${res.text})` : res.text;
}

// Map a key item term into { iri, inverse, kind }
// - Supports [ owl:inverseOf :p ] for inverse object properties
// - 'kind' ∈ {'object','data',null}; we try best-effort using known buckets/flags
function parseKeyItem(store, term, state) {
  if (!term) return null;

  // Inverse form: [ owl:inverseOf :p ]
  if (term.termType === 'BlankNode') {
    const inv = store.getQuads(term, namedNode(OWL + 'inverseOf'), null, null)[0]?.object;
    if (inv && inv.termType === 'NamedNode') {
      // inverse only makes sense for object properties
      return { iri: inv.value, inverse: true, kind: 'object' };
    }
    return null; // unsupported blank node (ignore gracefully)
  }

  if (term.termType === 'NamedNode') {
    const iri = term.value;
    // Try to classify using what we know so far
    const isOP = state.isObjectProp?.has?.(iri) || !!state.objectProperties[iri];
    const isDP = state.isDataProp?.has?.(iri)   || !!state.dataProperties[iri];
    const kind = isOP ? 'object' : (isDP ? 'data' : null);
    return { iri, inverse: false, kind };
  }

  return null;
}

// Map a chain "item" term to { iri, inverse } supporting [ owl:inverseOf :p ]
function parseChainItem(store, term) {
  if (!term) return null;
  if (term.termType === 'NamedNode') {
    return { iri: term.value, inverse: false };
  }
  if (term.termType === 'BlankNode') {
    // check for [ owl:inverseOf :p ]
    const inv = store.getQuads(term, namedNode(OWL + 'inverseOf'), null, null)[0]?.object;
    if (inv && inv.termType === 'NamedNode') {
      return { iri: inv.value, inverse: true };
    }
  }
  // unsupported form (e.g., nested expressions) — skip
  return null;
}

function getComplementTargetIri(store, bn) {
  if (!bn || bn.termType !== 'BlankNode') return null;

  const statements = store.getQuads(bn, null, null, null);
  const targets = statements.filter(quad => quad.predicate.value === OWL + 'complementOf');
  const otherConstructors = ['intersectionOf', 'unionOf', 'oneOf', 'onProperty', 'onDatatype',
    'datatypeComplementOf'];
  if (targets.length !== 1 || targets[0].object.termType !== 'NamedNode' ||
      statements.some(quad => otherConstructors.some(name => quad.predicate.value === OWL + name)))
    return null;
  return targets[0].object.value;
}

function flattenObjectToArray(obj, prefix = '') {
    let result = [];
    for (let key in obj) {
        if (!obj.hasOwnProperty(key)) continue;
        const value = obj[key];
        const attrName = prefix ? `${prefix}.${key}` : key;

        if (value !== null && typeof value === 'object' && !Array.isArray(value)) {
            result = result.concat(flattenObjectToArray(value, attrName));
        } else {
            result.push({ attrName, attrValue: value });
        }
    }
    return result;
}


// v0.13: equality (owl:sameAs) is transitive; unlike differentFrom,
// its grouped visualization uses connected components rather than cliques.
function identityComponentsV13(pairs) {
  const adj = new Map();
  for (const [a, b] of uniqueUndirectedPairs(pairs)) {
    if (!adj.has(a)) adj.set(a, new Set());
    if (!adj.has(b)) adj.set(b, new Set());
    adj.get(a).add(b); adj.get(b).add(a);
  }
  const seen = new Set(), groups = [];
  for (const start of [...adj.keys()].sort()) {
    if (seen.has(start)) continue;
    const group = [], todo = [start];
    seen.add(start);
    while (todo.length) {
      const node = todo.pop(); group.push(node);
      for (const next of adj.get(node)) if (!seen.has(next)) {
        seen.add(next); todo.push(next);
      }
    }
    if (group.length >= 2) groups.push(group.sort());
  }
  return groups;
}

function groupDisjointClasses(pairs) {
  // 1) Normalise pairs (unordered, no duplicates, no self-pairs)
  const edgeSet = new Set();
  const nodes = new Set();

  for (const [a, b] of pairs) {
    if (!a || !b || a === b) continue;
    const [x, y] = a < b ? [a, b] : [b, a];
    const key = x + '||' + y;
    if (edgeSet.has(key)) continue;
    edgeSet.add(key);
    nodes.add(x);
    nodes.add(y);
  }

  // 2) Build adjacency map
  const adj = new Map();
  for (const n of nodes) adj.set(n, new Set());
  for (const key of edgeSet) {
    const [x, y] = key.split('||');
    adj.get(x).add(y);
    adj.get(y).add(x);
  }

  // 3) Bron–Kerbosch algorithm for maximal cliques
  const cliques = [];

  function bronKerbosch(R, P, X) {
    if (P.size === 0 && X.size === 0) {
      if (R.size >= 2) {
        cliques.push(Array.from(R)); // one maximal disjoint group
      }
      return;
    }

    // simple pivot (first element of P ∪ X)
    const unionPX = new Set([...P, ...X]);
    const u = unionPX.values().next().value;
    const pWithoutNeighborsOfU = [...P].filter(v => !adj.get(u).has(v));

    for (const v of pWithoutNeighborsOfU) {
      const Nv = adj.get(v);
      bronKerbosch(
        new Set([...R, v]),
        new Set([...P].filter(x => Nv.has(x))),
        new Set([...X].filter(x => Nv.has(x)))
      );
      P.delete(v);
      X.add(v);
    }
  }

  bronKerbosch(new Set(), new Set(nodes), new Set());

  return cliques;
}

function uniqueUndirectedPairs(pairs) {
  const seen = new Set();
  const out = [];

  for (const pair of pairs) {
    if (!Array.isArray(pair) || pair.length < 2) continue;

    const a = pair[0];
    const b = pair[1];
    if (!a || !b || a === b) continue;

    // canonical order
    const [x, y] = a < b ? [a, b] : [b, a];
    const key = `${x}||${y}`;

    if (seen.has(key)) continue;
    seen.add(key);
    out.push([x, y]);
  }

  return out;
}

function useOntologyPrefixAsDefault(prefixes, ontologyIRI) {
  // 0. If empty prefix already exists, do nothing
  if (prefixes[""] !== undefined) return prefixes;

  // 1. Find prefix whose namespace matches ontology IRI
  let ontologyPrefix = null;

  for (const [p, ns] of Object.entries(prefixes)) {
    if (ontologyIRI.startsWith(ns)) {
      ontologyPrefix = p;
      break;
    }
  }

  if (!ontologyPrefix) return prefixes; // ontology prefix missing

  // 2. Move that prefix to the empty key
  const updated = { ...prefixes };

  updated[""] = updated[ontologyPrefix];
  delete updated[ontologyPrefix];

  return updated;
}

function normalizeExpressionParts(parts) {
  return [...parts]
    .map(x => x.trim())
    .filter(Boolean)
    .sort((a, b) => a.localeCompare(b));
}

function parseTopLevelBinaryExpression(expr, operator) {
  const regex = operator === 'and' ? /\s+and\s+/i : /\s+or\s+/i;
  return normalizeExpressionParts(expr.split(regex));
}

function findClassByEquivalentExpression(classes, classNames, operator = 'and') {
  const targetParts = normalizeExpressionParts(classNames);

  for (const classObj of Object.values(classes)) {
    const expressions = classObj.equivalentClassExpressions || [];

    for (const expr of expressions) {
      const exprParts = parseTopLevelBinaryExpression(expr, operator);

      if (
        exprParts.length === targetParts.length &&
        exprParts.every((part, i) => part === targetParts[i])
      ) {
        return classObj;
      }
    }
  }

  return null;
}

export {
  loadOntololgyN3OWLGrEd,
  loadOntololgyFromProjectN3OWLGrEd,
  loadOntololgyFunctionalSyntaxOWLGrEd,
  loadOntololgyFromProjectFunctionalSyntaxOWLGrEd,
  loadOntololgyRDFLibOWLGrEd,
  loadOntololgyFromProjectRDFLibOWLGrEd
}
