// Server-side OWLGrEd ontology import using rdflib.js
// Generated from import_OWLGrEd.js logic, but using rdflib Store.match() and rdflib term constructors.
//

import * as $rdf from 'rdflib';
import { isBuiltInDatatype } from './builtInDatatypes_OWLGrEd.js';
import './deleteReviewedSyncBox.js';

const RDF  = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL  = 'http://www.w3.org/2002/07/owl#';
const XSD  = 'http://www.w3.org/2001/XMLSchema#';
const SKOS = 'http://www.w3.org/2004/02/skos/core#';
const skosObjectProperties = new Set(['member', 'broader', 'exactMatch'].map(name => SKOS + name));

function detectContentType(text) {
  const t = String(text || '').trim();
  if (!t) return 'text/turtle';

  // RDF/XML
  if (t.startsWith('<') && /<rdf:RDF\b|<\?xml\b/i.test(t)) return 'application/rdf+xml';

  // JSON-LD
  if (t.startsWith('{') && /"@context"\s*:/i.test(t)) return 'application/ld+json';

  // Turtle / TriG
  if (/@prefix\s+|PREFIX\s+/i.test(t)) return 'text/turtle';

  // N-Triples: <s> <p> <o> .
  if (/^<[^>]+>\s+<[^>]+>\s+.+\s+\.$/m.test(t)) return 'application/n-triples';

  // fallback
  return 'text/turtle';
}

function prefixesFromTurtle(text) {
  const prefixes = {};

  // @prefix ex: <http://example/> .
  const atPrefix = /@prefix\s+([A-Za-z][\w-]*)?:\s*<([^>]+)>\s*\./g;
  for (const m of text.matchAll(atPrefix)) prefixes[m[1] || ""] = m[2];

  // PREFIX ex: <http://example/>
  const sparqlPrefix = /PREFIX\s+([A-Za-z][\w-]*)?:\s*<([^>]+)>/gi;
  for (const m of text.matchAll(sparqlPrefix)) prefixes[m[1] || ""] = m[2];

  return prefixes;
}

function prefixesFromRdfXml(text) {
  const prefixes = {};

  // 1) Grab xmlns declarations
  const xmlnsRe = /\bxmlns(?::([A-Za-z_][\w.-]*))?\s*=\s*["']([^"']+)["']/g;
  for (const m of text.matchAll(xmlnsRe)) {
    const prefix = m[1] || ""; // default ns
    prefixes[prefix] = m[2];
  }

  // 2) If default namespace missing, try to infer it from ontology IRI/base
  if (!prefixes[""]) {
    // xml:base on root (common)
    let iri =
      (text.match(/\bxml:base\s*=\s*["']([^"']+)["']/i) || [])[1] ||
      // rdf:about on <owl:Ontology ...>
      (text.match(/<owl:Ontology\b[^>]*\brdf:about\s*=\s*["']([^"']+)["']/i) || [])[1] ||
      // rdf:ID on <owl:Ontology rdf:ID="X">  => base + "#X" usually; we'll treat base as "#"
      (text.match(/<owl:Ontology\b[^>]*\brdf:ID\s*=\s*["']([^"']+)["']/i) || [])[1];

    if (iri) {
      // If rdf:ID gave us just an ID token, we can't know the real base; best effort:
      // treat it as a local fragment base.
      if (!iri.includes(":") && !iri.includes("/") && !iri.includes("#")) {
        iri = `urn:ontology#`;
      } else {
        // normalize namespace to end with '#' or '/'
        iri = normalizeNamespace(iri);
      }
      prefixes[""] = iri;
    }
  }

  return prefixes;
}

function normalizeNamespace(iri) {
  // If it already ends with # or /, keep it.
  if (/[#\/]$/.test(iri)) return iri;

  // If it contains a fragment, keep up to and including '#'
  const hash = iri.lastIndexOf("#");
  if (hash !== -1) return iri.slice(0, hash + 1);

  // Otherwise keep up to last '/'
  const slash = iri.lastIndexOf("/");
  if (slash !== -1) return iri.slice(0, slash + 1);

  // Fallback
  return iri + "#";
}

function prefixesFromJsonLd(text) {
  const prefixes = {};
  const obj = JSON.parse(text);
  const ctx = obj["@context"];
  if (!ctx) return prefixes;

  const add = (c) => {
    if (c && typeof c === "object" && !Array.isArray(c)) {
      for (const [k, v] of Object.entries(c)) {
        if (typeof v === "string" && /[:/#]$/.test(v)) prefixes[k] = v; // heuristic
      }
    }
  };
  if (Array.isArray(ctx)) ctx.forEach(add); else add(ctx);
  return prefixes;
}

async function parseToStore(text, baseIri = 'urn:owlgred:base#', contentType) {
  const store = $rdf.graph();
  const ct = contentType || detectContentType(text);

  if (ct === 'application/ld+json') {
    await new Promise((resolve, reject) => {
      try {
        $rdf.parse(text, store, baseIri, ct, (err) => {
          if (err) reject(err);
          else resolve();
        });
      } catch (e) {
        reject(e);
      }
    });
  } else {
    // sync parse for turtle/rdfxml/ntriples
    $rdf.parse(text, store, baseIri, ct);
  }

  // const prefixes = { ...(store.namespaces || {}) };
  
  
   let prefixes = {};
  if (ct.includes("turtle") || ct.includes("trig")) prefixes = prefixesFromTurtle(text);
  else if (ct.includes("rdf+xml") || ct.includes("xml")) prefixes = prefixesFromRdfXml(text);
  else if (ct.includes("ld+json") || ct.includes("json")) prefixes = prefixesFromJsonLd(text);

  
  
  return { store, prefixes, contentType: ct };
}

// RDFLib can represent RDF/XML parseType=Collection as an internal term.
// Serialize every member into RDF first/rest statements before indexing.
function sourceDataset(store, unionHeads) {
  const statements = store.statements;
  const quads = [];
  const collections = new Map();
  const blankIds = new Set();
  for (const statement of statements) {
    for (const term of [statement.subject, statement.predicate, statement.object, statement.graph]) {
      if (term?.termType === 'BlankNode') blankIds.add(term.value);
    }
  }
  let nextId = 0;
  const newBlank = () => {
    let value;
    do { value = 'owlgred-ref-list-' + nextId++; } while (blankIds.has(value));
    blankIds.add(value);
    return {termType: 'BlankNode', value};
  };
  const named = value => ({termType: 'NamedNode', value});
  const termData = (term, graph) => {
    if (term?.termType === 'Collection') {
      if (!term.elements?.length) return named(RDF + 'nil');
      if (collections.has(term)) return collections.get(term);
      const cells = term.elements.map(newBlank);
      collections.set(term, cells[0]);
      term.elements.forEach((item, index) => {
        quads.push({subject: cells[index], predicate: named(RDF + 'first'), object: termData(item, graph), graph});
        quads.push({subject: cells[index], predicate: named(RDF + 'rest'),
          object: cells[index + 1] ?? named(RDF + 'nil'), graph});
      });
      return cells[0];
    }
    if (term?.termType === 'Literal') {
      return {termType: 'Literal', value: term.value, language: term.language ?? '', datatype: term.datatype?.value ?? ''};
    }
    return {termType: term?.termType ?? 'DefaultGraph', value: term?.value ?? ''};
  };
  for (const statement of statements) {
    const graph = termData(statement.graph ?? statement.why);
    const object = termData(statement.object, graph);
    if (statement.predicate.value===OWL+'disjointUnionOf') unionHeads.set(statement.object,object.value);
    quads.push({
      subject: termData(statement.subject, graph), predicate: termData(statement.predicate, graph),
      object, graph
    });
  }
  return quads;
}

async function saveOntologyRDFlib(ontologyText, options = {}) {
  const contentType = ['application/rdf+xml', 'application/ld+json'].includes(options?.contentType)
    ? options.contentType : undefined;
  let { store, prefixes } = await parseToStore(ontologyText, undefined, contentType);
  const unionHeads = new Map();
  const quads = options?.includeSource === true ? sourceDataset(store,unionHeads) : null;
  
	

  // Identify ontology node (if present) to set default prefix
  const ontologyQuads = store.match(
    null,
    $rdf.sym(RDF + 'type'),
    $rdf.sym(OWL + 'Ontology'),
    null
  );

  const ontologyNode = ontologyQuads[0]?.subject || null;

  const ontologyStructure = makeState(prefixes);

  const anonymousUnions = expandDisjointUnions(store, ontologyStructure, unionHeads);

  discoverEntitiesRDFlib(store, ontologyStructure, prefixes);
  routeTriplesRDFlib(store, ontologyStructure, prefixes);
  if (anonymousUnions.length) ontologyStructure.anonymousDisjointUnions = anonymousUnions
    .map(({members,...axiom})=>({...axiom,members:members.map(term=>{
      if (term.termType==='NamedNode') return {iri:term.value,text:expressionEntityName(term.value,prefixes)};
      return {text:serializeClassExpression(store,term,prefixes).text};
    })}));
  extendWithQualifierAnnotationsRDFlib(store, ontologyStructure, prefixes);
  extendWithAnnotationsRDFlib(store, ontologyStructure);

  if (quads) ontologyStructure.sourceRdfQuads = quads;
  return ontologyStructure;
}

function expandDisjointUnions(store, state, unionHeads) {
  const anonymous = [];
  const type = $rdf.sym(RDF + 'type');
  const owlClass = $rdf.sym(OWL + 'Class');
  for (const statement of store.match(null, $rdf.sym(OWL + 'disjointUnionOf'), null, null).slice()) {
    const {subject, object: list, why, predicate} = statement;
    const members = readBooleanOperands(store, list, why, true);
    const sourceHead = unionHeads.get(list) ?? list.value;
    // Remove the indexed statement directly so RDFLib Collection objects work too.
    store.removeStatement(statement);
    if (subject.termType !== 'NamedNode' || members.length < 2 ||
        members.some(term=>term.equals(subject)) ||
        !members.every(term => term.termType === 'NamedNode' || term.termType === 'BlankNode') ||
        new Set(members.map(term => term.termType + ':' + term.value)).size !== members.length) {
      (state.unprocessedAxioms ||= []).push({type: 'MalformedDisjointUnion', subject: subject.value,
        predicate: predicate.value, target: sourceHead, reason: 'Expected a named class and a list of distinct class expressions'});
      continue;
    }

    for (const term of [subject, ...members]) {
      if (term.termType === 'NamedNode') store.add(term, type, owlClass, why);
    }
    if (members.some(term=>term.termType==='BlankNode')) {
      anonymous.push({
        statement:[subject.value,predicate.value,sourceHead,why.value],
        owner:subject.value,members
      });
      continue;
    }

    const union = $rdf.blankNode();
    store.add(subject, $rdf.sym(OWL + 'equivalentClass'), union, why);
    store.add(union, type, owlClass, why);
    store.add(union, $rdf.sym(OWL + 'unionOf'), list, why);
    if (members.length === 2) {
      store.add(members[0], $rdf.sym(OWL + 'disjointWith'), members[1], why);
    } else {
      const group = $rdf.blankNode();
      store.add(group, type, $rdf.sym(OWL + 'AllDisjointClasses'), why);
      store.add(group, $rdf.sym(OWL + 'members'), list, why);
    }
  }
  return anonymous;
}

Meteor.methods({
  async loadOwlRDFLib(ontologyText, options) {
    return await saveOntologyRDFlib(ontologyText, options);
  }
});

function makeState(prefixes = {}) {
  return {
    prefixes,
    classes: {}, individuals: {}, objectProperties: {}, dataProperties: {}, annotationProperties: {}, dataTypes: {}, allDisjointClasses: [], allDisjointProperties: [], allDifferent: [],
    // auxiliary indexes
    isAnnotationProp: new Set(),
    isObjectProp: new Set(),
    isDataProp: new Set(),
	qualifierAnnotationProperty: 'http://lumii.lv/2011/1.0/extended#qualifier',
  };
}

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

function parseRestriction(store, bn) {
  if (!bn || bn.termType !== 'BlankNode') return null;

  const getO = (pIri) => store.match(bn, $rdf.sym(pIri), null, null).map(q => q.object);
  const hasTypeRestriction = store.match(bn, $rdf.sym(RDF + 'type'), $rdf.sym(OWL + 'Restriction'), null).length > 0;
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
      const inv = store.match(pTerm, $rdf.sym(OWL + 'inverseOf'), null, null)[0]?.object;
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

function discoverEntitiesRDFlib(store, state, prefixes = {}) {
  const type = $rdf.sym(RDF + 'type');

  const termKey = (t) => (t && t.termType === 'BlankNode') ? (`_:` + t.value) : (t ? t.value : null);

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
	if (oIri === OWL + 'Thing') {
	  ensure(state.classes, oIri, iri => ({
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

    //  Skip adding owl:NamedIndividual as a "type"
    if (oIri === OWL + 'NamedIndividual') {
      // We don't create or add this to types. Just ignore this axiom.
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
      // Add the class IRI as type (skip NamedIndividual by guard above)
      state.individuals[sIri].types.push(oIri);
    }
  };

  const schemaTypes = new Set([OWL + 'Class', RDFS + 'Class', OWL + 'ObjectProperty',
    OWL + 'DatatypeProperty', OWL + 'AnnotationProperty', OWL + 'NamedIndividual',
    RDFS + 'Datatype', OWL + 'Datatype']);
  const typeRows = store.match(null, type, null, null);
  for (const q of typeRows) {
    if (schemaTypes.has(q.object.value)) pushType(q.subject, q.object);
  }
  state.ontologyAnnotationBlankNodes = inferRdfSchema(store.match(null, null, null, null),
    (term, iri) => store.match(term, $rdf.sym(iri), null, null).map(q => q.object), state, pushType, $rdf.sym);
  for (const q of typeRows) {
    if (!schemaTypes.has(q.object.value) &&
        !(q.object.value.startsWith(OWL) && q.object.value.endsWith('Property'))) pushType(q.subject, q.object);
  }

  // Final cleanup: remove accidental `owl:NamedIndividual` types if any
  for (const ind of Object.values(state.individuals)) {
    ind.types = [...new Set(ind.types.filter(t => t !== OWL + 'NamedIndividual'))];
    for (const typeIri of ind.types) {
      const instances = state.classes[typeIri]?.instances;
      if (instances && !instances.includes(ind.iri)) instances.push(ind.iri);
    }
  }
  const rdfType = $rdf.sym(RDF + "type");
  const nonEntitySubjects = new Set(['Ontology','AllDisjointClasses'].flatMap(kind=>
    store.match(null,rdfType,$rdf.sym(OWL+kind),null).map(q=>termKey(q.subject))));
  const unsupportedGeneric = new Set(state.unsupportedGenericProperties);
  // Include subjects that are not schema entities
  for (const q of store.match(null, null, null, null)) {
	  const s = q.subject;
	  const o = q.object;

		  if (nonEntitySubjects.has(termKey(s))) continue;

	  if (s.termType === "NamedNode") {
		const sIri = s.value;
        if (unsupportedGeneric.has(sIri)) continue;

		// object might not be a NamedNode (Literal/BlankNode), so guard it
		const oIri = (o.termType === "NamedNode") ? o.value : null;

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

function routeTriplesRDFlib(store, state, prefixes = {}) {
  const qAll = store.match(null, null, null, null);

  const isDatatype = (iri) =>
    iri.startsWith(XSD) || iri === RDFS + 'Literal' || iri === RDF + 'langString' ||
    iri === RDF + 'PlainLiteral' || iri === OWL + 'real' || iri === OWL + 'rational';

   const ensureClass = (iri) => {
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
	  b.Qualifiers ||= [];
      return b;
    }
    return null;
  };
  
   const termKey = (t) =>
    (t && t.termType === 'BlankNode') ? ('_:' + t.value) : t?.value;

  const ontologySubjects = new Set(
    store.match(null, $rdf.sym(RDF + 'type'), $rdf.sym(OWL + 'Ontology'), null)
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
    const get = (term,predicate,namespace=OWL) => store.match(term,$rdf.sym(namespace+predicate),null,statement.graph);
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
    const hasType = kind => store.match(filler,$rdf.sym(RDF+'type'),$rdf.sym(kind),statement.graph).length;
    const isDataRange = filler && hasType(RDFS+'Datatype');
    if (candidate && candidate.row.predicate.value!==OWL+'onClass' && !hasType(OWL+'Class') &&
        property?.termType!=='BlankNode' && !state.objectProperties?.[property?.value]) {
      // Keep data enumerations on the existing data-range path.
      const lists = candidate.lists.map(head=>readBooleanOperands(store,head,statement.graph,true));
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
        const items = readBooleanOperands(store,head,statement.graph,true);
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
    const get = (term,predicate) => store.match(term,$rdf.sym(OWL+predicate),null,statement.graph);
    const heads = get(statement.subject,'members');
    const terms = heads.length===1 ? readBooleanOperands(store,heads[0].object,statement.graph,true) : [];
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
      const individuals = list.length===1 ? readBooleanOperands(store,list[0].object,statement.graph,true) : [];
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
    const get = predicate => store.match(node,$rdf.sym(OWL+predicate),null,null);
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


  for (const iri of [RDFS + 'label', RDFS + 'comment', RDFS + 'seeAlso', RDFS + 'isDefinedBy',
    OWL + 'versionInfo', OWL + 'versionIRI', OWL + 'priorVersion', OWL + 'backwardCompatibleWith',
    OWL + 'incompatibleWith', OWL + 'deprecated']) {
    state.isAnnotationProp.add(iri);
  }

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
        tgt.label = o.value;
        (tgt.labels ||= []).push({p: p.value, v: o.value, lang: o.language || null, dt: o.datatype?.value || null});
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
    if (p.value === RDF + 'type' && o.termType === 'BlankNode' && state.individuals[subjectKey]) {
      const man = serializeClassExpressionForUI(store, o, prefixes);
      const anonIri = man ? ensureAnonClassForExpr(o, man, true) : null;
      const get = (term,predicate,namespace=OWL) => store.match(term,$rdf.sym(namespace+predicate),null,q.graph);
      const {hasValueOrSelf,hasDataValue,inverseRestriction} = inspectClassExpression(o,get,true);
      if (anonIri && (hasValueOrSelf || inverseRestriction))
        Object.assign(state.classes[anonIri],{hasValueOrSelf,hasDataValue,inverseRestriction});
      (state.anonymousClassAssertions ||= []).push({
        iri:subjectKey,node:o.value,graph:q.graph.value,targetIri:anonIri,text:man,hasValueOrSelf,hasDataValue,inverseRestriction
      });
      if (anonIri) {
        const ind = state.individuals[subjectKey];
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
        ['someValuesFrom', 'allValuesFrom', 'onClass'].some(predicate => store.match(o, $rdf.sym(OWL + predicate), null, null)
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
		  keys: []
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
      if (pb) pb.superProperties.push(o.value);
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

      // Annotation property ranges are IRIs.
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
	  state.objectProperties[s.value].inverseOf.push(o.value);
	  state.objectProperties[o.value].inverseOf.push(s.value);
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
          const quads = store.match(rTerm, null, null, null);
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

      const predicates = o.value === OWL + 'AllDifferent' ? ['members', 'distinctMembers'] : ['members'];
      const seen = new Set();
      for (const head of predicates.flatMap(key =>
        store.match(s, $rdf.sym(OWL + key), null, null).map(row => row.object))) {
        const terms = parseRdfList(store, head);
        const iris = [];

        for (const t of terms) {
          if (o.value === OWL + 'AllDifferent' ? !individualTerm(t) : t.termType !== 'NamedNode') continue;
          iris.push(termKey(t));
          if (o.value === OWL + 'AllDifferent') ensureIndividual(termKey(t));
        }
        const signature = JSON.stringify([...new Set(iris)].sort());
        if (new Set(iris).size >= 2 && !seen.has(signature)) {
          seen.add(signature);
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

	  // Extract the parts from the same blank node
	  let src = store.match(s, $rdf.sym(OWL + 'sourceIndividual'), null, null)[0]?.object;
	  let ap  = store.match(s, $rdf.sym(OWL + 'assertionProperty'), null, null)[0]?.object;
	  let tgtI = store.match(s, $rdf.sym(OWL + 'targetIndividual'), null, null)[0]?.object;
	  const tgtV = store.match(s, $rdf.sym(OWL + 'targetValue'), null, null)[0]?.object;

	  if (ap?.termType === 'BlankNode' && individualTerm(src) && individualTerm(tgtI)) {
        ap = store.match(ap,$rdf.sym(OWL+'inverseOf'),null,null)[0]?.object;
        [src,tgtI] = [tgtI,src];
      }

	  if (individualTerm(src) && ap?.termType === 'NamedNode') {
		const srcIri = termKey(src);
		const apIri  = ap.value;
		const ind = ensureIndividual(srcIri);

		if (individualTerm(tgtI)) {
          const target = termKey(tgtI);
          ensureIndividual(target);
		  ind.objFacts.push({ p: apIri, object: target, negative: true });
		} else if (tgtV?.termType === 'Literal') {
		  // Negative DATA property assertion: ¬ ap(src, "lit")
		  ind.dataFacts.push({
			p: apIri,
			value: tgtV.value,
			lang: tgtV.language || null,
			dt: tgtV.datatype?.value || null,
			negative: true
		  });
		}
	  }
	  continue;
	}

	// Built-in annotation property IRIs (in addition to declared ones)
	const builtInAnnProps = [
	  RDFS + 'comment', RDFS + 'seeAlso', RDFS + 'isDefinedBy',
	  OWL  + 'versionInfo', OWL + 'versionIRI', OWL + 'priorVersion',
	  OWL  + 'backwardCompatibleWith', OWL + 'incompatibleWith', OWL + 'deprecated'
	];
	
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
	  state.individuals[subjectKey]
	) {
	  if (ontologySubjects.has(termKey(s))) {
		continue;
	  }

	  const structuralPredsForFacts = new Set([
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
		OWL  + 'unionOf',
		OWL  + 'intersectionOf',
		OWL  + 'complementOf',
		OWL  + 'oneOf'
	  ]);

	  const isKnownAnn =
		state.isAnnotationProp.has(p.value) || builtInAnnProps.includes(p.value);

	  if (!isKnownAnn && !structuralPredsForFacts.has(p.value)) {
		const ind = ensureIndividual(subjectKey);

		// Data property assertion
		if (o.termType === 'Literal') {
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
	}
	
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

    // Individual facts
    // if (state.individuals[s.value]) {
      // if (o.termType === 'Literal') {
        // state.individuals[s.value].dataFacts.push({ p: p.value, value: o.value, lang: o.language, dt: o.datatype?.value });
      // } else if (o.termType === 'NamedNode') {
        // state.individuals[s.value].objFacts.push({ p: p.value, object: o.value });
      // }
      // continue;
    // }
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
    const ranges = store.match($rdf.sym(prop.iri),$rdf.sym(RDFS+'range'),null,null).map(row=>row.object);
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

function getDatatypeLocalName2(iri) {
  if (!iri || typeof iri !== 'string') return null;
  if (iri.startsWith(XSD)) return iri.slice(XSD.length);
  if (iri.startsWith(RDFS)) return iri.slice(RDFS.length);
  if (iri.startsWith(RDF)) return iri.slice(RDF.length);
  if (iri.startsWith(OWL)) return iri.slice(OWL.length);
  return null;
}

function formatCardinalityRange({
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
}

function extendWithQualifierAnnotationsRDFlib(store, structure, prefixes = {}) {
  const QUALIFIER_IRI =
    structure.qualifierAnnotationProperty ||
    'http://lumii.lv/2011/1.0/extended#qualifier';

  const annotatedPropertyPred = $rdf.sym(OWL + 'annotatedProperty');
  const annotatedSourcePred = $rdf.sym(OWL + 'annotatedSource');
  const annotatedTargetPred = $rdf.sym(OWL + 'annotatedTarget');
  const rdfTypePred = $rdf.sym(RDF + 'type');
  const owlAxiomNode = $rdf.sym(OWL + 'Axiom');
  const qualifierPred = $rdf.sym(QUALIFIER_IRI);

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
  for (const st of store.match(null, qualifierPred, null, null)) {
    const s = st.subject;
    const o = st.object;

    if (s.termType !== 'NamedNode' || o.termType !== 'NamedNode') continue;

    const propertyBucket = getPropertyBucket(s.value);
    if (!propertyBucket) continue;

    getOrCreateQualifier(propertyBucket, o.value);
  }

  // annotated assertions:
  // [] a owl:Axiom ;
  //    owl:annotatedSource :p ;
  //    owl:annotatedProperty ex:qualifier ;
  //    owl:annotatedTarget :dateFrom ;
  //    rdfs:range xsd:dateTime ;
  //    owl:maxCardinality 1 .
  for (const axiomSt of store.match(null, rdfTypePred, owlAxiomNode, null)) {
    const axiomNode = axiomSt.subject;

    const annotatedProperty =
      store.match(axiomNode, annotatedPropertyPred, null, null)[0]?.object;
    if (annotatedProperty?.termType !== 'NamedNode') continue;
    if (annotatedProperty.value !== QUALIFIER_IRI) continue;

    const annotatedSource =
      store.match(axiomNode, annotatedSourcePred, null, null)[0]?.object;
    const annotatedTarget =
      store.match(axiomNode, annotatedTargetPred, null, null)[0]?.object;

    if (annotatedSource?.termType !== 'NamedNode') continue;
    if (annotatedTarget?.termType !== 'NamedNode') continue;

    const propertyBucket = getPropertyBucket(annotatedSource.value);
    if (!propertyBucket) continue;

    const qualifier = getOrCreateQualifier(propertyBucket, annotatedTarget.value);

    const rangeObj =
      store.match(axiomNode, $rdf.sym(RDFS + 'range'), null, null)[0]?.object;
    if (rangeObj?.termType === 'NamedNode') {
      qualifier.Type =
        getDatatypeLocalName2(rangeObj.value) ||
        iriToPrefixed(rangeObj.value, prefixes);
    }

    const litToInt = (predicateIri) => {
      const lit = store.match(axiomNode, $rdf.sym(predicateIri), null, null)[0]?.object;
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

function extendWithAnnotationsRDFlib(store, structure) {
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
  const ontologyQuads = store.match(null, $rdf.sym(RDF + 'type'), $rdf.sym(OWL + 'Ontology'), null);
  if (ontologyQuads.length > 0) {
    const ontologyNode = ontologyQuads[0].subject;
    // Initialize ontology entry in the structure
    structure.ontology = {
      iri: ontologyNode.termType === 'NamedNode' ? ontologyNode.value : null,
      annotations: []
    };
    // Traverse all triples with the ontology as subject
    for (const { predicate: p, object: o } of store.match(ontologyNode, null, null, null)) {
      if (p.value === RDF + 'type' || p.value === OWL + 'imports') continue;
      if (p.value === RDFS + 'label' && o.termType === 'Literal') {
        (structure.ontology.labels ||= []).push({
          p: RDFS + 'label', v:o.value, lang:o.language || null, dt:o.datatype?.value || null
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
        ? (iri.startsWith('_:') ? $rdf.blankNode(iri.slice(2)) : $rdf.blankNode(iri))
        : $rdf.sym(iri);
      // Get all triples for this subject
      for (const { predicate: p, object: o } of store.match(subjectTerm, null, null, null)) {
        if (p.value === RDFS + 'label') continue;             // skip labels (already handled)
        if (structuralPreds.has(p.value)) continue;
        if (!structure.isAnnotationProp.has(p.value) &&
            (structure.isObjectProp.has(p.value) || structure.isDataProp.has(p.value))) continue;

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
        if (cat === 'objectProperties' && entity.annotations.some(annotation =>
          annotation.p === p.value && annotation.v === o.value &&
          (annotation.lang || '') === (o.language || '') &&
          (annotation.dt || '') === (o.datatype?.value || ''))) continue;
        // Add the annotation assertion to the entity
        addAnnotation(entity, p.value, o);
      }
    }
  }

  return structure;
}

// ---- helper functions (datatype & class expression serialization, RDF lists, etc.) ----
function parseRdfList(store, head) {
  // rdflib.js often parses Turtle lists `( ... )` as a Collection with `.elements`
  if (head && head.termType === 'Collection') {
    return head.elements || [];
  }

  const RDF_FIRST = $rdf.sym(RDF + 'first');
  const RDF_REST  = $rdf.sym(RDF + 'rest');
  const RDF_NIL   = $rdf.sym(RDF + 'nil');

  const out = [];
  let cur = head;

  if (!cur) return [];

  // If it's not a BlankNode, treat as single-item "list"
  if (cur.termType !== 'BlankNode') return [cur];

  const seen = new Set();

  while (cur && cur.termType === 'BlankNode' && !seen.has(cur.value)) {
    seen.add(cur.value);

    const first = store.match(cur, RDF_FIRST, null, null)[0]?.object;
    if (!first) break;
    out.push(first);

    const rest = store.match(cur, RDF_REST, null, null)[0]?.object;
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
  const get = predicate => store.match(term,$rdf.sym(OWL+predicate),null,null);
  const constructors = ['intersectionOf','unionOf','datatypeComplementOf','oneOf','onDatatype']
    .flatMap(get);
  const restrictionLists = get('withRestrictions');
  if (constructors.length!==1) return invalid;
  const {predicate,object} = constructors[0];
  const operator = predicate.value.slice(OWL.length);
  if (operator==='onDatatype') {
    if (object.termType!=='NamedNode' || restrictionLists.length!==1) return invalid;
    const entries = readBooleanOperands(store,restrictionLists[0].object);
    const facets = entries.map(item=>{
      if (item.termType!=='BlankNode') return null;
      const statements = store.match(item,null,null,null);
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
  const items = readBooleanOperands(store,object);
  if (operator==='oneOf') {
    const literals = items.map(item=>dataRangeLiteral(item,prefixes));
    if (!literals.length || literals.some(value=>!value)) return invalid;
    return {text:`{ ${literals.join(', ')} }`,needsParens:true};
  }
  const parts = items.map(childText);
  if (parts.length<2 || parts.some(item=>!item)) return invalid;
  return {text:parts.join(operator==='intersectionOf' ? ' and ' : ' or '),needsParens:true};
}







// ----------------------------------------------------------
// =========================
// RDFlib.js versions of Manchester datatype + class-expression serializers
// Based on import_OWLGrEd.js logic, replacing store.getQuads(...) with store.match(...)
// =========================

// RDFlib helpers (no N3 adapters; just rdflib idioms)
function _sym($rdf, iri) { return $rdf.sym(iri); }
function _match(store, s, p, o) { return store.match(s || null, p || null, o || null, null); }
function _firstObj(store, s, p) {
  const st = _match(store, s, p, null);
  return st && st.length ? st[0].object : null;
}

// -------------------------
// Read an RDF list (rdf:first/rest ... rdf:nil) into an array of terms (RDFlib)
// (N3 original: parseRdfList) :contentReference[oaicite:2]{index=2}
// -------------------------
function parseRdfListRDFlib(store, head, $rdf, RDF) {
    // Turtle (...) often becomes a Collection in rdflib
  if (head && head.termType === "Collection") {
    return head.elements || [];
  }

  const RDF_FIRST = $rdf.sym(RDF + "first");
  const RDF_REST  = $rdf.sym(RDF + "rest");
  const RDF_NIL   = $rdf.sym(RDF + "nil");

  const out = [];
  let cur = head;

  if (!cur) return [];
  if (cur.termType !== "BlankNode") return [cur];

  const seen = new Set();
  while (cur && cur.termType === "BlankNode" && !seen.has(cur.value)) {
    seen.add(cur.value);

    const firstSt = store.match(cur, RDF_FIRST, null, null);
    if (!firstSt.length) break;
    out.push(firstSt[0].object);

    const restSt = store.match(cur, RDF_REST, null, null);
    if (!restSt.length) break;

    const rest = restSt[0].object;
    if (rest.termType === "NamedNode" && rest.value === RDF_NIL.value) break;
    cur = rest;
  }
  return out;
}

// -------------------------
// Datatype (data range) expression import helpers (RDFlib)
// Matches your N3 block: XSD_FACET_TO_MANCHESTER + literalToManchester + serializeDataRange + serializeDataRangeForUI 
// -------------------------

function escapeQuotedString_RDFlib(s) {
  return String(s).replace(/\\/g, "\\\\").replace(/"/g, '\\"');
}

function datatypeIriToManchester_RDFlib(iri, prefixes = {}, getDatatypeLocalName, iriToPrefixed) {
  if (!iri) return null;
  const builtIn = getDatatypeLocalName(iri);
  if (builtIn) return builtIn;
  return iriToPrefixed(iri, prefixes);
}

function literalToManchester_RDFlib(lit, prefixes = {}, XSD, RDF, getDatatypeLocalName, iriToPrefixed) {
  if (!lit) return null;

  // RDFlib term types: NamedNode | BlankNode | Literal
  if (lit.termType !== "Literal") {
    if (lit.termType === "NamedNode") return iriToPrefixed(lit.value, prefixes);
    return null;
  }

  const dtIri = lit.datatype && lit.datatype.value ? lit.datatype.value : null;
  const lang = lit.language || "";

  if (lang) {
    return `"${escapeQuotedString_RDFlib(lit.value)}"@${lang}`;
  }

  if (!dtIri || dtIri === XSD + "string" || dtIri === RDF + "langString") {
    return `"${escapeQuotedString_RDFlib(lit.value)}"`;
  }

  const v = String(lit.value).trim();
  if (/^[+-]?\d+$/.test(v) || /^[+-]?\d+\.\d+$/.test(v) || /^[+-]?(?:\d+\.)?\d+[eE][+-]?\d+(?:[fF])?$/.test(v)) {
    return v;
  }

  const dtName = datatypeIriToManchester_RDFlib(dtIri, prefixes, getDatatypeLocalName, iriToPrefixed);
  return `"${escapeQuotedString_RDFlib(lit.value)}"^^${dtName}`;
}

// Map XSD facets (same as N3) :contentReference[oaicite:4]{index=4}
function XSD_FACET_TO_MANCHESTER_RDFlib(XSD, RDF) {
  return {
    [XSD + "minExclusive"]: ">",
    [XSD + "minInclusive"]: ">=",
    [XSD + "maxExclusive"]: "<",
    [XSD + "maxInclusive"]: "<=",
    [XSD + "length"]: "length",
    [XSD + "maxLength"]: "maxLength",
    [XSD + "minLength"]: "minLength",
    [XSD + "pattern"]: "pattern",
    [RDF + "langRange"]: "langPattern",
  };
}

// Serialize an OWL2 datatype expression node to Manchester datatype expression (RDFlib)
// Returns { text, needsParens } 
function serializeDataRange_RDFlib(
  store,
  term,
  prefixes,
  visited,
  $rdf,
  RDF,
  OWL,
  XSD,
  getDatatypeLocalName,
  iriToPrefixed
) {
  if (!term) return { text: null, needsParens: false };

  if (term.termType === "NamedNode") {
    return { text: datatypeIriToManchester_RDFlib(term.value, prefixes, getDatatypeLocalName, iriToPrefixed), needsParens: false };
  }

  if (term.termType === "Literal") {
    return { text: literalToManchester_RDFlib(term, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed), needsParens: false };
  }

  if (term.termType !== "BlankNode") return { text: null, needsParens: false };

  if (visited.has(term.value)) return { text: null, needsParens: false };
  visited.add(term.value);

  const get1 = (pIri) => _firstObj(store, term, _sym($rdf, pIri));

  // intersectionOf / unionOf
  const inter = get1(OWL + "intersectionOf");
  if (inter) {
    const items = parseRdfListRDFlib(store, inter, $rdf, RDF);
    const parts = items.map(t => serializeDataRange_RDFlib(store, t, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed).text).filter(Boolean);
    return { text: parts.join(" and "), needsParens: true };
  }

  const uni = get1(OWL + "unionOf");
  if (uni) {
    const items = parseRdfListRDFlib(store, uni, $rdf, RDF);
    const parts = items.map(t => serializeDataRange_RDFlib(store, t, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed).text).filter(Boolean);
    return { text: parts.join(" or "), needsParens: true };
  }

  // datatypeComplementOf
  const comp = get1(OWL + "datatypeComplementOf");
  if (comp) {
    const inner = serializeDataRange_RDFlib(store, comp, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed);
    const innerTxt = inner.text ? (inner.needsParens ? `(${inner.text})` : inner.text) : null;
    return { text: innerTxt ? `not ${innerTxt}` : null, needsParens: true };
  }

  // oneOf (datatype enumeration)
  const oneOf = get1(OWL + "oneOf");
  if (oneOf) {
    const items = parseRdfListRDFlib(store, oneOf, $rdf, RDF);
    const parts = items
      .map(t => literalToManchester_RDFlib(t, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed))
      .filter(Boolean);
    return { text: `{ ${parts.join(", ")} }`, needsParens: true };
  }

  // onDatatype + withRestrictions
  const onDt = get1(OWL + "onDatatype");
  const withR = get1(OWL + "withRestrictions");
  if (onDt && onDt.termType === "NamedNode") {
    const base = datatypeIriToManchester_RDFlib(onDt.value, prefixes, getDatatypeLocalName, iriToPrefixed);
    if (withR) {
      const restrItems = parseRdfListRDFlib(store, withR, $rdf, RDF);
      const parts = [];
      const facetMap = XSD_FACET_TO_MANCHESTER_RDFlib(XSD, RDF);

      for (const rTerm of restrItems) {
        if (!rTerm || rTerm.termType !== "BlankNode") continue;

        let facetPred = null;
        let facetObj = null;

        const qs = _match(store, rTerm, null, null);
        for (const st of qs) {
          const mp = facetMap[st.predicate.value];
          if (mp) {
            facetPred = mp;
            facetObj = st.object;
            break;
          }
        }
        if (!facetPred || !facetObj) continue;

        const vTxt =
          facetObj.termType === "Literal"
            ? literalToManchester_RDFlib(facetObj, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed)
            : facetObj.termType === "NamedNode"
              ? iriToPrefixed(facetObj.value, prefixes)
              : null;

        if (vTxt) parts.push(`${facetPred} ${vTxt}`);
      }

      if (parts.length > 0) {
        return { text: `${base}[${parts.join(", ")}]`, needsParens: true };
      }
    }
    return { text: base, needsParens: true };
  }

  return { text: null, needsParens: false };
}


// -------------------------
// Class expression import helpers (Manchester) (RDFlib)
// Mirrors your N3 serializeClassExpressionForUI + dependencies after datatype block 
// -------------------------

function termLooksLikeDatatypeIri_RDFlib(iri, RDF, RDFS, OWL, XSD, getDatatypeLocalName) {
  if (!iri) return false;
  return (
    iri.startsWith(XSD) ||
    iri === RDFS + "Literal" ||
    iri === RDF + "langString" ||
    iri === RDF + "PlainLiteral" ||
    iri === OWL + "real" ||
    iri === OWL + "rational" ||
    !!getDatatypeLocalName(iri)
  );
}

function serializeSomePrimary_RDFlib(
  store,
  term,
  prefixes,
  visited,
  $rdf,
  RDF,
  RDFS,
  OWL,
  XSD,
  getDatatypeLocalName,
  iriToPrefixed,
  formatDatatypeForUI
) {
  if (!term) return null;

  if (term.termType === "NamedNode") {
    return termLooksLikeDatatypeIri_RDFlib(term.value, RDF, RDFS, OWL, XSD, getDatatypeLocalName)
      ? formatDatatypeForUI(term.value, { prefixes }) // or pass ontology object if you have it
      : iriToPrefixed(term.value, prefixes);
  }

  if (term.termType === "Literal") {
    return literalToManchester_RDFlib(term, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed);
  }

  if (term.termType !== "BlankNode") return null;

  // If blank node is a datatype expression, serialize as datatype range
  const dtTxt = serializeDataRange_RDFlib(store, term, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed);
  if (dtTxt && dtTxt.text) return dtTxt.needsParens ? `(${dtTxt.text})` : dtTxt.text;

  // Else treat as class expression
  const ce = serializeClassExpression_RDFlib(store, term, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI, RDFS);
  if (ce && ce.text) return ce.needsParens ? `(${ce.text})` : ce.text;

  return null;
}

function serializeRestriction_RDFlib(
  store,
  bn,
  prefixes,
  visited,
  $rdf,
  RDF,
  RDFS,
  OWL,
  XSD,
  getDatatypeLocalName,
  iriToPrefixed,
  formatDatatypeForUI
) {
  // Must be owl:Restriction
  const isRestr = _match(store, bn, _sym($rdf, RDF + "type"), _sym($rdf, OWL + "Restriction")).length > 0;
  if (!isRestr) return null;

  // onProperty, incl inverse form
  let onProp = _firstObj(store, bn, _sym($rdf, OWL + "onProperty"));
  let inverse = false;
  let propTxt = null;

  if (onProp) {
    if (onProp.termType === "NamedNode") {
      propTxt = iriToPrefixed(onProp.value, prefixes);
    } else if (onProp.termType === "BlankNode") {
      const inv = _firstObj(store, onProp, _sym($rdf, OWL + "inverseOf"));
      if (inv && inv.termType === "NamedNode") {
        inverse = true;
        propTxt = `inverse (${iriToPrefixed(inv.value, prefixes)})`;
      }
    }
  }

  if (!propTxt) return null;

  // some / only
  const some = _firstObj(store, bn, _sym($rdf, OWL + "someValuesFrom"));
  if (some) {
    const filler = serializeSomePrimary_RDFlib(store, some, prefixes, visited, $rdf, RDF, RDFS, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI);
    return filler ? { text: `${propTxt} some ${filler}`, needsParens: true } : null;
  }

  const all = _firstObj(store, bn, _sym($rdf, OWL + "allValuesFrom"));
  if (all) {
    const filler = serializeSomePrimary_RDFlib(store, all, prefixes, visited, $rdf, RDF, RDFS, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI);
    return filler ? { text: `${propTxt} only ${filler}`, needsParens: true } : null;
  }

  // value
  const hv = _firstObj(store, bn, _sym($rdf, OWL + "hasValue"));
  if (hv) {
    const vTxt =
      hv.termType === "NamedNode"
        ? iriToPrefixed(hv.value, prefixes)
        : hv.termType === "Literal"
          ? literalToManchester_RDFlib(hv, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed)
          : null;
    return vTxt ? { text: `${propTxt} value ${vTxt}`, needsParens: true } : null;
  }

  // Self
  const hasSelf = _firstObj(store, bn, _sym($rdf, OWL + "hasSelf"));
  if (hasSelf && hasSelf.termType === "Literal" && String(hasSelf.value) === "true") {
    return { text: `${propTxt} Self`, needsParens: true };
  }

  // Cardinalities (min/max/exactly, qualified/unqualified)
  const litNum = (t) => (t && t.termType === "Literal" ? Number(t.value) : null);

  const card = litNum(_firstObj(store, bn, _sym($rdf, OWL + "cardinality")));
  const minC = litNum(_firstObj(store, bn, _sym($rdf, OWL + "minCardinality")));
  const maxC = litNum(_firstObj(store, bn, _sym($rdf, OWL + "maxCardinality")));

  const qCard = litNum(_firstObj(store, bn, _sym($rdf, OWL + "qualifiedCardinality")));
  const qMin  = litNum(_firstObj(store, bn, _sym($rdf, OWL + "minQualifiedCardinality")));
  const qMax  = litNum(_firstObj(store, bn, _sym($rdf, OWL + "maxQualifiedCardinality")));

  const onClass = _firstObj(store, bn, _sym($rdf, OWL + "onClass"));
  const onDR    = _firstObj(store, bn, _sym($rdf, OWL + "onDataRange"));

  const qualFiller = onClass || onDR;
  const qualTxt = qualFiller
    ? serializeSomePrimary_RDFlib(store, qualFiller, prefixes, visited, $rdf, RDF, RDFS, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI)
    : null;

  const mk = (kw, n, filler) => filler ? `${propTxt} ${kw} ${n} ${filler}` : `${propTxt} ${kw} ${n}`;

  if (qCard !== null) return { text: mk("exactly", qCard, qualTxt), needsParens: true };
  if (qMin  !== null) return { text: mk("min",     qMin,  qualTxt), needsParens: true };
  if (qMax  !== null) return { text: mk("max",     qMax,  qualTxt), needsParens: true };

  if (card !== null) return { text: mk("exactly", card, null), needsParens: true };
  if (minC !== null) return { text: mk("min",     minC, null), needsParens: true };
  if (maxC !== null) return { text: mk("max",     maxC, null), needsParens: true };

  return null;
}

function serializeClassExpression_RDFlib(
  store,
  term,
  prefixes,
  visited,
  $rdf,
  RDF,
  OWL,
  XSD,
  getDatatypeLocalName,
  iriToPrefixed,
  formatDatatypeForUI,
  RDFS
) {
  if (!term) return { text: null, needsParens: false };

  if (term.termType === "NamedNode") {
    return { text: iriToPrefixed(term.value, prefixes), needsParens: false };
  }

  if (term.termType === "Literal") {
    return {
      text: literalToManchester_RDFlib(term, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed),
      needsParens: false
    };
  }

  if (term.termType !== "BlankNode") return { text: null, needsParens: false };

  if (visited.has(term.value)) return { text: null, needsParens: false };
  visited.add(term.value);

  // Restriction?
  const r = serializeRestriction_RDFlib(store, term, prefixes, visited, $rdf, RDF, RDFS, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI);
  if (r && r.text) return r;

  // complementOf
  const comp = _firstObj(store, term, _sym($rdf, OWL + "complementOf"));
  if (comp) {
    const inner = serializeClassExpression_RDFlib(store, comp, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI, RDFS);
    const innerTxt = inner.text ? (inner.needsParens ? `(${inner.text})` : inner.text) : null;
    return { text: innerTxt ? `not ${innerTxt}` : null, needsParens: true };
  }

  // intersectionOf / unionOf
  const inter = _firstObj(store, term, _sym($rdf, OWL + "intersectionOf"));
  if (inter) {
    const items = parseRdfListRDFlib(store, inter, $rdf, RDF);
    const parts = items.map(t => {
      const rr = serializeClassExpression_RDFlib(store, t, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI, RDFS);
      return rr.text ? (rr.needsParens ? `(${rr.text})` : rr.text) : null;
    }).filter(Boolean);
    return { text: parts.join(" and "), needsParens: true };
  }

  const uni = _firstObj(store, term, _sym($rdf, OWL + "unionOf"));
  if (uni) {
    const items = parseRdfListRDFlib(store, uni, $rdf, RDF);
    const parts = items.map(t => {
      const rr = serializeClassExpression_RDFlib(store, t, prefixes, visited, $rdf, RDF, OWL, XSD, getDatatypeLocalName, iriToPrefixed, formatDatatypeForUI, RDFS);
      return rr.text ? (rr.needsParens ? `(${rr.text})` : rr.text) : null;
    }).filter(Boolean);
    return { text: parts.join(" or "), needsParens: true };
  }

  // oneOf (class enumeration)
  const oneOf = _firstObj(store, term, _sym($rdf, OWL + "oneOf"));
  if (oneOf) {
    const items = parseRdfListRDFlib(store, oneOf, $rdf, RDF);
    const parts = items.map(t => {
      if (t.termType === "NamedNode") return iriToPrefixed(t.value, prefixes);
      if (t.termType === "Literal") return literalToManchester_RDFlib(t, prefixes, XSD, RDF, getDatatypeLocalName, iriToPrefixed);
      return null;
    }).filter(Boolean);
    return { text: `{ ${parts.join(", ")} }`, needsParens: true };
  }

  return { text: null, needsParens: false };
}

// ----------------------------------------------------------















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
    store.match(term,$rdf.sym(OWL+predicate),null,null).length);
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

function readBooleanOperands(store, head, graph = null, allowNamedCells = false) {
  const items = [], visited = new Set();
  let node = head;
  while (node?.termType === 'BlankNode' || allowNamedCells && node?.termType==='NamedNode' &&
      node.value!==RDF+'nil') {
    const id = node.termType+':'+node.value;
    if (visited.has(id)) return [];
    visited.add(id);
    const [first, rest] = ['first', 'rest'].map(predicate =>
      store.match(node, $rdf.sym(RDF + predicate), null, graph));
    if (first.length !== 1 || rest.length !== 1) return [];
    items.push(first[0].object);
    node = rest[0].object;
  }
  if (node?.termType==='Collection') return [...items,...(node.elements ?? [])];
  return node?.termType === 'NamedNode' && node.value === RDF + 'nil' ? items : [];
}

function serializeRestrictionManchester(store, bn, prefixes = {}, visited = new Set(), dataProperty = false, enumerationFiller = null) {
  const get = predicate => store.match(bn,$rdf.sym(OWL+predicate),null,null);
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
    const inverseRows = store.match(onProp, $rdf.sym(OWL + 'inverseOf'), null, null);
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
  const some = store.match(bn, $rdf.sym(OWL + 'someValuesFrom'), null, null)[0]?.object || null;
  const all  = store.match(bn, $rdf.sym(OWL + 'allValuesFrom'), null, null)[0]?.object || null;
  const hv   = store.match(bn, $rdf.sym(OWL + 'hasValue'), null, null)[0]?.object || null;
  const hs   = store.match(bn, $rdf.sym(OWL + 'hasSelf'), null, null)[0]?.object || null;

  // Cardinalities
  const minCard  = store.match(bn, $rdf.sym(OWL + 'minCardinality'), null, null)[0]?.object || null;
  const maxCard  = store.match(bn, $rdf.sym(OWL + 'maxCardinality'), null, null)[0]?.object || null;
  const card     = store.match(bn, $rdf.sym(OWL + 'cardinality'), null, null)[0]?.object || null;
  const qMinCard = store.match(bn, $rdf.sym(OWL + 'minQualifiedCardinality'), null, null)[0]?.object || null;
  const qMaxCard = store.match(bn, $rdf.sym(OWL + 'maxQualifiedCardinality'), null, null)[0]?.object || null;
  const qCard    = store.match(bn, $rdf.sym(OWL + 'qualifiedCardinality'), null, null)[0]?.object || null;

  const onClass     = store.match(bn, $rdf.sym(OWL + 'onClass'), null, null)[0]?.object || null;
  const onDataRange = store.match(bn, $rdf.sym(OWL + 'onDataRange'), null, null)[0]?.object || null;

  if ((onClass || onDataRange) && (some || all || hv || hs) || dataProperty && onClass) return null;

  const cardinality = lit => lit?.termType==='Literal' && /^\+?[0-9]+$/.test(lit.value)
    ? lit.value.replace(/^\+/,'').replace(/^0+(?=[0-9])/,'') : null;

  const declared = kind => store.match($rdf.sym(propIri),$rdf.sym(RDF+'type'),$rdf.sym(OWL+kind),null).length > 0;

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
      store.match(term,$rdf.sym(OWL+predicate),null,null)).length!==1)
      return {text:null,needsParens:false};
    // If this looks like a Restriction, serialize it
    const hasOnProp = store.match(term, $rdf.sym(OWL + 'onProperty'), null, null).length > 0;
    if (hasOnProp) {
      const rTxt = serializeRestrictionManchester(store, term, prefixes, visited, false, enumerationFiller);
      return { text: rTxt, needsParens: true };
    }
    if (enumerationFiller) return {text:null,needsParens:false};

    // complementOf
    const comp = store.match(term, $rdf.sym(OWL + 'complementOf'), null, null)[0]?.object || null;
    if (comp) {
      const inner = serializeClassExpression(store, comp, prefixes, visited);
      const innerTxt = inner.text ? (inner.needsParens ? `(${inner.text})` : inner.text) : null;
      return { text: innerTxt ? `not ${innerTxt}` : null, needsParens: true };
    }

    // intersectionOf / unionOf
    const inter = store.match(term,$rdf.sym(OWL+'intersectionOf'),null,null)[0];
    if (inter) {
      const items = readBooleanOperands(store,inter.object,inter.graph,true);
      const parts = items.map(t => {
        const r = serializeClassExpression(store, t, prefixes, visited);
        return r.text ? (r.needsParens ? `(${r.text})` : r.text) : null;
      });
      return { text: parts.length >= 2 && parts.every(Boolean) ? parts.join(' and ') : null,
        needsParens: true };
    }

    const uni = store.match(term,$rdf.sym(OWL+'unionOf'),null,null)[0];
    if (uni) {
      const items = readBooleanOperands(store,uni.object,uni.graph,true);
      const parts = items.map(t => {
        const r = serializeClassExpression(store, t, prefixes, visited);
        return r.text ? (r.needsParens ? `(${r.text})` : r.text) : null;
      });
      return { text: parts.length >= 2 && parts.every(Boolean) ? parts.join(' or ') : null,
        needsParens: true };
    }

    // oneOf (class enumeration)
    const enumeration = store.match(term,$rdf.sym(OWL+'oneOf'),null,null)[0];
    if (enumeration) {
      const items = readBooleanOperands(store,enumeration.object,enumeration.graph,true);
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
    const inv = store.match(term, $rdf.sym(OWL + 'inverseOf'), null, null)[0]?.object;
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
    const inv = store.match(term, $rdf.sym(OWL + 'inverseOf'), null, null)[0]?.object;
    if (inv && inv.termType === 'NamedNode') {
      return { iri: inv.value, inverse: true };
    }
  }
  // unsupported form (e.g., nested expressions) — skip
  return null;
}

function getComplementTargetIri(store, bn) {
  if (!bn || bn.termType !== 'BlankNode') return null;

  const statements = store.match(bn, null, null, null);
  const targets = statements.filter(quad => quad.predicate.value === OWL + 'complementOf');
  const otherConstructors = ['intersectionOf', 'unionOf', 'oneOf', 'onProperty', 'onDatatype',
    'datatypeComplementOf'];
  if (targets.length !== 1 || targets[0].object.termType !== 'NamedNode' ||
      statements.some(quad => otherConstructors.some(name => quad.predicate.value === OWL + name)))
    return null;
  return targets[0].object.value;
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

