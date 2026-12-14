import { DataFactory } from 'n3';

const { namedNode, blankNode, literal, quad } = DataFactory;
const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL = 'http://www.w3.org/2002/07/owl#';
const XSD = 'http://www.w3.org/2001/XMLSchema#';

export const OWLGRED_EXT = 'http://lumii.lv/2011/1.0/extended#';
export const qualifier = namedNode(OWLGRED_EXT + 'qualifier');
export const reifies = namedNode(RDF + 'reifies');
const oldMetadata = 'http://owlgred.lumii.lv/web/2026#allowsMetadata';
const rdfType = namedNode(RDF + 'type');
const owlAxiom = namedNode(OWL + 'Axiom');
const range = namedNode(RDFS + 'range');
const onProperty = namedNode(OWL + 'onProperty');
const thing = namedNode(OWL + 'Thing');
const bounds = ['cardinality', 'minCardinality', 'maxCardinality'];

function metadataPredicates(prefixes = {}) {
  const base = prefixes[''] || prefixes[':'];
  return new Set([qualifier.value, oldMetadata, ...(base ? [base + 'allowsMetadata'] : [])]);
}

export function reifiedStatements(store, prefixes) {
  const schemaPredicates = metadataPredicates(prefixes);
  return store.getQuads(null, reifies, null, null)
    .filter(link => link.object.termType === 'Quad')
    .map(link => {
      const annotations = store.getQuads(link.subject, null, null, link.graph)
        .filter(row => !row.predicate.equals(reifies));
      return {
        link,
        statement: link.object,
        annotations,
        schema: annotations.filter(row => schemaPredicates.has(row.predicate.value))
      };
    });
}

export function propertyCardinality(store, property, graph) {
  const result = {};
  for (const row of store.getQuads(null, onProperty, property, graph)) {
    if (!store.countQuads(thing, namedNode(RDFS + 'subClassOf'), row.subject, graph)) continue;
    if (!store.countQuads(row.subject, rdfType, namedNode(OWL + 'Restriction'), graph)) continue;
    for (const key of bounds) {
      const bound = store.getObjects(row.subject, namedNode(OWL + key), graph)[0];
      if (bound) result[key] = bound;
    }
  }
  if (!result.maxCardinality &&
      store.countQuads(property, rdfType, namedNode(OWL + 'FunctionalProperty'), graph)) {
    result.maxCardinality = literal('1', namedNode(XSD + 'nonNegativeInteger'));
  }
  return result;
}

export function legacyAxiomStatements(store) {
  return store.getQuads(null, rdfType, owlAxiom, null).flatMap(({subject, graph}) => {
    const one = local => store.getObjects(subject, namedNode(OWL + local), graph)[0];
    const s = one('annotatedSource');
    const p = one('annotatedProperty');
    const o = one('annotatedTarget');
    if (!s || p?.termType !== 'NamedNode' || !o) return [];
    const structural = [rdfType.value, ...['annotatedSource', 'annotatedProperty', 'annotatedTarget']
      .map(local => OWL + local)];
    const rows = store.getQuads(subject, null, null, graph);
    const annotations = rows.filter(row => !structural.includes(row.predicate.value));
    return [{subject, graph, statement: quad(s, p, o), rows, annotations}];
  });
}

export function isPropertyAssertion(store, statement, graph) {
  const { subject, predicate, object } = statement;
  if (!['NamedNode', 'BlankNode'].includes(subject.termType) ||
      !['NamedNode', 'BlankNode', 'Literal'].includes(object.termType)) return false;
  if (predicate.value.startsWith(RDF) || predicate.value.startsWith(RDFS) ||
      predicate.value.startsWith(OWL)) return false;
  if (store.countQuads(predicate, rdfType, namedNode(OWL + 'AnnotationProperty'), null)) return false;
  return store.countQuads(subject, predicate, object, graph) > 0;
}

function addReification(store, statement, graph, annotations) {
  const node = store.createBlankNode();
  store.addQuad(node, reifies, statement, graph);
  for (const [p, o] of annotations) store.addQuad(node, p, o, graph);
}

export function addSchemaQualifiers(store, pattern, qualifiers, graph) {
  const annotations = [];
  store.addQuad(qualifier, rdfType, namedNode(RDF + 'Property'), graph);
  for (const { property, type, objectProperty, cardinality = {} } of qualifiers) {
    annotations.push([qualifier, property]);
    const declaration = namedNode(OWL + (objectProperty ? 'ObjectProperty' : 'DatatypeProperty'));
    const existingType = store.getObjects(property, rdfType, graph)
      .find(term => [OWL + 'ObjectProperty', OWL + 'DatatypeProperty'].includes(term.value));
    if (existingType && !existingType.equals(declaration)) {
      throw new Error('Conflicting qualifier property types for ' + property.value);
    }
    store.addQuad(property, rdfType, declaration, graph);
    const existingRange = store.getObjects(property, range, graph);
    if (type && existingRange.some(term => !term.equals(type))) {
      throw new Error('Conflicting global qualifier ranges for ' + property.value);
    }
    if (type) store.addQuad(property, range, type, graph);
    const existingBounds = propertyCardinality(store, property, graph);
    const keys = bounds.filter(key => cardinality[key] != null);
    if (keys.some(key => existingBounds[key] && existingBounds[key].value !== String(cardinality[key]))) {
      throw new Error('Conflicting global qualifier cardinalities for ' + property.value);
    }
    if (keys.some(key => !existingBounds[key])) {
      const restriction = store.createBlankNode();
      store.addQuad(thing, namedNode(RDFS + 'subClassOf'), restriction, graph);
      store.addQuad(restriction, rdfType, namedNode(OWL + 'Restriction'), graph);
      store.addQuad(restriction, onProperty, property, graph);
      for (const key of keys) {
        store.addQuad(restriction, namedNode(OWL + key),
          literal(String(cardinality[key]), namedNode(XSD + 'nonNegativeInteger')), graph);
      }
    }
  }
  addReification(store, pattern, graph, annotations);
}

function graphicalQualifierObject(store, predicate, object, prefixes) {
  if (object.termType !== 'Literal' || object.language ||
      !store.countQuads(predicate, rdfType, namedNode(OWL + 'ObjectProperty'), null)) return object;
  const value = object.value;
  if (/^<[^>]+>$/.test(value)) return namedNode(value.slice(1, -1));
  const colon = value.indexOf(':');
  const base = prefixes[''] || prefixes[':'];
  if (colon === -1) {
    if (!base || !value || /\s/.test(value)) throw new Error('Expected an IRI value for ' + predicate.value);
    return namedNode(base + value);
  }
  const namespace = colon === 0 ? base : prefixes[value.slice(0, colon)];
  if (namespace) return namedNode(namespace + value.slice(colon + 1));
  if (/^[a-z][a-z0-9+.-]*:[^\s]+$/i.test(value)) return namedNode(value);
  throw new Error('Expected an IRI value for ' + predicate.value);
}

function migrateMetadataPredicate(store, prefixes) {
  const previousPredicates = new Set();
  for (const {schema} of reifiedStatements(store, prefixes)) {
    for (const row of schema) {
      if (row.predicate.equals(qualifier)) continue;
      store.removeQuad(row);
      store.addQuad(row.subject, qualifier, row.object, row.graph);
      store.addQuad(qualifier, rdfType, namedNode(RDF + 'Property'), row.graph);
      previousPredicates.add(row.predicate.value);
    }
  }

  const property = namedNode(RDF + 'Property');
  for (const iri of previousPredicates) {
    const previous = namedNode(iri);
    const declarations = store.getQuads(previous, rdfType, property, null);
    const mentions = term => term.equals(previous) ||
      (term.termType === 'Quad' && [term.subject, term.predicate, term.object, term.graph].some(mentions));
    const stillUsed = store.getQuads(null, null, null, null).some(row => {
      if (row.subject.equals(previous) && row.predicate.equals(rdfType) && row.object.equals(property)) {
        return row.graph.equals(previous);
      }
      return [row.subject, row.predicate, row.object, row.graph].some(mentions);
    });
    if (!stillUsed) store.removeQuads(declarations);
  }
}

export function convertLegacyQualifiers(store, prefixes = {}, graphical = false) {
  migrateMetadataPredicate(store, prefixes);
  const annotated = legacyAxiomStatements(store);
  // The old OWL encoding uses this same IRI directly on the property.
  const schemaLinks = store.getQuads(null, qualifier, null, null)
    .filter(row => !store.getObjects(row.subject, reifies, row.graph)
      .some(term => term.termType === 'Quad'));
  const byPattern = new Map();
  const converted = new Set();
  for (const row of schemaLinks) {
    const matching = annotated.filter(entry => entry.graph.equals(row.graph) &&
      entry.statement.equals(quad(row.subject, row.predicate, row.object)));
    const domains = store.getObjects(row.subject, namedNode(RDFS + 'domain'), row.graph);
    const ranges = store.getObjects(row.subject, range, row.graph);
    const domain = domains.length === 0 ? thing : domains.length === 1 ? domains[0] : null;
    const dataProperty = store.countQuads(row.subject, rdfType, namedNode(OWL + 'DatatypeProperty'), null);
    const target = ranges.length === 0 ? namedNode(dataProperty ? RDFS + 'Literal' : OWL + 'Thing') :
      ranges.length === 1 ? ranges[0] : null;
    const hasRangeEndpoint = target?.termType === 'NamedNode' ||
      (dataProperty && target?.termType === 'BlankNode');
    if (domain?.termType !== 'NamedNode' || !hasRangeEndpoint ||
        row.object.termType !== 'NamedNode') {
      throw new Error('RDF 1.2 qualifier export requires a named domain and one supported range for ' + row.subject.value);
    }
    const pattern = quad(domain, row.subject, target);
    const key = JSON.stringify([domain.value, row.subject.value, target.termType, target.value, row.graph.termType, row.graph.value]);
    if (!byPattern.has(key)) byPattern.set(key, { pattern, graph: row.graph, qualifiers: [] });
    const metadata = matching.flatMap(entry => entry.annotations);
    const type = metadata.find(q => q.predicate.equals(range))?.object;
    const objectProperty = !!type && !(type.value.startsWith(XSD) ||
      [RDFS + 'Literal', RDF + 'XMLLiteral', RDF + 'PlainLiteral', RDF + 'langString', OWL + 'real', OWL + 'rational'].includes(type.value) ||
      store.countQuads(type, rdfType, namedNode(RDFS + 'Datatype'), null));
    const cardinality = {};
    for (const q of metadata) {
      const key = q.predicate.value.slice(OWL.length).replace(/QualifiedCardinality$/, 'Cardinality')
        .replace(/^qualifiedCardinality$/, 'cardinality');
      if (q.predicate.value.startsWith(OWL) && bounds.includes(key)) cardinality[key] = q.object.value;
    }
    byPattern.get(key).qualifiers.push({ property: row.object, type, objectProperty, cardinality });
    converted.add(row.object.value);
    store.removeQuad(row);
    for (const entry of matching) store.removeQuads(entry.rows);
  }
  for (const {pattern, graph, qualifiers} of byPattern.values()) {
    addSchemaQualifiers(store, pattern, qualifiers, graph);
  }
  for (const entry of annotated) {
    if (entry.statement.predicate.equals(qualifier) ||
        !isPropertyAssertion(store, entry.statement, entry.graph)) continue;
    const annotations = entry.annotations.map(({predicate, object}) => [predicate,
      graphical ? graphicalQualifierObject(store, predicate, object, prefixes) : object]);
    if (!annotations.length) continue;
    store.removeQuads(entry.rows);
    store.addQuad(entry.subject, reifies, entry.statement, entry.graph);
    for (const [p, o] of annotations) store.addQuad(entry.subject, p, o, entry.graph);
  }
  for (const property of converted) {
    store.removeQuads(store.getQuads(namedNode(property), rdfType, namedNode(OWL + 'AnnotationProperty'), null));
  }
}

export function convertRdf12Qualifiers(store, prefixes) {
  const declarations = new Map();
  function annotate(statement, annotations, graph, node = store.createBlankNode()) {
    const {subject, predicate, object} = statement;
    store.addQuad(node, rdfType, owlAxiom, graph);
    store.addQuad(node, namedNode(OWL + 'annotatedSource'), subject, graph);
    store.addQuad(node, namedNode(OWL + 'annotatedProperty'), predicate, graph);
    store.addQuad(node, namedNode(OWL + 'annotatedTarget'), object, graph);
    for (const row of annotations) store.addQuad(node, row.predicate, row.object, graph);
  }
  for (const {link, statement, annotations, schema} of reifiedStatements(store, prefixes)) {
    if (schema.length) {
      for (const row of schema) {
        const property = row.object;
        if (property.termType !== 'NamedNode') continue;
        const legacy = quad(statement.predicate, qualifier, property, link.graph);
        store.addQuad(legacy);
        const settings = store.getQuads(property, range, null, link.graph);
        for (const [key, object] of Object.entries(propertyCardinality(store, property, link.graph))) {
          settings.push({ predicate: namedNode(OWL + key), object });
        }
        if (settings.length) annotate(legacy, settings, link.graph);
        declarations.set(property.value, property);
      }
      store.removeQuads(schema);
      if (annotations.length === schema.length) store.removeQuad(link);
    } else if (isPropertyAssertion(store, statement, link.graph) && annotations.length) {
      store.removeQuad(link);
      annotate(statement, annotations, link.graph, link.subject);
      for (const row of annotations) declarations.set(row.predicate.value, row.predicate);
    }
  }
  for (const property of declarations.values()) {
    store.addQuad(property, rdfType, namedNode(OWL + 'AnnotationProperty'));
  }
}

const builtInDatatypes = new Set([
  RDFS + 'Literal',
  ...['langString', 'dirLangString', 'PlainLiteral', 'XMLLiteral', 'HTML', 'JSON']
    .map(name => RDF + name),
  OWL + 'real',
  OWL + 'rational'
]);

export function isBuiltInDatatype(iri) {
  return typeof iri === 'string' &&
    (iri.startsWith(XSD) || builtInDatatypes.has(iri));
}

export function restoreRdfTerm(value) {
  if (!value || typeof value !== 'object') throw new Error('Invalid preserved RDF term');
  if (value.termType === 'NamedNode' && typeof value.value === 'string') return namedNode(value.value);
  if (value.termType === 'BlankNode' && typeof value.value === 'string') return blankNode(value.value);
  if (value.termType === 'Quad') {
    return quad(restoreRdfTerm(value.subject), restoreRdfTerm(value.predicate),
      restoreRdfTerm(value.object), restoreRdfTerm(value.graph));
  }
  if (value.termType === 'DefaultGraph') return DataFactory.defaultGraph();
  if (value.termType === 'Literal' && typeof value.value === 'string') {
    if (value.direction) return literal(value.value, {language: value.language, direction: value.direction});
    if (value.language) {
      if (value.datatype && value.datatype !== RDF + 'langString')
        throw new Error('Inconsistent language-tagged literal datatype');
      return literal(value.value, value.language);
    }
    if (value.datatype === RDF + 'langString') throw new Error('Invalid langString without language');
    const datatype = value.datatype || XSD + 'string';
    return literal(value.value, namedNode(datatype));
  }
  throw new Error('Unsupported preserved RDF term: ' + String(value.termType));
}
