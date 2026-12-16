import { DataFactory, Store } from 'n3';
import { functionalSyntaxError, functionalSyntaxPrefixes, parseFunctionalSyntax } from '../shared/functionalSyntaxParser_OWLGrEd.js';

const { namedNode, blankNode, literal } = DataFactory;
const { owl: OWL, rdf: RDF, rdfs: RDFS, xsd: XSD } = functionalSyntaxPrefixes;
const declarationTypes = new Map([
  ['Class', OWL + 'Class'],
  ['ObjectProperty', OWL + 'ObjectProperty'],
  ['DataProperty', OWL + 'DatatypeProperty'],
  ['AnnotationProperty', OWL + 'AnnotationProperty'],
  ['NamedIndividual', OWL + 'NamedIndividual'],
  ['Datatype', RDFS + 'Datatype']
]);

const binaryAxioms = new Map([
  ['SubClassOf', ['class', RDFS + 'subClassOf', 'class']],
  ['SubDataPropertyOf', ['dataProperty', RDFS + 'subPropertyOf', 'dataProperty']],
  ['SubAnnotationPropertyOf', ['annotationProperty', RDFS + 'subPropertyOf', 'annotationProperty']],
  ['ObjectPropertyDomain', ['objectProperty', RDFS + 'domain', 'class']],
  ['ObjectPropertyRange', ['objectProperty', RDFS + 'range', 'class']],
  ['DataPropertyDomain', ['dataProperty', RDFS + 'domain', 'class']],
  ['DataPropertyRange', ['dataProperty', RDFS + 'range', 'dataRange']],
  ['AnnotationPropertyDomain', ['annotationProperty', RDFS + 'domain', 'iri']],
  ['AnnotationPropertyRange', ['annotationProperty', RDFS + 'range', 'iri']],
  ['InverseObjectProperties', ['objectProperty', OWL + 'inverseOf', 'objectProperty']],
  ['DatatypeDefinition', ['datatype', OWL + 'equivalentClass', 'dataRange']]
]);

const groupedAxioms = new Map([
  ['EquivalentClasses', ['class', 'equivalentClass']],
  ['DisjointClasses', ['class', 'disjointWith', 'AllDisjointClasses']],
  ['EquivalentObjectProperties', ['objectProperty', 'equivalentProperty']],
  ['DisjointObjectProperties', ['objectProperty', 'propertyDisjointWith', 'AllDisjointProperties']],
  ['EquivalentDataProperties', ['dataProperty', 'equivalentProperty']],
  ['DisjointDataProperties', ['dataProperty', 'propertyDisjointWith', 'AllDisjointProperties']],
  ['SameIndividual', ['individual', 'sameAs']],
  ['DifferentIndividuals', ['individual', 'differentFrom', 'AllDifferent']]
]);

const characteristics = new Map([
  ['FunctionalObjectProperty', 'FunctionalProperty'],
  ['FunctionalDataProperty', 'FunctionalProperty'],
  ['InverseFunctionalObjectProperty', 'InverseFunctionalProperty'],
  ['ReflexiveObjectProperty', 'ReflexiveProperty'],
  ['IrreflexiveObjectProperty', 'IrreflexiveProperty'],
  ['SymmetricObjectProperty', 'SymmetricProperty'],
  ['AsymmetricObjectProperty', 'AsymmetricProperty'],
  ['TransitiveObjectProperty', 'TransitiveProperty']
]);

const listExpressions = new Map([
  ['ObjectIntersectionOf', ['class', 'intersectionOf', 2]],
  ['ObjectUnionOf', ['class', 'unionOf', 2]],
  ['ObjectOneOf', ['individual', 'oneOf', 1]],
  ['DataIntersectionOf', ['dataRange', 'intersectionOf', 2]],
  ['DataUnionOf', ['dataRange', 'unionOf', 2]],
  ['DataOneOf', ['literal', 'oneOf', 1]]
]);

const restrictionName = /^(Object|Data)(SomeValuesFrom|AllValuesFrom|HasValue|HasSelf|MinCardinality|MaxCardinality|ExactCardinality)$/;
const assertionName = /^(Negative)?(Object|Data)PropertyAssertion$/;

// Forward mapping from the OWL 2 Structural Specification to RDF. The
// additional declarations guide the existing graphical importer only.
export function functionalSyntaxToRdf(source, {captureAxiom} = {}) {
  const parsed = parseFunctionalSyntax(source);
  const store = new Store();
  const declarations = new Store();
  let structuralPrefix = 'owlgred-';
  while (source.includes('_:' + structuralPrefix)) structuralPrefix += '-';
  let nextStructuralId = 0;
  const structuralBlank = () => blankNode(structuralPrefix + nextStructuralId++);
  const fail = (node, message) => { throw functionalSyntaxError(source, node, message); };
  let emitted;
  const add = (subject, predicate, object) => {
    const statement = DataFactory.quad(subject, namedNode(predicate), object);
    store.addQuad(statement);
    emitted?.push(statement);
  };
  function translateWithSource(node, translate) {
    if (captureAxiom) emitted = [];
    translate(node);
    if (captureAxiom) captureAxiom(node, emitted);
    emitted = undefined;
  }

  function nodeOfType(type) {
    const node = structuralBlank();
    add(node, RDF + 'type', namedNode(type));
    return node;
  }

  function list(terms) {
    let tail = namedNode(RDF + 'nil');
    for (let index = terms.length - 1; index >= 0; index--) {
      const head = structuralBlank();
      add(head, RDF + 'first', terms[index]);
      add(head, RDF + 'rest', tail);
      tail = head;
    }
    return tail;
  }

  function requireArity(node, args, min, max = min) {
    if (args.length >= min && args.length <= max) return;
    const count = min === max ? String(min) : max === Infinity ? 'at least ' + min : min + ' to ' + max;
    fail(node, node.name + ' requires ' + count + ' argument' + (min === 1 && max === 1 ? '' : 's') + '.');
  }

  function splitAnnotations(args) {
    let firstArgument = 0;
    while (args[firstArgument]?.name === 'Annotation') firstArgument++;
    return [args.slice(0, firstArgument), args.slice(firstArgument)];
  }

  function iri(node, kind) {
    if (node?.kind !== 'iri') fail(node, 'Expected an IRI' + (kind ? ' for ' + kind : '') + '.');
    const term = namedNode(node.value);
    const reservedAnnotation = kind === 'AnnotationProperty' &&
      [RDF, RDFS, OWL].some(namespace => term.value.startsWith(namespace));
    if (kind && !reservedAnnotation) {
      declarations.addQuad(term, namedNode(RDF + 'type'), namedNode(declarationTypes.get(kind)));
    }
    return term;
  }

  function anonymous(node) {
    return blankNode(node.value.slice(2));
  }

  function rdfLiteral(node) {
    if (node?.kind !== 'literal') fail(node, 'Expected a literal.');
    if (node.datatype === RDF + 'PlainLiteral') {
      const separator = node.value.lastIndexOf('@');
      const language = node.value.slice(separator + 1);
      if (separator >= 0 && (!language || /^[A-Za-z]+(?:-[A-Za-z0-9]+)*$/.test(language))) {
        return literal(node.value.slice(0, separator), language || undefined);
      }
    }
    return literal(node.value, node.language || (node.datatype && namedNode(node.datatype)) || undefined);
  }

  function annotationValue(node) {
    if (node.kind === 'literal') return rdfLiteral(node);
    return node.kind === 'anonymous' ? anonymous(node) : iri(node);
  }

  function inverseProperty(node) {
    if (node.kind !== 'call' || node.name !== 'ObjectInverseOf') fail(node, 'Expected an object property expression.');
    requireArity(node, node.args, 1);
    return iri(node.args[0], 'ObjectProperty');
  }

  function objectProperty(node) {
    if (node.kind === 'iri') return iri(node, 'ObjectProperty');
    const inverse = inverseProperty(node);
    const term = structuralBlank();
    add(term, OWL + 'inverseOf', inverse);
    return term;
  }

  function term(node, kind) {
    switch (kind) {
      case 'class': return expression(node, false);
      case 'dataRange': return expression(node, true);
      case 'objectProperty': return objectProperty(node);
      case 'dataProperty': return iri(node, 'DataProperty');
      case 'annotationProperty': return iri(node, 'AnnotationProperty');
      case 'datatype': return iri(node, 'Datatype');
      case 'individual': return node.kind === 'anonymous' ? anonymous(node) : iri(node, 'NamedIndividual');
      case 'literal': return rdfLiteral(node);
      default: return iri(node);
    }
  }

  function restriction(node, data, operator) {
    const args = node.args;
    const propertyKind = data ? 'dataProperty' : 'objectProperty';
    const fillerKind = data ? 'dataRange' : 'class';
    if (operator.endsWith('Cardinality')) {
      requireArity(node, args, 2, 3);
      const [count, property, filler] = args;
      if (count.kind !== 'cardinality') fail(count, 'Expected a non-negative cardinality.');
      const qualifier = operator.replace('Exact', '').replace('Cardinality', filler ? 'QualifiedCardinality' : 'Cardinality');
      const predicate = qualifier[0].toLowerCase() + qualifier.slice(1);
      const result = nodeOfType(OWL + 'Restriction');
      add(result, OWL + 'onProperty', term(property, propertyKind));
      add(result, OWL + predicate, literal(count.value.replace(/^0+(?=\d)/, ''), namedNode(XSD + 'nonNegativeInteger')));
      if (filler) add(result, OWL + (data ? 'onDataRange' : 'onClass'), term(filler, fillerKind));
      return result;
    }

    if (operator === 'HasSelf') {
      if (data) fail(node, 'DataHasSelf is not an OWL 2 expression.');
      requireArity(node, args, 1);
      const result = nodeOfType(OWL + 'Restriction');
      add(result, OWL + 'onProperty', objectProperty(args[0]));
      add(result, OWL + 'hasSelf', literal('true', namedNode(XSD + 'boolean')));
      return result;
    }

    requireArity(node, args, 2, data && operator !== 'HasValue' ? Infinity : 2);
    const properties = args.slice(0, -1).map(property => term(property, propertyKind));
    const result = nodeOfType(OWL + 'Restriction');
    if (properties.length === 1) add(result, OWL + 'onProperty', properties[0]);
    else add(result, OWL + 'onProperties', list(properties));
    const valueKind = operator === 'HasValue' ? (data ? 'literal' : 'individual') : fillerKind;
    const predicate = operator[0].toLowerCase() + operator.slice(1);
    add(result, OWL + predicate, term(args.at(-1), valueKind));
    return result;
  }

  function expression(node, data) {
    if (node.kind === 'iri') return iri(node, data ? 'Datatype' : 'Class');
    const quantifier = node.kind === 'call' && !data && restrictionName.exec(node.name);
    if (quantifier) return restriction(node, quantifier[1] === 'Data', quantifier[2]);
    if (node.kind !== 'call' || !node.name.startsWith(data ? 'Data' : 'Object')) {
      fail(node, 'Expected ' + (data ? 'a data range' : 'a class expression') + '.');
    }
    const {name, args} = node;
    const type = data ? RDFS + 'Datatype' : OWL + 'Class';
    const collection = listExpressions.get(name);
    if (collection) {
      const [kind, predicate, minimum] = collection;
      requireArity(node, args, minimum, Infinity);
      const result = nodeOfType(type);
      add(result, OWL + predicate, list(args.map(item => term(item, kind))));
      return result;
    }
    if (name === 'ObjectComplementOf' || name === 'DataComplementOf') {
      requireArity(node, args, 1);
      const result = nodeOfType(type);
      add(result, OWL + (data ? 'datatypeComplementOf' : 'complementOf'), expression(args[0], data));
      return result;
    }
    if (name === 'DatatypeRestriction') {
      requireArity(node, args, 3, Infinity);
      if (args.length % 2 === 0) fail(node, 'A datatype restriction requires facet and literal pairs.');
      const n = nodeOfType(type);
      add(n, OWL + 'onDatatype', iri(args[0], 'Datatype'));
      const facets = [];
      for (let index = 1; index < args.length; index += 2) {
        const facet = structuralBlank();
        add(facet, iri(args[index]).value, rdfLiteral(args[index + 1]));
        facets.push(facet);
      }
      add(n, OWL + 'withRestrictions', list(facets));
      return n;
    }
    fail(node, 'Unsupported OWL expression ' + name + '.');
  }

  function annotatedTriple(subject, predicate, object, annotations, type = 'Axiom') {
    add(subject, predicate, object);
    if (!annotations.length) return;
    const reifier = nodeOfType(OWL + type);
    add(reifier, OWL + 'annotatedSource', subject);
    add(reifier, OWL + 'annotatedProperty', namedNode(predicate));
    add(reifier, OWL + 'annotatedTarget', object);
    for (const annotation of annotations) attachAnnotation(reifier, annotation);
  }

  function attachAnnotation(subject, node) {
    const [nested, args] = splitAnnotations(node.args);
    requireArity(node, args, 2);
    const predicate = iri(args[0], 'AnnotationProperty');
    annotatedTriple(subject, predicate.value, annotationValue(args[1]), nested, 'Annotation');
  }

  function translateAxiom(node) {
    const {name} = node;
    const [annotations, args] = splitAnnotations(node.args);
    const emit = (s, p, o) => annotatedTriple(s, p, o, annotations);
    const binary = binaryAxioms.get(name);
    if (binary) {
      requireArity(node, args, 2);
      const [left, predicate, right] = binary;
      emit(term(args[0], left), predicate, term(args[1], right));
      return;
    }
    const group = groupedAxioms.get(name);
    if (group) {
      requireArity(node, args, 2, Infinity);
      const [kind, predicate, groupType] = group;
      const terms = args.map(item => term(item, kind));
      if (groupType && terms.length > 2) {
        const n = nodeOfType(OWL + groupType);
        add(n, OWL + 'members', list(terms));
        for (const annotation of annotations) attachAnnotation(n, annotation);
      } else {
        for (let i = 1; i < terms.length; i++) emit(terms[i - 1], OWL + predicate, terms[i]);
      }
      return;
    }
    if (characteristics.has(name)) {
      requireArity(node, args, 1);
      emit(term(args[0], name === 'FunctionalDataProperty' ? 'dataProperty' : 'objectProperty'),
        RDF + 'type', namedNode(OWL + characteristics.get(name)));
      return;
    }
    const assertion = assertionName.exec(name);
    if (assertion) {
      requireArity(node, args, 3);
      const data = assertion[2] === 'Data';
      const negative = Boolean(assertion[1]);
      const property = args[0];
      const subject = term(args[1], 'individual');
      const target = term(args[2], data ? 'literal' : 'individual');
      if (negative) {
        const n = nodeOfType(OWL + 'NegativePropertyAssertion');
        add(n, OWL + 'sourceIndividual', subject);
        add(n, OWL + 'assertionProperty', term(property, data ? 'dataProperty' : 'objectProperty'));
        add(n, OWL + (data ? 'targetValue' : 'targetIndividual'), target);
        for (const annotation of annotations) attachAnnotation(n, annotation);
      } else if (!data && property.kind !== 'iri') {
        emit(target, inverseProperty(property).value, subject);
      } else {
        emit(subject, iri(property, data ? 'DataProperty' : 'ObjectProperty').value, target);
      }
      return;
    }
    switch (name) {
      case 'Declaration': {
        requireArity(node, args, 1);
        const entity = args[0];
        if (entity.kind !== 'call' || !declarationTypes.has(entity.name)) fail(entity, 'Expected an OWL entity declaration.');
        requireArity(entity, entity.args, 1);
        emit(iri(entity.args[0], entity.name), RDF + 'type', namedNode(declarationTypes.get(entity.name)));
        return;
      }
      case 'DisjointUnion':
        requireArity(node, args, 3, Infinity);
        emit(iri(args[0], 'Class'), OWL + 'disjointUnionOf',
          list(args.slice(1).map(item => expression(item, false))));
        return;
      case 'SubObjectPropertyOf': {
        requireArity(node, args, 2);
        const [sub, sup] = args;
        if (sub.name === 'ObjectPropertyChain') {
          requireArity(sub, sub.args, 2, Infinity);
          emit(objectProperty(sup), OWL + 'propertyChainAxiom', list(sub.args.map(objectProperty)));
        } else emit(objectProperty(sub), RDFS + 'subPropertyOf', objectProperty(sup));
        return;
      }
      case 'HasKey': {
        requireArity(node, args, 3);
        const [klass, objects, data] = args;
        if (objects.kind !== 'group' || data.kind !== 'group') {
          fail(node, 'HasKey requires separate parenthesized object and data property lists.');
        }
        const keys = [...objects.args.map(objectProperty), ...data.args.map(item => iri(item, 'DataProperty'))];
        emit(expression(klass, false), OWL + 'hasKey', list(keys));
        return;
      }
      case 'ClassAssertion':
        requireArity(node, args, 2);
        emit(term(args[1], 'individual'), RDF + 'type', expression(args[0], false));
        return;
      case 'AnnotationAssertion': {
        requireArity(node, args, 3);
        const [property, subject, value] = args;
        emit(subject.kind === 'anonymous' ? anonymous(subject) : iri(subject),
          iri(property, 'AnnotationProperty').value, annotationValue(value));
        return;
      }
      default:
        fail(node, 'Unsupported OWL axiom ' + name + '.');
    }
  }

  const ontology = parsed.ontologyIri ? namedNode(parsed.ontologyIri) : structuralBlank();
  add(ontology, RDF + 'type', namedNode(OWL + 'Ontology'));
  if (parsed.versionIri) add(ontology, OWL + 'versionIRI', namedNode(parsed.versionIri));
  for (const imported of parsed.imports) add(ontology, OWL + 'imports', namedNode(imported));
  for (const annotation of parsed.annotations) translateWithSource(annotation, node => attachAnnotation(ontology, node));
  for (const axiom of parsed.axioms) translateWithSource(axiom, translateAxiom);

  return {quads: store.getQuads(), prefixes: parsed.prefixes, declarationHints: declarations.getQuads()};
}
