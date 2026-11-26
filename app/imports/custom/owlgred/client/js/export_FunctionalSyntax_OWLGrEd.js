import {
  functionalCall as call, functionalCardinality, isDatatypeIri, renderManchesterExpression
} from './functionalSyntaxExpressions_OWLGrEd.js';
import { OWLGRED_EXT } from './qualifiersRdf12_OWLGrEd.js';

export const functionalBuiltInPrefixes = Object.freeze({
  owl: 'http://www.w3.org/2002/07/owl#',
  rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
  rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
  xsd: 'http://www.w3.org/2001/XMLSchema#'
});

const qualifierIri = OWLGRED_EXT + 'qualifier';
const nonNegativeInteger = functionalBuiltInPrefixes.xsd + 'nonNegativeInteger';
const axiomBuckets = [
  'Ontology', 'Class', 'ObjectProperty', 'DatatypeProperty', 'AnnotationProperty',
  'NamedIndividual', 'NegativePropertyAssertion', 'DataType'
];
const entityTypes = new Set(['Class', 'NamedIndividual', 'ObjectProperty', 'DataProperty',
  'AnnotationProperty', 'Datatype']);
const characteristics = new Set([
  'FunctionalObjectProperty', 'InverseFunctionalObjectProperty', 'ReflexiveObjectProperty',
  'IrreflexiveObjectProperty', 'SymmetricObjectProperty', 'AsymmetricObjectProperty',
  'TransitiveObjectProperty', 'FunctionalDataProperty'
]);
const naryAxioms = new Set([
  'EquivalentClasses', 'DisjointClasses', 'SameIndividual',
  'DifferentIndividuals', 'EquivalentObjectProperties', 'DisjointObjectProperties',
  'EquivalentDataProperties', 'DisjointDataProperties'
]);
const alias = new Map([
  ['SameAsIndivids', 'SameIndividual'], ['DifferentIndivids', 'DifferentIndividuals'],
  ['DataTypeDefinition', 'DatatypeDefinition']
]);
const subproperties = new Set(['SubObjectPropertyOf', 'SubDataPropertyOf', 'SubAnnotationPropertyOf']);
const classRelations = new Set(['SubClassOf', 'EquivalentClasses', 'DisjointClasses']);
const compactName = /^[A-Za-z_0-9](?:[A-Za-z_0-9.-]*[A-Za-z_0-9-])?$/;
const namedPrefix = /^[A-Za-z](?:[A-Za-z0-9_.-]*[A-Za-z0-9_-])?$/;
const scheme = /^[A-Za-z][A-Za-z\d+.-]*:/;

function missing(term) {
  return term == null || (typeof term === 'object' && Object.keys(term).length === 0);
}

function argumentsOf(axiom) {
  return Array.isArray(axiom.axiom) ? axiom.axiom : [axiom.axiom];
}

function iriText(value) {
  if (typeof value !== 'string' || !scheme.test(value) || /[\s<>"{}|^\x60\\\u0000-\u001f]/u.test(value)) {
    throw new Error('Expected a valid absolute IRI, received ' + String(value) + '.');
  }
  return '<' + value + '>';
}

function prefixMap(namespaces) {
  const prefixes = new Map();
  for (const [key, value] of Object.entries(namespaces)) {
    const name = key.replace(/:$/, '');
    if ((!name || namedPrefix.test(name)) && value) prefixes.set(name, value);
  }
  for (const [name, value] of Object.entries(functionalBuiltInPrefixes)) prefixes.set(name, value);
  if (!prefixes.has('ex')) prefixes.set('ex', OWLGRED_EXT);
  return prefixes;
}

function createContext(prefixes, dataIndex, axioms) {
  function expand(value) {
    if (typeof value !== 'string' || !value) throw new Error('Missing IRI.');
    if (value.startsWith('<') && value.endsWith('>')) return value.slice(1, -1);
    if (/^[A-Za-z][A-Za-z\d+.-]*:\/\//.test(value)) return value;
    const colon = value.indexOf(':');
    const namespace = colon < 0 ? undefined : prefixes.get(value.slice(0, colon));
    if (namespace) return namespace + value.slice(colon + 1);
    return value;
  }

  const orderedPrefixes = [...prefixes].sort((a, b) => b[1].length - a[1].length ||
    Number(Boolean(a[0])) - Number(Boolean(b[0])));
  function iri(value, absolute = false) {
    const expanded = expand(value);
    const full = iriText(expanded);
    if (!absolute) {
      for (const [prefix, namespace] of orderedPrefixes) {
        if (expanded.startsWith(namespace) && compactName.test(expanded.slice(namespace.length))) {
          return prefix + ':' + expanded.slice(namespace.length);
        }
      }
    }
    return full;
  }

  function anonymous(identifier) {
    const name = String(identifier);
    if (!name.startsWith('_:') || !compactName.test(name.slice(2))) {
      throw new Error('Invalid anonymous individual identifier ' + name + '.');
    }
    return name;
  }

  function literal(lexical, datatype, language) {
    if (lexical == null) throw new Error('Missing literal value.');
    const quoted = '"' + String(lexical).replace(/["\\]/g, character => '\\' + character) + '"';
    if (language) {
      if (!/^[A-Za-z]+(?:-[A-Za-z0-9]+)*$/.test(language)) throw new Error('Invalid language tag ' + language + '.');
      return quoted + '@' + language;
    }
    if (!datatype) return quoted;
    const token = typeof datatype === 'string' ? iri(datatype) :
      renderManchesterExpression(datatype, context, true);
    if (/^[A-Za-z]+\(/.test(token)) throw new Error('A literal requires a named datatype.');
    return quoted + '^^' + token;
  }

  const declaredObjects = new Set();
  const declaredData = new Set();
  const declaredDatatypes = new Set();
  for (const axiom of axioms) {
    if (axiom.type !== 'Declaration' || !axiom.axiom?.axiom?.IRI) continue;
    const { type, axiom: entity } = axiom.axiom;
    if (type === 'ObjectProperty') declaredObjects.add(expand(entity.IRI));
    if (type === 'DataProperty') declaredData.add(expand(entity.IRI));
    if (type === 'Datatype') declaredDatatypes.add(expand(entity.IRI));
  }
  const indexedData = new Set(dataIndex.map(expand));
  const context = {
    expand, iri, anonymous, literal,
    namespaces: {...Object.fromEntries(prefixes), ':': prefixes.get('')},
    propertyKind(value) {
      const expanded = expand(value);
      if (declaredObjects.has(expanded) && declaredData.has(expanded)) {
        throw new Error('Property ' + value + ' is declared as both object and data property.');
      }
      if (declaredObjects.has(expanded)) return 'Object';
      if (declaredData.has(expanded) || indexedData.has(expanded)) return 'Data';
      return null;
    },
    isDatatype(value) {
      const expanded = expand(value);
      return declaredDatatypes.has(expanded) || isDatatypeIri(expanded);
    }
  };
  return context;
}

function individual(term, context) {
  const value = term?.IRI;
  return value?.startsWith('_:') ? context.anonymous(value) : context.iri(value);
}

function propertyExpression(term, context) {
  const iri = context.iri(term?.IRI);
  return term.inverseOf === true || term.inverseOf === 'true' ? call('ObjectInverseOf', [iri]) : iri;
}

function classExpression(term, context) {
  if (term?.Expression) return renderManchesterExpression(term.Expression, context);
  if (typeof term?.IRI === 'string') return context.iri(term.IRI);
  if (term?.IRI?.grammarProduction) {
    // Named object attribute ranges sometimes arrive in the data grammar.
    const rendered = renderManchesterExpression(term.IRI, context, true);
    if (!/^[A-Za-z]+\(/.test(rendered)) return rendered;
  }
  const construct = term?.type;
  if (construct === 'ObjectUnionOf' || construct === 'ObjectIntersectionOf' ||
      construct === 'ObjectComplementOf') {
    return call(construct, argumentsOf(term).map(item => classExpression(item, context)));
  }
  if (construct === 'ObjectOneOf') return call(construct, argumentsOf(term).map(item => individual(item, context)));
  if (/^(Data|Object)(Min|Max|Exact)Cardinality$/.test(construct || '')) {
    const [count, property, filler, inverse] = argumentsOf(term);
    const data = construct.startsWith('Data');
    const inverseOf = inverse === true || inverse === 'true' || property?.inverseOf;
    if (data && (inverseOf === true || inverseOf === 'true')) throw new Error('A data property cannot be inverse.');
    const args = [functionalCardinality(count?.Number), propertyExpression({...property, inverseOf}, context)];
    if (filler?.IRI != null || filler?.Expression || filler?.type) {
      args.push(data ? dataRange(filler, context) : classExpression(filler, context));
    }
    return call(construct, args);
  }
  if (construct === 'ObjectSomeValuesFrom' || construct === 'ObjectAllValuesFrom' ||
      construct === 'DataSomeValuesFrom' || construct === 'DataAllValuesFrom') {
    const [property, filler] = argumentsOf(term);
    const prop = property?.axiom?.type === 'ObjectInverseOf' ?
      call('ObjectInverseOf', [context.iri(property.axiom.axiom.IRI)]) : propertyExpression(property, context);
    return call(construct, [prop, construct.startsWith('Data') ? dataRange(filler, context) : classExpression(filler, context)]);
  }
  throw new Error('Unsupported class expression ' + (construct || '') + '.');
}

function dataRange(term, context) {
  const range = term?.IRI ?? term?.Expression ?? term?.type;
  return typeof range === 'string' ? context.iri(range) : renderManchesterExpression(range, context, true);
}

function annotationValue(value, context, qualifiers, language, datatype, predicate) {
  if (value?.IRI != null) return individual(value, context);
  if (value?.Number != null) {
    return context.literal(functionalCardinality(value.Number), nonNegativeInteger);
  }
  // A qualifier box can give an IRI value either explicitly or with a class
  // as its type. Only infer the latter from its declared qualifier range.
  if (!language && predicate && qualifiers?.get(predicate) === 'Object' &&
      (!datatype || (typeof datatype === 'string' && !context.isDatatype(datatype)))) {
    const text = String(value?.value ?? '');
    if (!text) throw new Error('Missing qualifier IRI value.');
    return individual({IRI: !text.includes(':') && context.namespaces[':'] ? ':' + text : text}, context);
  }
  return context.literal(value?.value, datatype, language);
}

function annotation(record, context, qualifiers) {
  const predicate = context.expand(record.axiomSymbol);
  const nested = (record.annotations || []).map(item => annotation(item, context, qualifiers));
  return call('Annotation', [...nested, context.iri(predicate),
    annotationValue(record.axiom ?? record, context, qualifiers, record.language,
      record.datatype ?? (record.type === 'Annotation' ? undefined : record.type), predicate)]);
}

function propertyChain(record, context) {
  const members = argumentsOf(record);
  if (members.length < 2) throw new Error('A property chain requires at least two properties.');
  return call('ObjectPropertyChain', members.map(member => propertyExpression(member, context)));
}

function annotationAssertion(axiom, context, qualifiers) {
  const [property, subject, value, suffix, block] = argumentsOf(axiom);
  if (!property?.axiomSymbol || missing(subject) || missing(value)) return [];
  if (value.value === '' && axiom.optional) return [];
  const nested = [...(axiom.annotations || []), ...(block?.axiom || [])]
    .map(item => annotation(item, context, qualifiers));
  return [call('AnnotationAssertion', [...nested, context.iri(property.axiomSymbol),
    individual(subject, context), annotationValue(value, context, qualifiers, suffix?.language, suffix?.type)])];
}

function renderAxiom(axiom, context, qualifierRanges) {
  const type = alias.get(axiom.type) ?? axiom.type;
  const args = argumentsOf(axiom);
  const [first, second, third, fourth, fifth] = args;
  const assertion = /^(?:Negative)?(?:Object|Data)PropertyAssertion$/.test(type);
  const qualifiers = assertion && first?.IRI ? qualifierRanges.get(context.expand(first.IRI)) : undefined;
  const annotations = (axiom.annotations || []).map(item => annotation(item, context, qualifiers));
  const wrap = (...terms) => call(type, [...annotations, ...terms]);
  const entity = term => context.iri(term?.IRI);
  const property = term => propertyExpression(term, context);
  const cls = term => classExpression(term, context);

  if (type === 'Declaration') {
    if (missing(first?.axiom)) return []; // The export grammar emits this for an empty name.
    if (!entityTypes.has(first.type)) throw new Error('Unknown entity type ' + first.type + '.');
    if (first.type === 'NamedIndividual' && first.axiom.IRI?.startsWith('_:')) return [];
    return [wrap(call(first.type, [entity(first.axiom)]))];
  }

  if (type === 'AnnotationAssertion') return annotationAssertion(axiom, context, qualifiers);

  if (characteristics.has(type)) {
    // Configured property characteristics are [filterResult, property].
    const argument = args.length === 2 ? second : first;
    return missing(argument) ? [] : [wrap(property(argument))];
  }

  if (type === 'HasKey') {
    const keys = Array.isArray(second) ? second : second?.axiom;
    const objects = [];
    const data = [];
    for (const key of keys) {
      if (context.propertyKind(key.IRI) === 'Data') {
        if (key.inverseOf === true || key.inverseOf === 'true') {
          throw new Error('A key cannot use the inverse of a data property.');
        }
        data.push(entity(key));
      } else objects.push(property(key));
    }
    // The two parenthesized groups are part of the Functional Syntax grammar.
    return [wrap(cls(first), call('', objects), call('', data))];
  }

  if (assertion) {
    const data = /DataPropertyAssertion$/.test(type);
    const qualifiersBlock = (data ? fifth : fourth)?.axiom || [];
    const qualifiersTerms = qualifiersBlock.map(item => annotation(item, context, qualifiers));
    const target = data ? context.literal(third?.value, fourth?.type, fourth?.language) : individual(third, context);
    return [wrap(...qualifiersTerms, property(first), individual(second, context), target)];
  }

  if (subproperties.has(type)) {
    if (type === 'SubObjectPropertyOf') {
      const secondChain = second?.axiom?.type === 'ObjectPropertyChain' ? second.axiom : second;
      if (secondChain?.type === 'ObjectPropertyChain') return [wrap(propertyChain(secondChain, context), property(first))];
      if (first?.type === 'ObjectPropertyChain') return [wrap(propertyChain(first, context), property(second))];
    }
    if (missing(first)) return [];
    return args.slice(1).flat().filter(item => !missing(item)).map(item => wrap(property(first), property(item)));
  }

  if (type === 'DisjointUnion') {
    const classes = args.slice(1).flat();
    if (classes.length < 2) throw new Error('A disjoint union requires at least two member classes.');
    return [wrap(entity(first), ...classes.map(cls))];
  }

  if (classRelations.has(type) || naryAxioms.has(type)) {
    if (missing(first)) return [];
    const operand = classRelations.has(type) ? cls :
      (type === 'SameIndividual' || type === 'DifferentIndividuals') ?
        item => individual(item, context) : property;
    // A class or property compartment lists separate pairwise relations.
    // An n-ary group from a diagram box arrives as a flat list.
    if (Array.isArray(second) || type === 'SubClassOf') {
      return args.slice(1).flat().filter(item => !missing(item)).map(item => wrap(operand(first), operand(item)));
    }
    if (args.length < 2) return [];
    return [wrap(...args.map(operand))];
  }

  switch (type) {
    case 'ClassAssertion':
      return missing(first) || missing(second) ? [] : [wrap(cls(first), individual(second, context))];
    case 'InverseObjectProperties':
      return missing(first) || missing(second) ? [] : [wrap(property(first), property(second))];
    case 'AnnotationPropertyRange':
    case 'AnnotationPropertyDomain':
      return missing(first) || missing(second) ? [] : [wrap(entity(first), entity(second))];
    case 'ObjectPropertyDomain':
    case 'DataPropertyDomain':
    case 'ObjectPropertyRange':
      return missing(first) || missing(second) ? [] : [wrap(property(first), cls(second))];
    case 'DataPropertyRange':
    case 'DatatypeDefinition':
      return missing(first) || missing(second) ? [] : [wrap(entity(first), dataRange(second, context))];
    default:
      throw new Error('Unsupported OWLGrEd axiom type ' + type + '.');
  }
}

function collectAxioms(ontology) {
  const axioms = [];
  for (const bucket of axiomBuckets) {
    for (const records of Object.values(ontology[bucket] || {})) {
      if (Array.isArray(records)) axioms.push(...records.filter(record => record?.type));
    }
  }
  return axioms;
}

function qualifierKinds(axioms, context) {
  const ranges = new Map();
  for (const axiom of axioms) {
    if (axiom.type !== 'AnnotationAssertion') continue;
    const [predicate, subject, target, , block] = argumentsOf(axiom);
    if (!predicate?.axiomSymbol || context.expand(predicate.axiomSymbol) !== qualifierIri ||
        !subject?.IRI || !target?.IRI) continue;
    const range = block?.axiom?.find(item => context.expand(item.axiomSymbol) ===
      functionalBuiltInPrefixes.rdfs + 'range')?.axiom?.IRI;
    if (range) {
      const base = context.expand(subject.IRI);
      const property = context.expand(target.IRI);
      const kind = context.isDatatype(range) ? 'Data' : 'Object';
      if (!ranges.has(base)) ranges.set(base, new Map());
      const qualifiers = ranges.get(base);
      const previous = qualifiers.get(property);
      qualifiers.set(property, previous && previous !== kind ? 'Mixed' : kind);
    }
  }
  return ranges;
}

export function generateFunctionalSyntax(ontology, namespaces = {}) {
  const header = ontology.Ontology || {};
  const prefixes = prefixMap(namespaces);
  const axioms = collectAxioms(ontology);
  const context = createContext(prefixes, ontology.DataProperty || [], axioms);
  const qualifiers = qualifierKinds(axioms, context);
  const declarations = new Set();
  const body = new Set();
  const ontologyAnnotations = new Set();
  const imports = new Set((header.imports || []).map(value => context.iri(value.IRI ?? value, true)));
  let version = header.versionIRI ? context.iri(header.versionIRI, true) : null;

  for (const axiom of axioms) {
    if (axiom.type === 'Annotation') {
      const [property, value, suffix] = argumentsOf(axiom);
      const predicate = context.expand(property.axiomSymbol);
      if (predicate === functionalBuiltInPrefixes.owl + 'imports') {
        imports.add(context.iri(value.IRI ?? value.value, true));
      } else if (predicate === functionalBuiltInPrefixes.owl + 'versionIRI') {
        const iri = context.iri(value.IRI ?? value.value, true);
        if (version && version !== iri) throw new Error('The ontology has conflicting version IRIs.');
        version = iri;
      } else {
        const nested = (axiom.annotations || []).map(item => annotation(item, context));
        ontologyAnnotations.add(call('Annotation', [...nested, context.iri(predicate),
          annotationValue(value, context, undefined, suffix?.language, suffix?.type)]));
      }
      continue;
    }
    if (axiom.type === 'AnnotationAssertion' && axiom.axiom?.[0]?.axiomSymbol &&
        context.expand(axiom.axiom[0].axiomSymbol) === qualifierIri) {
      declarations.add(call('Declaration', [call('AnnotationProperty', [context.iri(qualifierIri)])]));
    }
    try {
      const lines = renderAxiom(axiom, context, qualifiers);
      for (const line of lines) (axiom.type === 'Declaration' ? declarations : body).add(line);
    } catch (error) {
      throw new Error(axiom.type + ': ' + error.message, {cause: error});
    }
  }

  if (version && !header.iri) throw new Error('A version IRI requires an ontology IRI.');
  const prefixLines = [...prefixes].map(([name, value]) => 'Prefix(' + name + ':=' + iriText(value) + ')');
  const head = [header.iri ? context.iri(header.iri, true) : null, version].filter(Boolean).join(' ');
  const lines = [...[...imports].map(value => call('Import', [value])),
    ...ontologyAnnotations, ...declarations, ...body];
  return [...prefixLines, '', 'Ontology(' + head, ...lines.map(line => '    ' + line), ')', ''].join('\n');
}
