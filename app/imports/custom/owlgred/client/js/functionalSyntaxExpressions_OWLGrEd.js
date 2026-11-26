// Render the existing OWLGrEd Manchester-style AST without going through RDF.
import { datatypeToTerm, FACET_MAP, iriAstToNamedNode } from './export_N3_OWLGrEd.js';

const XSD = 'http://www.w3.org/2001/XMLSchema#';
const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL = 'http://www.w3.org/2002/07/owl#';
const restrictionNames = new Map([
  ['some', 'SomeValuesFrom'], ['only', 'AllValuesFrom'],
  ['min', 'MinCardinality'], ['max', 'MaxCardinality'], ['exactly', 'ExactCardinality']
]);
const disjunctions = new Set(['disjunction', 'unknownDisjunction', 'dataDisjunction']);
const conjunctions = new Set(['conjunctionNoRestrictions', 'unknownConjunction', 'dataConjunction']);

export function functionalCall(name, terms) {
  return name + '(' + terms.join(' ') + ')';
}

export function functionalCardinality(value) {
  const lexical = String(value);
  if (!/^\d+$/.test(lexical)) throw new Error('Expected a non-negative cardinality.');
  return lexical;
}

export function isDatatypeIri(iri) {
  return iri.startsWith(XSD) || [
    RDF + 'XMLLiteral', RDF + 'PlainLiteral', RDF + 'langString',
    RDFS + 'Literal', OWL + 'real', OWL + 'rational'
  ].includes(iri);
}

function astIri(node, namespaces, data) {
  if (node?.IRItype === 'simpleIRI') {
    const name = node.value;
    if (data && name === 'Literal') return RDFS + 'Literal';
    if (data && (name === 'PlainLiteral' || name === 'XMLLiteral' || name === 'langString')) return RDF + name;
    if (data && (name === 'real' || name === 'rational')) return OWL + name;
    if (!data && (name === 'Thing' || name === 'Nothing')) return OWL + name;
  }
  return iriAstToNamedNode(node, namespaces, {preferXsdBuiltins: data}).value;
}

export function renderManchesterExpression(node, context, data = false) {
  const { namespaces, iri, anonymous, literal, propertyKind, isDatatype } = context;

  function datatypeIri(term) {
    return term?.type === 'IRI' ? astIri(term.value, namespaces, true) : datatypeToTerm(term, namespaces).value;
  }

  function combination(operator, members, isData) {
    if (!members.length) throw new Error('Empty ' + operator.toLowerCase() + ' expression.');
    return members.length === 1 ? members[0] :
      functionalCall((isData ? 'Data' : 'Object') + operator, members);
  }

  function individual(term) {
    if (term?.individualType === 'IRI') return iri(astIri(term.individual, namespaces, false));
    if (term?.individualType === 'blank') return anonymous(term.individual);
    throw new Error('Expected an individual in the class expression.');
  }

  function astLiteral(term) {
    const text = term?.value;
    switch (term?.type) {
      case 'integer':
      case 'decimal':
      case 'float':
        return literal(term.type === 'float' ? text.replace(/[fF]$/, '') : text, XSD + term.type);
      case 'typed':
      case 'stringWithLang':
      case 'stringNoLang': {
        // The grammar retains quotes and Manchester escapes.
        const lexical = term.lexical ?? (text?.startsWith('"') && text.endsWith('"') ?
          text.slice(1, -1).replace(/\\(["\\])/g, '$1') : text);
        const datatype = term.type === 'typed' && datatypeIri(term.datatype);
        return literal(lexical, datatype || undefined, term.language);
      }
      default:
        throw new Error('Expected a literal in the class expression or data range.');
    }
  }

  function hasDataFiller(term) {
    if (!term) return false;
    switch (term.unknownPrimaryType) {
      case 'literalList':
      case 'datatypeRestriction':
        return true;
      case 'IRI':
        return isDatatype(astIri(term.IRI, namespaces, true));
      case 'expression':
        return hasDataFiller(term.expression);
      default:
        return term.items?.some(hasDataFiller) ?? false;
    }
  }

  function restriction(term) {
    const property = astIri(term.property, namespaces, false);
    let kind = propertyKind(property);
    const inverse = term.inverse === true || term.inverse === 'true';
    if (!kind) {
      const filler = term.value;
      kind = !inverse && (hasDataFiller(filler) || (term.keyword === 'value' && !filler?.individualType)) ? 'Data' : 'Object';
    }
    if (inverse && kind === 'Data') throw new Error('A data property cannot be inverse.');
    const propertyExpression = inverse ? functionalCall('ObjectInverseOf', [iri(property)]) : iri(property);
    if (term.keyword === 'Self') {
      if (kind === 'Data') throw new Error('A data property cannot appear in ObjectHasSelf.');
      return functionalCall('ObjectHasSelf', [propertyExpression]);
    }
    if (term.keyword === 'value') {
      return functionalCall(kind + 'HasValue', [propertyExpression,
        kind === 'Data' ? astLiteral(term.value) : individual(term.value)]);
    }
    const operator = restrictionNames.get(term.keyword);
    if (!operator) throw new Error('Unknown restriction ' + term.keyword + '.');
    const args = [propertyExpression];
    if (operator.endsWith('Cardinality')) args.unshift(functionalCardinality(term.count));
    if (term.value) args.push(expression(term.value, kind === 'Data'));
    else if (!operator.endsWith('Cardinality')) throw new Error('Restriction has no filler.');
    return functionalCall(kind + operator, args);
  }

  function expression(term, isData) {
    if (!term) throw new Error('Missing class expression or data range.');
    if (disjunctions.has(term.grammarProduction)) {
      return combination('UnionOf', term.items.map(item => expression(item, isData)), isData);
    }
    if (conjunctions.has(term.grammarProduction)) {
      return combination('IntersectionOf', term.items.map(item => expression(item, isData)), isData);
    }
    if (term.grammarProduction === 'conjunctionWithRestrictions' && !isData) {
      return combination('IntersectionOf',
        [iri(astIri(term.class, namespaces, false)), ...term.restrictions.map(restriction)], false);
    }

    const atom = term.primaryType === 'atomic' ? term.primary : term;
    const kind = atom.atomType ?? atom.unknownPrimaryType ?? atom.dataPrimaryType ?? term.primaryType;
    let result;
    switch (kind) {
      case 'datatype':
        if (isData) result = iri(datatypeIri(atom.datatype));
        break;
      case 'datatypeRestriction':
        if (isData) {
          const { datatype, restrictions } = atom.restriction;
          const facets = restrictions.flatMap(({facet, value}) => [iri(FACET_MAP[facet]), astLiteral(value)]);
          if (!facets.length) throw new Error('Datatype restriction has no facets.');
          result = functionalCall('DatatypeRestriction', [iri(datatypeIri(datatype)), ...facets]);
        }
        break;
      case 'literalList':
        if (isData) result = functionalCall('DataOneOf', (atom.literalList ?? atom.list).map(astLiteral));
        break;
      case 'individualList':
        if (!isData) result = functionalCall('ObjectOneOf', atom.list.map(individual));
        break;
      case 'restriction':
        if (!isData) result = restriction(atom.restriction ?? term.primary);
        break;
      case 'class':
        if (!isData) result = iri(astIri(atom.class, namespaces, false));
        break;
      case 'IRI':
        result = iri(astIri(atom.IRI, namespaces, isData));
        break;
      case 'dataRange':
      case 'expression':
        result = expression(atom.dataRange ?? atom.expression, isData);
        break;
    }
    if (!result) throw new Error('Unsupported ' + (isData ? 'data range' : 'class expression') + ': ' + kind);
    return term.negation === 'true' ?
      functionalCall(isData ? 'DataComplementOf' : 'ObjectComplementOf', [result]) : result;
  }

  return expression(node, data);
}
