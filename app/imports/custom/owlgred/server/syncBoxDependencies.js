export const DELETABLE_BOX_TYPES = Object.freeze({
  classes: 'Class', individuals: 'Object', annotationProperties: 'AnnotationProperty',
  dataTypes: 'DataType', objectProperties: 'ObjectProperty', dataProperties: 'DataProperty'
});

/**
 * Physical non-edge dependencies can be stored on other owners. Recognize
 * full IRIs and the candidate's aliases in root/nested input and display.
 * An ambiguous textual match is evidence for Review. An unrelated box Name
 * can legitimately use the same IRI in another OWL role.
 */
export function boxDeletionTextMatcher(iri, prefixes, boxType) {
  const aliases = [iri];
  const builtin = {
    rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
    rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
    owl: 'http://www.w3.org/2002/07/owl#',
    xsd: 'http://www.w3.org/2001/XMLSchema#'
  };
  for (const [prefix, base] of Object.entries({...builtin, ...prefixes})) {
    if (typeof base !== 'string' || !base || !iri.startsWith(base) || iri === base) continue;
    const local = iri.slice(base.length);
    aliases.push(prefix === '' || prefix === ':' ? local : `${prefix}:${local}`);
    if (prefix === '' || prefix === ':') aliases.push(':' + local);
  }
  if (iri.startsWith(builtin.xsd)) aliases.push(iri.slice(builtin.xsd.length));
  const otherShortNames = {
    [builtin.rdf + 'PlainLiteral']: 'PlainLiteral',
    [builtin.rdf + 'XMLLiteral']: 'XMLLiteral',
    [builtin.rdfs + 'Literal']: 'Literal',
    [builtin.rdfs + 'comment']: 'Comment',
    [builtin.owl + 'real']: 'real',
    [builtin.owl + 'rational']: 'rational'
  };
  if (Object.hasOwn(otherShortNames, iri)) aliases.push(otherShortNames[iri]);
  if (iri === builtin.rdfs + 'label') aliases.push('label', 'Label');
  const escaped = [...new Set(aliases)].map(alias =>
    alias.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
  const token = new RegExp(`(?:^|[^\\p{L}\\p{N}_.:/#%~-])(?:${escaped.join('|')})(?=$|[^\\p{L}\\p{N}_.:/#%~-])`, 'u');
  const visit = cell => {
    if (typeof cell === 'string') return token.test(cell);
    if (cell == null || typeof cell !== 'object') return false;
    return Object.entries(cell).some(([key, value]) =>
      !['_id', 'style', 'styleId'].includes(key) && visit(value));
  };
  const otherNamedType = new Set(Object.values(DELETABLE_BOX_TYPES).filter(type => type !== boxType));
  return (graphic, row) => {
    if (graphic?.elementTypeName === 'Namespaces' &&
        ['Dafault Namespace', 'Namespaces declarations'].includes(row.name)) return false;
    if (row.name === 'Name' && graphic?.type === 'Box' && otherNamedType.has(graphic.elementTypeName))
      return visit(row.subCompartments);
    return [row.input, row.value, row.subCompartments].some(visit);
  };
}

