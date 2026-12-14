const builtInDatatypes = new Set([
  'http://www.w3.org/2000/01/rdf-schema#Literal',
  ...['langString', 'dirLangString', 'PlainLiteral', 'XMLLiteral', 'HTML', 'JSON']
    .map(name => 'http://www.w3.org/1999/02/22-rdf-syntax-ns#' + name),
  'http://www.w3.org/2002/07/owl#real',
  'http://www.w3.org/2002/07/owl#rational'
]);

export function isBuiltInDatatype(iri) {
  return typeof iri === 'string' &&
    (iri.startsWith('http://www.w3.org/2001/XMLSchema#') || builtInDatatypes.has(iri));
}
