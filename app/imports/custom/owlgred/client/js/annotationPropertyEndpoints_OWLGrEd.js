const standardPrefixes = {
  rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
  rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
  owl: 'http://www.w3.org/2002/07/owl#',
  xsd: 'http://www.w3.org/2001/XMLSchema#'
};

const shortRangeDatatypes = new Set([
  'anyURI', 'base64Binary', 'boolean', 'byte', 'date', 'dateTime',
  'dateTimeStamp', 'decimal', 'double', 'duration', 'ENTITY', 'ENTITIES',
  'float', 'gDay', 'gMonth', 'gMonthDay', 'gYear', 'gYearMonth',
  'hexBinary', 'ID', 'IDREF', 'IDREFS', 'int', 'integer', 'language',
  'long', 'Name', 'NCName', 'negativeInteger', 'NMTOKEN', 'NMTOKENS',
  'nonNegativeInteger', 'nonPositiveInteger', 'normalizedString',
  'NOTATION', 'positiveInteger', 'QName', 'short', 'string', 'time',
  'token', 'unsignedByte', 'unsignedInt', 'unsignedLong', 'unsignedShort'
]);

const absoluteIri = /^[a-z][a-z0-9+.-]*:[^\s<>{}"]+$/i;

export function annotationPropertyEndpointInput(row, field) {
  const cell = row?.subCompartments?.[field]?.[field]?.[field];
  if (cell) return cell.input ?? cell.value;
  // Older diagrams can still have a scalar record under the new configuration.
  if (row?.input != null) return row.input;
  const prefix = field + ': ';
  return typeof row?.value === 'string' && row.value.startsWith(prefix)
    ? row.value.slice(prefix.length) : row?.value;
}

export function annotationPropertyEndpointIri(input, field, prefixes = {}) {
  const name = typeof input === 'string' ? input.trim() : '';
  if (!name || name.startsWith('_:')) return null;
  if (name.startsWith('<') && name.endsWith('>')) {
    const iri = name.slice(1, -1);
    return absoluteIri.test(iri) ? iri : null;
  }
  if (/^(?:[a-z][a-z0-9+.-]*:\/\/|urn:|file:|mailto:|tag:|did:)/i.test(name)) {
    return absoluteIri.test(name) ? name : null;
  }
  if (/[\s<>{}"]/.test(name)) return null;
  const colon = name.indexOf(':');
  const defaultNamespace = prefixes[''] || prefixes[':'];
  if (colon >= 0) {
    const prefix = name.slice(0, colon);
    const local = name.slice(colon + 1);
    const base = prefix === '' ? defaultNamespace
      : Object.hasOwn(prefixes, prefix) ? prefixes[prefix]
      : Object.hasOwn(standardPrefixes, prefix) ? standardPrefixes[prefix] : null;
    return typeof base === 'string' && base && local ? base + local : null;
  }
  if (name === 'Thing' || name === 'Nothing') return standardPrefixes.owl + name;
  if (field === 'Range') {
    if (shortRangeDatatypes.has(name)) return standardPrefixes.xsd + name;
    if (name === 'Literal') return standardPrefixes.rdfs + name;
    if (name === 'PlainLiteral' || name === 'XMLLiteral') return standardPrefixes.rdf + name;
    if (name === 'real' || name === 'rational') return standardPrefixes.owl + name;
  }
  return defaultNamespace ? defaultNamespace + name : null;
}

export function annotationPropertyEndpointName(iri, field, prefixes = {}) {
  if (typeof iri !== 'string' || !absoluteIri.test(iri)) return null;
  const namespaces = Object.entries({ '': prefixes[''] || prefixes[':'] || '', ...standardPrefixes, ...prefixes })
    .sort((a, b) => b[1].length - a[1].length);
  for (const [prefix, base] of namespaces) {
    if (!base || !iri.startsWith(base)) continue;
    const local = iri.slice(base.length);
    if (!/^[\p{L}\p{N}_][\p{L}\p{N}\p{M}_.-]*$/u.test(local)) continue;
    const name = prefix && prefix !== ':' ? prefix + ':' + local : local;
    if (annotationPropertyEndpointIri(name, field, prefixes) === iri) return name;
    if ((!prefix || prefix === ':') && annotationPropertyEndpointIri(':' + local, field, prefixes) === iri) {
      return ':' + local;
    }
  }
  return '<' + iri + '>';
}
