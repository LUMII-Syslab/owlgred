const xsd = 'http://www.w3.org/2001/XMLSchema#';
const xsdString = xsd + 'string';
const langString = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#langString';
const valuePrefix = '@owlgred:rdf ';
const absoluteIri = value => typeof value==='string' && /^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>{}"]+$/u.test(value);

const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL = 'http://www.w3.org/2002/07/owl#';
const standardAnnotationNames = {
  label: RDFS + 'label',
  comment: RDFS + 'comment',
  seealso: RDFS + 'seeAlso',
  isdefinedby: RDFS + 'isDefinedBy',
  backwardcompatiblewith: OWL + 'backwardCompatibleWith',
  deprecated: OWL + 'deprecated',
  incompatiblewith: OWL + 'incompatibleWith',
  priorversion: OWL + 'priorVersion',
  versioninfo: OWL + 'versionInfo',
  versioniri: OWL + 'versionIRI',
  date: 'http://purl.org/dc/elements/1.1/date'
};

export function standardAnnotationIri(name) {
  const alias = typeof name==='string' && name.trim().toLowerCase();
  return alias && Object.hasOwn(standardAnnotationNames,alias) ? standardAnnotationNames[alias] : null;
}

export function connectedAnnotationTerm(term) {
  if (term?.termType==='NamedNode' && absoluteIri(term.value)) return {termType:'NamedNode',value:term.value};
  if (term?.termType!=='Literal' || typeof term.value!=='string' || term.direction) return null;
  const language = (term.language || '').toLowerCase();
  const datatype = term.datatype?.value || term.datatype || (language ? langString : xsdString);
  if (!absoluteIri(datatype) || (language && (!/^[a-z]+(?:-[a-z0-9]+)*$/i.test(language) ||
      datatype!==langString)) || (!language && datatype===langString)) return null;
  return {termType:'Literal',value:term.value,language,datatype};
}

export function connectedAnnotationIdentity(term) {
  const value = connectedAnnotationTerm(term);
  return value && JSON.stringify(value);
}

export function decodeConnectedAnnotationValue(input, language) {
  if (typeof input!=='string') return null;
  const lang = String(language ?? '').trim().replace(/^@/,'');
  if (input.startsWith(valuePrefix) && !lang) {
    try {
      const term = connectedAnnotationTerm(JSON.parse(input.slice(valuePrefix.length)));
      if (term) return term;
    } catch { /* Older stored values can be ordinary text. */ }
  }
  return connectedAnnotationTerm({termType:'Literal',value:input,language:lang});
}

export function encodeConnectedAnnotationValue(term) {
  const value = connectedAnnotationTerm(term);
  if (!value) return null;
  if (value.termType==='NamedNode') return {
    input:valuePrefix+JSON.stringify(value), display:'Value: <'+value.value+'>', language:''
  };
  if ((!value.language && value.datatype!==xsdString) || !value.value || value.value.startsWith(valuePrefix))
    return {input:valuePrefix+JSON.stringify(value),language:'',
      display:'Value: '+JSON.stringify(value.value)+(value.language?'@'+value.language:
        value.datatype===xsdString?'':'^^'+(value.datatype.startsWith(xsd)
          ? 'xsd:'+value.datatype.slice(xsd.length) : '<'+value.datatype+'>'))};
  return {input:value.value,display:'Value: "'+value.value+'"',language:value.language};
}

export function connectedAnnotationExportValue(input, language) {
  const term = decodeConnectedAnnotationValue(input,language);
  if (!term) return null;
  if (term.termType==='NamedNode') return {value:{IRI:term.value},language:''};
  return {value:{value:term.value,
    ...(!term.language && term.datatype!==xsdString ? {type:term.datatype} : {})},language:term.language};
}

export function connectedAnnotationVisible(bucket, settings, existing = false) {
  if (bucket==='classes') {
    const graph = settings.showClassAnnotationsType_graph;
    return settings.showClasses!==false && settings.showClassAnnotations!==false &&
      (graph===true || (graph!==false && existing));
  }
  const graph = settings.showIndividualAnnotationType_graph;
  return settings.showIndividuals!==false && settings.showIndividualsType_object!==false &&
    settings.showIndividualAnnotations!==false && settings.showSameIndividualsType_class_list!==true &&
    settings.showSameIndividualsType_object_list!==true &&
    (graph===true || (graph!==false && existing));
}

// Only repair the malformed two-point route written by the first connected
// Annotation sync. Imported and manually drawn routes have different IDs.
export function hasLegacyAnnotationRoute(boxId, connector) {
  const points = connector?.points;
  return /^owlgred-annotation-[a-f0-9]{64}(?:-\d+)?$/.test(boxId) &&
    connector.elementId===boxId.replace('owlgred-annotation-', 'owlgred-connector-') &&
    connector.style?.lineType==='Orthogonal' && Array.isArray(points) && points.length===4 &&
    points.every(Number.isFinite) && points[0]!==points[2] && points[1]!==points[3];
}
