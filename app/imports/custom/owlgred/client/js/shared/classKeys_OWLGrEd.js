import { decodePropertyListCell, propertyListReader } from './propertyChains_OWLGrEd.js';
import { propertyRelationStatementKey } from './propertyDisjointness_OWLGrEd.js';

export const HAS_KEY = 'http://www.w3.org/2002/07/owl#hasKey';
const absolute = value=>typeof value==='string' && /^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/u.test(value);

export function classKeyIdentity(items) {
  if (!Array.isArray(items) || !items.length || items.some(item=>!absolute(item?.iri) ||
      ![null,undefined,true,false,'true','false'].includes(item.inverse))) return null;
  const members = items.map(item=>JSON.stringify([item.iri,item.inverse===true || item.inverse==='true']));
  return JSON.stringify([...new Set(members)].sort());
}

export function decodeClassKeyCell(cell, resolveName) {
  return decodePropertyListCell(cell,resolveName,classKeyIdentity);
}

/** Use the complete asserted key when RDF provenance exists. A parsed
 * subset of a malformed list would express a different key. */
export function projectClassKeys(ontology) {
  const statements = new Map(), byClass = new Map(), invalid = new Set();
  const propertyKind = iri => {
    const object = !!ontology.objectProperties?.[iri], data = !!ontology.dataProperties?.[iri];
    if (ontology.annotationProperties?.[iri] || object===data) return null;
    return object ? 'object' : 'data';
  };
  const add = (iri,items,root) => {
    const identity = classKeyIdentity(items);
    const members = identity && items.map(item=>({
      iri:item.iri,inverse:item.inverse===true || item.inverse==='true',
      kind:propertyKind(item.iri) ?? (!root ? item.kind : null)
    }));
    const issue = !absolute(iri) || !ontology.classes?.[iri] || ontology.classes[iri].prefixed===''
      ? 'A key on an anonymous or unresolved Class has no verified sync owner'
      : !identity ? 'A key needs a complete RDF list with at least one ObjectProperty or DataProperty'
        : members.some(item=>root && !item.kind || item.inverse && item.kind==='data')
          ? 'Key members must resolve to ObjectProperties or DataProperties, with inverses only on ObjectProperties'
          : null;
    if (root) statements.set(propertyRelationStatementKey(root),{iri,identity,issue});
    if (issue) { invalid.add(iri); return; }
    if (!byClass.has(iri)) byClass.set(iri,new Map());
    byClass.get(iri).set(identity,members);
  };
  if (Array.isArray(ontology.sourceRdfQuads)) {
    const readList = propertyListReader(ontology.sourceRdfQuads);
    for (const root of ontology.sourceRdfQuads) {
      if (root.predicate?.value!==HAS_KEY) continue;
      add(root.subject?.termType==='NamedNode' ? root.subject.value : null,readList(root),root);
    }
  } else {
    for (const [iri,cls] of Object.entries(ontology.classes ?? {}))
      for (const items of Array.isArray(cls.keys) ? cls.keys : []) add(iri,items);
  }
  return {statements,byClass,invalid,ontology:{...ontology,classes:Object.fromEntries(
    Object.entries(ontology.classes ?? {}).map(([iri,cls])=>
      [iri,{...cls,keys:[...(byClass.get(iri)?.values() ?? [])]}]))}};
}
