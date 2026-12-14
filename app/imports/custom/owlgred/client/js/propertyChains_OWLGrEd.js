import { propertyRelationStatementKey } from './propertyDisjointness_OWLGrEd.js';

const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const OWL = 'http://www.w3.org/2002/07/owl#';
export const PROPERTY_CHAIN_AXIOM = OWL+'propertyChainAxiom';
const absolute = value=>typeof value==='string' && /^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/u.test(value);
const named = term=>term?.termType==='NamedNode' && absolute(term.value);
const resource = term=>named(term) || term?.termType==='BlankNode';

export function propertyChainIdentity(chain) {
  if (!Array.isArray(chain) || chain.length<2 || chain.some(member=>!absolute(member?.iri) ||
      ![null,undefined,true,false,'true','false'].includes(member.inverse))) return null;
  return JSON.stringify(chain.map(member=>[member.iri,member.inverse===true || member.inverse==='true']));
}

export function decodePropertyListCell(cell, resolveName, identityOf = propertyChainIdentity) {
  const decoded = [];
  for (const raw of [cell?.value,cell?.input]) {
    let parts;
    try { parts = Array.isArray(raw) ? raw : JSON.parse(raw); }
    catch { continue; } // The other cell may contain the JSON and this one the display text.
    if (!Array.isArray(parts)) continue;
    const chain = [];
    for (const part of parts) {
      const children = Array.isArray(part?.subCompartments) ? part.subCompartments : [];
      const property = children.find(child=>child?.name==='Property');
      const inverse = children.find(child=>['Inverse','InverseOf'].includes(child?.name));
      let name = typeof part==='string' ? part :
        part?.iri ?? part?.value ?? property?.value ?? property?.input ?? part?.input;
      const flag = part?.inverse ?? ((inverse?.input ?? '')!=='' ? inverse.input : inverse?.value) ??
        part?.Inverse?.value ?? part?.Inverse?.input;
      if (flag!=null && ![true,false,'true','false',''].includes(flag)) return null;
      const shorthand = typeof name==='string' && name.trim().match(/^inv\s*\(\s*(.*?)\s*\)$/i);
      if (shorthand) name = shorthand[1];
      chain.push({iri:resolveName(name),inverse:!!shorthand || flag===true || flag==='true'});
    }
    const identity = identityOf(chain);
    if (!identity || decoded.length && identity!==decoded[0].identity) return null;
    decoded.push({chain,identity});
  }
  return decoded[0]?.chain ?? null;
}

export { decodePropertyListCell as decodePropertyChainCell };

function readPropertyList(head, objects) {
  const seen = new Set(), members = [];
  let cell = head;
  while (resource(cell) && cell.value!==RDF+'nil') {
    const key = JSON.stringify([cell.termType,cell.value]);
    if (seen.has(key)) return null;
    seen.add(key);
    const first = objects(cell,RDF+'first'), rest = objects(cell,RDF+'rest');
    if (first.length!==1 || rest.length!==1) return null;
    const item = first[0];
    const inverse = item?.termType==='BlankNode' ? objects(item,OWL+'inverseOf') : [];
    if (named(item)) members.push({iri:item.value,inverse:false});
    else if (inverse.length===1 && named(inverse[0])) members.push({iri:inverse[0].value,inverse:true});
    else return null;
    cell = rest[0];
  }
  return named(cell) && cell.value===RDF+'nil' ? members : null;
}

/** Index the list and inverse triples by RDF graph, then decode asserted roots. */
export function propertyListReader(quads) {
  const key = (node,p,graph)=>JSON.stringify([node?.termType,node?.value,p,graph?.termType,graph?.value]);
  const links = new Map();
  for (const row of quads) {
    const predicate = row.predicate?.value;
    if (![RDF+'first',RDF+'rest',OWL+'inverseOf'].includes(predicate)) continue;
    const id = key(row.subject,predicate,row.graph);
    if (!links.has(id)) links.set(id,[]);
    links.get(id).push(row.object);
  }
  return root=>readPropertyList(root.object,(node,p)=>links.get(key(node,p,root.graph)) ?? []);
}

/** Use the asserted RDF list when provenance exists. A partially parsed
 * list would describe a different OWL axiom if written to the diagram. */
export function projectPropertyChains(ontology) {
  const statements = new Map(), byProperty = new Map(), invalid = new Set();
  const isObject = iri=>!!ontology.objectProperties?.[iri] &&
    !ontology.dataProperties?.[iri] && !ontology.annotationProperties?.[iri];
  const add = (iri,chain,root) => {
    const identity = propertyChainIdentity(chain);
    const issue = !identity ? 'A property chain needs a complete ordered list of at least two named or inverse ObjectProperty operands' :
      !isObject(iri) || chain.some(member=>!isObject(member.iri)) ? 'Property chain operands and their owner must resolve to ObjectProperties' : null;
    if (root) statements.set(propertyRelationStatementKey(root),{iri,identity,issue});
    if (issue) { invalid.add(iri); return; }
    if (!byProperty.has(iri)) byProperty.set(iri,new Map());
    byProperty.get(iri).set(identity,chain);
  };
  if (Array.isArray(ontology.sourceRdfQuads)) {
    const readList = propertyListReader(ontology.sourceRdfQuads);
    for (const root of ontology.sourceRdfQuads) {
      if (root.predicate?.value!==PROPERTY_CHAIN_AXIOM) continue;
      const iri = named(root.subject) ? root.subject.value : null;
      add(iri,readList(root),root);
    }
  } else {
    for (const [iri,property] of Object.entries(ontology.objectProperties ?? {}))
      for (const chain of property.propertyChains ?? []) add(iri,chain);
  }
  return {statements,byProperty,invalid,ontology:{...ontology,objectProperties:Object.fromEntries(
    Object.entries(ontology.objectProperties ?? {}).map(([iri,property])=>
      [iri,{...property,propertyChains:[...(byProperty.get(iri)?.values() ?? [])]}]))}};
}
