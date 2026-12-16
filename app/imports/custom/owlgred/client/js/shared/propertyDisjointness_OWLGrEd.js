const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL = 'http://www.w3.org/2002/07/owl#';
const arrayOrEmpty = value=>Array.isArray(value)?value:[];
const objectOrEmpty = value=>value && typeof value==='object' && !Array.isArray(value)?value:{};
const isAbsoluteIri = value=>typeof value==='string' && /^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/u.test(value);

export const propertyPairKey = (bucket,a,b) => JSON.stringify([bucket,...[a,b].sort()]);
export const subPropertyPairKey = (bucket,sub,sup) => JSON.stringify([bucket,sub,sup]);
const rdfTermId = term => JSON.stringify([term?.termType || 'DefaultGraph',term?.value || '']);
export const propertyRelationStatementKey = quad => JSON.stringify(
  [quad.subject,quad.predicate,quad.object,quad.graph].map(rdfTermId));

const propertyBuckets = ['objectProperties','dataProperties'];

function propertyKind(ontology,iri) {
  const kinds = propertyBuckets.filter(bucket=>Object.hasOwn(ontology[bucket] ?? {},iri));
  return kinds.length===1 && !ontology.annotationProperties?.[iri] ? kinds[0] : null;
}

export function withNamedPropertyPairs(ontology,field,pairs) {
  const projected = {...ontology};
  const buckets = field==='inverseOf' ? ['objectProperties'] : propertyBuckets;
  for (const bucket of buckets) {
    projected[bucket] = Object.fromEntries(Object.entries(objectOrEmpty(ontology[bucket])).map(([iri,property])=>
      [iri,{...property,[field]:[]}]));
  }
  for (const {bucket,members:[a,b]} of pairs) {
    projected[bucket][a][field].push(b);
    if (field!=='superProperties') projected[bucket][b][field].push(a);
  }
  return projected;
}

export const INVERSE_OF = OWL+'inverseOf';

/** Only asserted named inverse pairs can be assigned to Name and NameInv.
 * An inverse expression used inside another axiom is handled by that axiom. */
export function projectPropertyInverses(ontology) {
  const pairs = new Map(), statements = new Map(), invalid = new Set();
  const add = (a,b,root) => {
    const issue = !isAbsoluteIri(a) || !isAbsoluteIri(b)
      ? 'An inverse Association needs two named ObjectProperties'
      : propertyKind(ontology,a)!=='objectProperties' || propertyKind(ontology,b)!=='objectProperties'
        ? 'Both inverse operands must resolve to ObjectProperties'
        : a===b ? 'A self-inverse property has no distinct NameInv role' : null;
    const members = issue ? [] : [a,b].sort();
    if (root) statements.set(propertyRelationStatementKey(root),{members,issue});
    if (issue) {
      for (const iri of [a,b].filter(Boolean)) invalid.add(iri);
      return;
    }
    const bucket = 'objectProperties';
    pairs.set(propertyPairKey(bucket,a,b),{bucket,members});
  };
  if (Array.isArray(ontology.sourceRdfQuads)) {
    for (const root of ontology.sourceRdfQuads) {
      if (root.predicate?.value!==INVERSE_OF || root.subject?.termType==='BlankNode') continue;
      add(root.subject?.termType==='NamedNode' ? root.subject.value : null,
        root.object?.termType==='NamedNode' ? root.object.value : null,root);
    }
  } else {
    for (const [iri,property] of Object.entries(objectOrEmpty(ontology.objectProperties)))
      for (const peer of arrayOrEmpty(property.inverseOf)) add(iri,peer);
  }
  return {ontology:withNamedPropertyPairs(ontology,'inverseOf',pairs.values()),pairs,statements,invalid};
}

/** Retain the asserted child-to-parent direction of each named property axiom. */
export function projectPropertyHierarchy(ontology) {
  const pairs = new Map(), statements = new Map(), issues = [];
  const add = (sub,sup,root) => {
    const bucket = propertyKind(ontology,sub);
    if (!bucket && ontology.annotationProperties?.[sub] && ontology.annotationProperties?.[sup] &&
        !propertyBuckets.some(kind=>ontology[kind]?.[sub] || ontology[kind]?.[sup])) return;
    const issue = !isAbsoluteIri(sub) || !isAbsoluteIri(sup)
      ? 'Subproperty axioms require named operands for synchronization'
      : !bucket || bucket!==propertyKind(ontology,sup)
        ? 'Subproperty operands must resolve to one common ObjectProperty or DataProperty kind'
        : null;
    const members = [sub,sup];
    if (root) statements.set(propertyRelationStatementKey(root),{bucket,members,issue});
    if (issue) issues.push(issue);
    else if (sub!==sup) pairs.set(subPropertyPairKey(bucket,sub,sup),{bucket,members});
  };
  if (Array.isArray(ontology.sourceRdfQuads)) {
    for (const quad of ontology.sourceRdfQuads) {
      const {subject,predicate,object} = quad;
      if (predicate?.value===RDFS+'subPropertyOf') add(
        subject?.termType==='NamedNode' ? subject.value : null,
        object?.termType==='NamedNode' ? object.value : null,quad);
    }
  } else {
    for (const bucket of propertyBuckets) {
      for (const [iri,property] of Object.entries(objectOrEmpty(ontology[bucket]))) {
        for (const peer of arrayOrEmpty(property.superProperties)) add(iri,peer);
      }
    }
  }
  return {ontology:withNamedPropertyPairs(ontology,'superProperties',pairs.values()),pairs,statements,issues};
}

/** Collect asserted named equivalences. The planner uses their connected
 * components for comparison. Only asserted pairs go into drawing payloads.
 */
export function projectPropertyEquivalence(ontology) {
  const pairs = new Map(), statements = new Map(), issues = [];
  const add = (a,b,root) => {
    const bucket = propertyKind(ontology,a);
    const issue = !isAbsoluteIri(a) || !isAbsoluteIri(b)
      ? 'Property equivalence requires named ObjectProperty or DataProperty operands' :
      !bucket || bucket!==propertyKind(ontology,b)
        ? 'Equivalent properties must resolve to one common ObjectProperty or DataProperty kind' : null;
    const members = issue ? [] : [a,b].sort();
    if (root) statements.set(propertyRelationStatementKey(root),{bucket,members,issue});
    if (issue) issues.push(issue);
    else if (a!==b) pairs.set(propertyPairKey(bucket,a,b),{bucket,members});
  };
  for (const quad of arrayOrEmpty(ontology.sourceRdfQuads)) {
    const {subject,predicate,object} = quad;
    if (predicate?.value===OWL+'equivalentProperty') add(
      subject?.termType==='NamedNode' ? subject.value : null,
      object?.termType==='NamedNode' ? object.value : null,quad);
  }
  for (const bucket of propertyBuckets) {
    for (const [iri,property] of Object.entries(objectOrEmpty(ontology[bucket]))) {
      if (propertyKind(ontology,iri)!==bucket) continue;
      for (const peer of arrayOrEmpty(property.equivalentProperties)) add(iri,peer);
    }
  }
  return {ontology:withNamedPropertyPairs(ontology,'equivalentProperties',pairs.values()),pairs,statements,issues};
}

/** Project only verified named OWL property pairs. Keep the original RDF
 * statements and annotation provenance intact for the axiom inventory.
 */
export function projectPropertyDisjointness(ontology) {
  const source = arrayOrEmpty(ontology.sourceRdfQuads);
  const pairs = new Map(), statements = new Map(), issues = [];
  const kindOf = iri => propertyKind(ontology,iri);
  const add = (members, root) => {
    const bucket = kindOf(members[0]);
    const problem = members.length<2 || !members.every(isAbsoluteIri) || new Set(members).size!==members.length
      ? 'Distinct, named property operands and a complete RDF list are required' :
      !bucket || members.some(iri=>kindOf(iri)!==bucket)
        ? 'Disjoint properties must resolve to one common ObjectProperty or DataProperty kind' : null;
    if (root) statements.set(propertyRelationStatementKey(root),{bucket,members,issue:problem});
    if (problem) {
      issues.push(problem);
      return;
    }
    const names = members.slice().sort();
    for (const [index,a] of names.entries()) {
      for (const b of names.slice(index+1)) pairs.set(propertyPairKey(bucket,a,b),{bucket,members:[a,b]});
    }
  };
  const roots = [], lists = new Map();
  for (const quad of source) {
    const {subject,predicate,object,graph} = quad;
    const p = predicate?.value;
    if (p===OWL+'propertyDisjointWith') {
      add(subject?.termType==='NamedNode' && object?.termType==='NamedNode' ? [subject.value,object.value] : [],quad);
    }
    if (p===RDF+'type' && object?.value===OWL+'AllDisjointProperties') roots.push(quad);
    if (![OWL+'members',RDF+'first',RDF+'rest'].includes(p)) continue;
    const key = JSON.stringify([rdfTermId(subject),rdfTermId(graph),p]);
    if (!lists.has(key)) lists.set(key,[]);
    lists.get(key).push(object);
  }
  for (const root of roots) {
    const get = (term,p) => lists.get(JSON.stringify([rdfTermId(term),rdfTermId(root.graph),p])) ?? [];
    const heads = get(root.subject,OWL+'members');
    let node = heads[0];
    const seen = new Set(), names = [];
    while (heads.length===1 && ['BlankNode','NamedNode'].includes(node?.termType) &&
        node.value!==RDF+'nil' && !seen.has(rdfTermId(node))) {
      seen.add(rdfTermId(node));
      const first=get(node,RDF+'first'), rest=get(node,RDF+'rest');
      if (first.length!==1 || first[0]?.termType!=='NamedNode' || rest.length!==1) break;
      names.push(first[0].value);
      node=rest[0];
    }
    add(heads.length===1 && node?.termType==='NamedNode' && node.value===RDF+'nil' ? names : [],root);
  }
  // Some callers supply a normalized model without RDF provenance.
  if (!roots.length) for (const members of arrayOrEmpty(ontology.allDisjointProperties)) add(arrayOrEmpty(members));
  for (const bucket of propertyBuckets) {
    for (const [iri,property] of Object.entries(objectOrEmpty(ontology[bucket]))) {
      for (const peer of arrayOrEmpty(property.disjointProperties)) {
        if (kindOf(iri)===bucket && kindOf(peer)===bucket && iri!==peer && [iri,peer].every(isAbsoluteIri)) {
          const names=[iri,peer].sort();
          pairs.set(propertyPairKey(bucket,...names),{bucket,members:names});
        }
      }
    }
  }
  return {ontology:withNamedPropertyPairs(ontology,'disjointProperties',pairs.values()),pairs,statements,issues};
}
