import { buildImportAxiomInventory, classEnumerationLookup, classExpressionSetting, importAxiomInventoryOptions } from '../import/importAxiomInventory_OWLGrEd.js';
import { connectedAnnotationIdentity } from '../shared/connectedAnnotation_OWLGrEd.js';
import { projectPropertyDisjointness, projectPropertyEquivalence, projectPropertyHierarchy, projectPropertyInverses, propertyRelationStatementKey } from '../shared/propertyDisjointness_OWLGrEd.js';

import { classKeyIdentity, projectClassKeys } from '../shared/classKeys_OWLGrEd.js';
import { projectPropertyChains, propertyChainIdentity } from '../shared/propertyChains_OWLGrEd.js';

import {
  anonymousClassAxiomEvidence, anonymousClassAssertionIndex, anonymousSubclassAnnotationClaims,
  anonymousDisjointClassGroupEvidence, anonymousDisjointClassGroupHidden,
  axiomAnnotationRdfValue, normalizeClassExpression, projectAnonymousDisjointUnions, verifiedInverseRestrictionRows
} from './syncOntology_OWLGrEd.js';

const OWL = 'http://www.w3.org/2002/07/owl#';
const compare = values => JSON.stringify([...values].sort());
const named = term => term?.termType === 'NamedNode';

export function syncAxiomInventorySettings(settings = {}) {
  // Sync preserves omitted axioms by default. Explicit project choices also
  // apply to sync. Full import retains its existing default for hidden axioms.
  return {...settings,keepUnvisualizedAxioms:settings.keepUnvisualizedAxioms ?? true};
}

function annotationKey(axiom, root, members) {
  const {kind, bucket, owner, property, value} = axiom;
  const pair = [root.subject.value,root.object.value];
  switch (kind) {
    case 'SubPropertyOf':
      return bucket==='objectProperties' && pair.every(Boolean) &&
        named(root.subject) && named(root.object) ? ['SubObjectPropertyOf',...pair] : null;
    case 'SubClassOf':
    case 'ClassAssertion':
      return named(root.subject) && named(root.object) ? [kind,...pair] : null;
    case 'ObjectPropertyAssertion':
    case 'NegativeObjectPropertyAssertion':
      return owner && !owner.startsWith('_:') && named(value) ?
        ['ObjectAssertion',owner,property,value.value,kind.startsWith('Negative')] : null;
    case 'EquivalentClasses':
    case 'DisjointClasses':
    case 'SameIndividual':
    case 'DifferentIndividuals':
      if (members?.length >= 3 && ['DisjointClasses','DifferentIndividuals'].includes(kind))
        return [kind==='DisjointClasses'?'DisjointClasses':'DifferentIndivids',...members.slice().sort()];
      if (!named(root.subject) || !named(root.object)) return null;
      return [{EquivalentClasses:'EquivalentClass',DisjointClasses:'Disjoint',
        SameIndividual:'SameAsIndivid',DifferentIndividuals:'DifferentIndivid'}[kind],...pair.sort()];
    default: return null;
  }
}

function annotationSetting(axiom, settings, key) {
  const {kind,bucket} = axiom;
  const off = (...flags) => flags.find(flag=>settings[flag]===false);
  if (kind==='SubClassOf') return off('showClasses','showClassAnnotations','showSubclasses','showSubclassesType_graph');
  if (kind==='ClassAssertion') return off('showClasses','showIndividuals','showIndividualsType_object',
    'showIndividualAnnotations','showIndividualClassAssertions') ||
    (settings.showClassAssertionsType_graph!==true ? 'showClassAssertionsType_graph' : undefined);
  if (kind==='SubPropertyOf' && ['objectProperties','dataProperties'].includes(bucket)) {
    const family = bucket==='dataProperties' ? 'Data' : 'Object';
    return off(`show${family}Properties`,`show${family}PropertyAnnotations`,`show${family}PropertiesSub${family}Properties`);
  }
  if (key?.[0]==='ObjectAssertion') return off('showIndividuals','showIndividualsType_object','showIndividualAnnotations',
    key[4]?'showIndividualsNegativeObjectPropertyAssertions':'showIndividualsObjectPropertyAssertions');
  if (kind==='ComplementOf') return off('showClasses');
  if (kind==='EquivalentClasses' || kind==='DisjointClasses')
    return off('showClasses','show'+kind,'show'+kind+'Type_graph');
  if (kind==='SameIndividual' || kind==='DifferentIndividuals') {
    const name = kind==='SameIndividual' ? 'SameIndividuals' : kind;
    return off('showIndividuals','showIndividualsType_object','show'+name,'show'+name+'Type_graph');
  }
}

export function buildSyncAxiomInventory(ontology, settings, {
  diagram, datatypeName, legacyQualifiers, applied = [], reviewedEquivalentGroups = [], reviewedDifferentGroups = [],
  reviewedSameGroups = [], reviewedPropertyPairs = [], reviewedEquivalentPropertyPairs = [], reviewedSubPropertyPairs = []
} = {}) {
  settings = syncAxiomInventorySettings(settings);
  ontology = projectAnonymousDisjointUnions(ontology);
  const owners = diagram?._axiomAnnotationRows ?? {};
  const anonymousAssertions = anonymousClassAssertionIndex(ontology);
  const anonymousClassEvidence = anonymousClassAxiomEvidence(ontology,diagram);
  const anonymousSubclassClaims = anonymousSubclassAnnotationClaims(ontology,diagram);
  const disjointClassGroups = anonymousDisjointClassGroupEvidence(ontology,diagram);
  const disjointGroup = root=>disjointClassGroups.get(JSON.stringify(
    [root.subject.value,root.predicate.value,root.object.value,root.graph.value]));
  const assertedExpression = (axiom,root)=>anonymousAssertions.statement(axiom.owner,root.object.value,root.graph.value);
  const verifiedInverse = diagram && verifiedInverseRestrictionRows(diagram);
  const classEnumeration = classEnumerationLookup(ontology);
  const graphicalAssertions = new Map();
  for (const owner of diagram?._anonymousInstanceOf ?? []) {
    if (!graphicalAssertions.has(owner.iri)) graphicalAssertions.set(owner.iri,[]);
    graphicalAssertions.get(owner.iri).push(normalizeClassExpression(owner.text,diagram,true)?.text);
  }
  const disjointness = projectPropertyDisjointness(ontology);
  const equivalence = projectPropertyEquivalence(ontology);
  const hierarchy = projectPropertyHierarchy(ontology);
  const inverse = projectPropertyInverses(ontology);
  const representedInverses = new Set((diagram?._inverseAssociationOwners ?? [])
    .filter(owner=>owner.domainIri && owner.rangeIri && owner.forwardIri!==owner.inverseIri &&
      diagram?._diagramElements?.[owner.elementId]?.semanticKeyStatus==='unique')
    .map(owner=>compare([owner.forwardIri,owner.inverseIri])));
  const keys = projectClassKeys(ontology);
  const representedKeys = new Set((diagram?._classKeyOwners ?? [])
    .filter(owner=>diagram?._diagramElements?.[owner.elementId]?.semanticKeyStatus==='unique')
    .flatMap(owner=>owner.rows.map(row=>JSON.stringify([owner.iri,classKeyIdentity(row.items)]))));
  const chains = projectPropertyChains(ontology);
  const representedChains = new Set((diagram?._propertyChainOwners ?? [])
    .filter(owner=>!owner.ambiguous && diagram?._diagramElements?.[owner.elementId]?.semanticKeyStatus==='unique')
    .flatMap(owner=>owner.chains.map(chain=>JSON.stringify([owner.propertyIri,propertyChainIdentity(chain)]))));
  const groups = {
    EquivalentClasses:reviewedEquivalentGroups.map(members=>new Set(members)),
    DifferentIndivids:reviewedDifferentGroups.map(members=>new Set(members))
  };
  for (const graphic of Object.values(diagram?._diagramElements ?? {})) {
    if (!Object.hasOwn(groups,graphic?.elementTypeName)) continue;
    const key = graphic.semanticKey || graphic.candidateSemanticKey;
    if (key) groups[graphic.elementTypeName].push(new Set(JSON.parse(key).slice(3).map(member=>JSON.parse(member)[3])));
  }
  const identity = (iri,p,term)=>JSON.stringify([iri,p,term]);
  const connected = new Set((diagram?._connectedAnnotations ?? []).filter(record=>!record.ambiguous)
    .map(record=>identity(record.iri,record.p,connectedAnnotationIdentity(record.annotation))));
  for (const record of applied) if (record.field==='connectedAnnotation' && ['added','updated'].includes(record.status))
    connected.add(identity(record.iri,record.propertyIri,record.rdfValueIdentity));
  const forkDisjointness = [];
  for (const graphic of Object.values(diagram?._diagramElements ?? {})) {
    if (graphic.elementTypeName!=='GeneralizationToFork') continue;
    const fork=diagram._diagramElements[graphic.startElement];
    const rows=diagram._compartmentIndex?.[graphic.elementId]?.all?.filter(row=>row.name==='Disjoint') ?? [];
    if (fork?.elementTypeName!=='HorizontalFork' || fork.semanticKeyStatus!=='unique' || rows.length!==1 ||
        ![true,'true',1].includes(rows[0].input??rows[0].value)) continue;
    try {
      forkDisjointness.push(JSON.parse(fork.semanticKey).slice(4).map(key=>JSON.parse(key)[3]).sort());
    } catch { /* An unresolved fork stays in Review. */ }
  }
  for (const item of applied) if (item.field==='forkDefinition' && item.status==='updated' && item.disjoint)
    forkDisjointness.push(item.members);
  const sameAsGroups = Object.values(owners).filter(owner=>owner.type==='SameAsIndivids');
  const sameAsOwners = new Map();
  for (const owner of sameAsGroups) for (const pair of owner.pairs ?? []) {
    const id = compare(pair);
    if (!sameAsOwners.has(id)) sameAsOwners.set(id,[]);
    sameAsOwners.get(id).push(owner);
  }
  const classifyAnnotation = ({axiom,root,row,encoding,baseFlag,members,legacyQualifier}) => {
    if (axiom.anonymousClassGroup) {
      const match = disjointGroup(root);
      const flag = baseFlag || (settings.showClassAnnotations===false ? 'showClassAnnotations' : undefined);
      if (flag) return {flag};
      if (match?.pairProjection)
        return {reason:'Projected disjoint pairs have no exact group Annotation compartment'};
      const owner = diagram?._anonymousDisjointGroupAnnotationRows?.[match?.groupId];
      const annotation = axiomAnnotationRdfValue(row.predicate.value,row.object);
      if (owner && !owner.ambiguous && ['Inline','Annotations'].includes(encoding) && !annotation.unsupported &&
          owner.annotations.filter(value=>value.p===annotation.p && value.v===annotation.v &&
            (value.lang || '')===(annotation.lang || '')).length===1) return {};
      return {reason:'No verified Annotation row for the anonymous DisjointClasses group'};
    }
    if (axiom.anonymousClassAxiom) {
      const flag = baseFlag || (settings.showClassAnnotations===false ? 'showClassAnnotations' : undefined) ||
        (axiom.kind==='SubClassOf' && settings.showSubclassesType_graph===false ? 'showSubclassesType_graph' : undefined);
      if (flag) return {flag};
      const source = anonymousSubclassClaims.get(JSON.stringify(axiom.anonymousClassAxiom.statement));
      const annotation = axiomAnnotationRdfValue(row.predicate.value,row.object);
      if (source && encoding==='Annotations' && !annotation.unsupported &&
          source.owner.annotations.filter(value=>value.p===annotation.p && value.v===annotation.v &&
            (value.lang || '')===(annotation.lang || '')).length===1) return {};
      return {reason:'No verified Annotation row for the anonymous class axiom'};
    }
    if (encoding==='Nested') return {reason:'Nested annotation has no sync representation'};
    if (legacyQualifier || encoding==='AssertionRdf12' || encoding==='PropertyRdf12' ||
        axiom.kind==='PropertyQualifier')
      return {reason:'Qualifier synchronization is not implemented'};
    if (axiom.kind==='DisjointClasses' && axiom.enumeration) {
      const flag = baseFlag || (settings.showClassAnnotations===false ? 'showClassAnnotations' : undefined);
      return flag ? {flag} : {reason:'Disjoint enumeration rows have no exact sync axiom Annotation compartment'};
    }
    if (axiom.kind==='ClassAssertion' && root.object.termType==='BlankNode') {
      const flag = baseFlag || (settings.showIndividualAnnotations===false ? 'showIndividualAnnotations' : undefined);
      return flag ? {flag} : {reason:'Anonymous class assertions have no exact sync axiom Annotation compartment'};
    }
    if (axiom.kind==='InverseObjectProperties') {
      const flag = baseFlag || (settings.showObjectPropertyAnnotations===false ? 'showObjectPropertyAnnotations' : undefined);
      return flag ? {flag} : {reason:'Shared Association ends have no exact inverse-axiom Annotation compartment'};
    }
    if (axiom.kind==='HasKey') {
      const flag = baseFlag || (settings.showClassAnnotations===false ? 'showClassAnnotations' : undefined);
      return flag ? {flag} : {reason:'Class keys have no exact axiom Annotation compartment'};
    }
    if (axiom.kind==='PropertyChain') {
      const flag = baseFlag || (settings.showObjectPropertyAnnotations===false ? 'showObjectPropertyAnnotations' : undefined);
      return flag ? {flag} : {reason:'Property chains have no exact axiom Annotation compartment'};
    }
    if (axiom.kind==='DisjointProperties')
      return baseFlag ? {flag:baseFlag} : {reason:'Disjoint property pairs have no exact axiom Annotation compartment'};
    if (axiom.kind==='EquivalentProperties')
      return baseFlag ? {flag:baseFlag} : {reason:'Equivalent property pairs have no exact axiom Annotation compartment'};
    const key = annotationKey(axiom,root,members);
    const owner = key && owners[JSON.stringify(key)];
    const sameAs = key?.[0]==='SameAsIndivid' ? sameAsOwners.get(compare(key.slice(1))) ?? [] : [];
    if (key?.[0]==='SameAsIndivid' && !owner &&
        reviewedSameGroups.some(group=>key.slice(1).every(iri=>group.includes(iri)))) {
      const flag = settings.showIndividualAnnotations===false ? 'showIndividualAnnotations' :
        annotationSetting(axiom,settings,key) || baseFlag;
      return flag ? {flag} : {reason:'The identity annotation has no verified owner on the SameAsIndivids group'};
    }
    // A competing owner stays in Review. Only known representation limits
    // and display settings are inventory classifications.
    if (owner?.ambiguous || sameAs.some(item=>item.ambiguous) || sameAs.length > 1 ||
        (owner && sameAs.length)) return {};
    if (!owner && (key?.[0]==='Disjoint' || key?.[0]==='DisjointClasses') && forkDisjointness.some(members=>
      key.slice(1).every(iri=>members.includes(iri)) && (key[0]==='Disjoint' || members.length===key.length-1)))
      return {reason:'Disjointness marked on a HorizontalFork has no axiom Annotation row'};
    if (axiom.kind==='SubPropertyOf' && ['objectProperties','dataProperties'].includes(axiom.bucket)) {
      const flag = annotationSetting(axiom,settings,key);
      const statement = hierarchy.statements.get(propertyRelationStatementKey(root));
      if (flag) return {flag};
      if (statement?.issue) return {reason:statement.issue};
      if (axiom.bucket==='dataProperties')
        return {reason:'SubDataPropertyOf annotations have no exact exportable axiom Annotation compartment'};
      if (!owner) return {reason:'SubObjectPropertyOf annotations have no sync placement on Associations or Class Attributes'};
    }
    if (key?.[0]==='EquivalentClass' && !owner &&
        groups.EquivalentClasses.some(members=>key.slice(1).every(iri=>members.has(iri)))) {
      const flag = annotationSetting(axiom,settings,key) || baseFlag;
      return flag ? {flag} : {reason:'A binary equivalence annotation has no exact owner on a standalone EquivalentClasses group'};
    }
    if (key?.[0]==='DifferentIndivid' || key?.[0]==='DifferentIndivids') {
      const flag = settings.showIndividualAnnotations===false ? 'showIndividualAnnotations' :
        key[0]==='DifferentIndivids' && !owner && settings.showDifferentIndividualsGraphicsGroupAsBoxes===false
          ? 'showDifferentIndividualsGraphicsGroupAsBoxes' : annotationSetting(axiom,settings,key) || baseFlag;
      if (flag) return {flag};
      if (!owner && key[0]==='DifferentIndivid' &&
          groups.DifferentIndivids.some(members=>key.slice(1).every(iri=>members.has(iri))))
        return {reason:'A binary distinctness annotation has no exact owner on a standalone DifferentIndivids group'};
      if (!owner && key[0]==='DifferentIndivids' &&
          reviewedDifferentGroups.some(group=>compare(group)===compare(key.slice(1))))
        return {reason:'The annotated AllDifferent axiom has no exact standalone group owner'};
    }
    if (!key && axiom.kind!=='ComplementOf') return {reason:'Axiom annotation has no supported sync representation'};
    const value = row.object;
    const configured = ['SubClassOf','ClassAssertion','SubObjectPropertyOf','ObjectAssertion','SameAsIndivid','DifferentIndivids'].includes(key?.[0]);
    if (value.termType==='BlankNode' || value.termType==='Quad' || value.direction ||
        (value.termType==='Literal' && !value.value) ||
        (!configured && (value.termType!=='Literal' ||
          (!value.language && value.datatype.value!=='http://www.w3.org/2001/XMLSchema#string'))))
      return {reason:'The axiom annotation value has no supported sync representation'};
    const groupFlag = sameAs.length && ['showIndividualAnnotations','showSameIndividualsGraphicsGroupAsBoxes']
      .find(flag=>settings[flag]===false);
    const disjointFlag = key?.[0]==='DisjointClasses' && (settings.showClassAnnotations===false
      ? 'showClassAnnotations' : !owner && settings.showDisjointClassesGraphicsGroupAsBoxes===false
        ? 'showDisjointClassesGraphicsGroupAsBoxes' : undefined);
    const flag = groupFlag || disjointFlag || annotationSetting(axiom,settings,key) || baseFlag;
    return flag ? {flag} : {};
  };
  const classifyAxiom = ({axiom,root,flag,issue}) => {
    if (axiom.anonymousClassGroup) {
      const match = disjointGroup(root);
      if (!match?.pairProjection) {
        const hidden = anonymousDisjointClassGroupHidden(settings,match);
        return {flag:hidden,issue:hidden || match?.status==='matched' ? undefined :
          issue ?? 'An anonymous DisjointClasses group has no unique saved box with all of its operands'};
      }
    }
    if (axiom.anonymousClassAxiom) {
      const evidence = anonymousClassEvidence(axiom.kind,axiom.anonymousClassAxiom);
      if (!evidence) return {flag:undefined,issue:'The anonymous class operands could not be resolved exactly'};
      const family = {SubClassOf:'showSubclasses',EquivalentClasses:'showEquivalentClasses',
        DisjointClasses:'showDisjointClasses'}[axiom.kind];
      const graph = family+'Type_graph', text = family+'Type_text';
      const hidden = ['showClasses',family,...(evidence.restriction ? ['showPropertyRestrictions'] : []),
        ...(evidence.dataValue ? ['showDataProperties'] : [])].find(name=>settings[name]===false) ||
        (settings[graph]===false && settings[text]!==true ? graph : undefined);
      if (hidden) return {flag:hidden,issue:undefined};
      const verified = settings[graph]!==false && evidence.placements?.graph===1 ||
        settings[text]!==false && evidence.placements?.text===1;
      return {flag:undefined,issue:verified ? undefined : 'No unique saved representation of the anonymous class axiom'};
    }
    if (axiom.kind==='AnnotationAssertion' && connected.has(
        identity(axiom.owner,axiom.property,connectedAnnotationIdentity(root.object))))
      return {issue:undefined,flag:undefined};
    // Sync supports these version annotations through the ontology
    // metadata writer. The full import classifier describes older routes.
    if (root.predicate.value===OWL+'versionIRI' && named(root.object) && named(root.subject))
      return {issue:undefined,projection:undefined,flag:settings.showOntoAnnotations===false?'showOntoAnnotations':undefined};
    if (axiom.kind==='PropertyQualifier') return {issue:'Qualifier synchronization is not implemented'};
    if (axiom.kind==='DisjointProperties' || axiom.kind==='EquivalentProperties') {
      const equivalent = axiom.kind==='EquivalentProperties';
      const property = (equivalent ? equivalence : disjointness).statements.get(propertyRelationStatementKey(root));
      if (property?.issue) return {issue:property.issue,flag:undefined};
      const reviewed = equivalent ? reviewedEquivalentPropertyPairs : reviewedPropertyPairs;
      if (!flag && property && reviewed.some(pair=>pair.bucket===property.bucket &&
        pair.members.every(iri=>property.members.includes(iri))))
        return {issue:equivalent ? 'An equivalent property pair has no approved graphical placement' :
          'A disjoint property pair has no verified visible owner'};
      return {flag,issue};
    }
    if (axiom.kind==='DatatypeDefinition' &&
        settings.showAsClassifiers===true && settings.showAsClassifiersDataTypes===true &&
        /^\(\{\s*"/u.test(ontology.dataTypes?.[axiom.owner]?.canonicalDefinition ??
          ontology.dataTypes?.[axiom.owner]?.definitionExpression ?? ''))
      return {issue:'Datatype Classifier Values are not synchronized'};
    if (axiom.kind==='ObjectPropertyAssertion' && named(axiom.value) && axiom.owner===axiom.value.value)
      return {issue:'Self-referencing object assertion lines are not synchronized'};
    if (axiom.anonymousDisjointUnion) {
      const projection = axiom.anonymousDisjointUnion.projection;
      if (!projection) return {flag:undefined,issue};
      const hidden = ['showClasses','showEquivalentClasses','showDisjointClasses',
        ...(projection.hasRestriction ? ['showPropertyRestrictions'] : [])].find(name=>settings[name]===false);
      if (hidden) return {flag:hidden,issue:undefined};
      if (projection.anonymous.length>1 || !diagram) return {flag,issue};
      const classes = diagram.classes ?? {};
      const equivalent = classes[axiom.owner]?.equivalentClassExpressions?.some(row=>
        normalizeClassExpression(row,diagram)?.text===projection.equivalent);
      const namedPairs = projection.named.every((left,index)=>projection.named.slice(index+1).every(right=>
        classes[left]?.disjointWith?.includes(right) || classes[right]?.disjointWith?.includes(left) ||
        diagram.allDisjointClasses?.some(group=>group.includes(left) && group.includes(right))));
      const anonymousPairs = projection.named.every(iri=>projection.anonymous.every(text=>
        classes[iri]?.disjointClassExpressions?.some(row=>normalizeClassExpression(row,diagram)?.text===text)));
      if (!namedPairs && settings.showDisjointClassesType_graph===false)
        return {flag:'showDisjointClassesType_graph',issue:undefined};
      return {flag:undefined,issue:equivalent && namedPairs && anonymousPairs ? undefined :
        'The diagram does not show both the equivalent union and every disjoint pair'};
    }
    if (axiom.mixedDisjoint) {
      const {named:members,enumerations} = axiom.mixedDisjoint;
      if (!enumerations.length) return {flag:undefined,issue};
      const hidden = ['showClasses','showDisjointClasses'].find(name=>settings[name]===false);
      if (hidden) return {flag:hidden,issue:undefined};
      if (enumerations.length>1) return {flag:undefined,issue};
      if (!diagram) return {flag,issue};
      const expression = normalizeClassExpression(enumerations[0],ontology);
      const classes = diagram.classes ?? {};
      const namedPairsPresent = members.every((left,index)=>members.slice(index+1).every(right=>
        classes[left]?.disjointWith?.includes(right) || classes[right]?.disjointWith?.includes(left) ||
        diagram.allDisjointClasses?.some(group=>group.includes(left) && group.includes(right))));
      if (!namedPairsPresent && settings.showDisjointClassesType_graph===false)
        return {flag:'showDisjointClassesType_graph',issue:undefined};
      const enumPairsPresent = expression?.objectEnumeration && members.every(iri=>
        classes[iri]?.disjointClassExpressions?.some(row=>normalizeClassExpression(row,diagram)?.text===expression.text));
      return {flag:undefined,issue:namedPairsPresent && enumPairsPresent ? undefined :
        'The diagram does not show all pairs of this mixed disjoint class group'};
    }
    if (['SubClassOf','EquivalentClasses','ComplementOf','DisjointClasses'].includes(axiom.kind)) {
      const entry = axiom.valueRestriction ?? classEnumeration(root);
      if (entry) {
        const expression = normalizeClassExpression(entry.text,ontology);
        const targeted = axiom.valueRestriction ? expression?.hasValueOrSelf || expression?.inverseRestriction : expression?.objectEnumeration;
        if (!targeted) return {issue:axiom.valueRestriction
          ? 'The class restriction could not be resolved'
          : 'The ObjectOneOf list could not be resolved to named individuals',flag:undefined};
        if (entry.graphicalRestriction && settings.showClasses!==false &&
            settings.showPropertyRestrictions!==false &&
            verifiedInverse?.(entry.owner,entry.graphicalRestriction)) return {flag:undefined,issue:undefined};
        const family = classExpressionSetting[entry.field];
        const disabled = ['showClasses',family,...(entry.restriction ? ['showPropertyRestrictions'] : []),
          ...(entry.hasDataValue ? ['showDataProperties'] : [])].find(name=>settings[name]===false);
        if (disabled) return {flag:disabled,issue:undefined};
        // Anonymous Class expressions use textual compartments when the family is enabled.
        const current = diagram?.classes?.[entry.owner]?.[entry.field] ?? [];
        if (diagram && !current.some(text=>normalizeClassExpression(text,diagram)?.text===expression.text))
          return {flag:undefined,issue:axiom.valueRestriction ? 'The restriction axiom has no verified diagram representation'
            : 'The ObjectOneOf axiom has no verified Class expression row'};
        return {flag:undefined,issue:undefined};
      }
    }
    if (axiom.kind==='ClassAssertion' && root.object.termType==='BlankNode') {
      const expression = assertedExpression(axiom,root);
      if (!expression?.canonical)
        return {issue:'The anonymous class assertion could not be resolved as a supported ClassName expression',flag:undefined};
      if (flag) return {flag};
      if ((expression.hasValueOrSelf || expression.inverseRestriction) && settings.showPropertyRestrictions===false)
        return {flag:'showPropertyRestrictions',issue:undefined};
      if (expression.hasDataValue && settings.showDataProperties===false)
        return {flag:'showDataProperties',issue:undefined};
      const graph = settings.showClasses!==false && settings.showClassAssertionsType_graph===true;
      const text = settings.showClassAssertionsType_text!==false || graph && settings.showClassAssertionsGraphicsKeepText===true;
      const current = diagram?.individuals?.[axiom.owner];
      const shownText = current?.classNameExpression &&
        normalizeClassExpression(current.classNameExpression,diagram,true)?.text===expression.canonical;
      if (text && shownText || graph && graphicalAssertions.get(axiom.owner)?.includes(expression.canonical))
        return {flag:undefined,issue:undefined};
      if (graph && !text && diagram) return {issue:'The anonymous class assertion has no verified InstanceOf placement'};
      if (!text) return {flag:'showClassAssertionsType_text'};
      if (!diagram) return {flag,issue};
      return {issue:'The anonymous class assertion has no verified ClassName placement'};
    }
    if (axiom.kind==='InverseObjectProperties') {
      const pair = inverse.statements.get(propertyRelationStatementKey(root));
      if (pair?.issue) return {issue:pair.issue,flag:undefined};
      const hidden = ['showObjectProperties','showClasses','showObjectPropertiesMergeInverse']
        .find(name=>settings[name]===false) ||
        (settings.showObjectPropertiesType_graph!==true ? 'showObjectPropertiesType_graph' : undefined);
      if (hidden) return {flag:hidden,issue:undefined};
      if (!diagram || pair && representedInverses.has(compare(pair.members))) return {flag:undefined,issue};
      return {issue:'The inverse axiom has no verified shared Name and NameInv Association'};
    }
    if (axiom.kind==='HasKey') {
      const key = keys.statements.get(propertyRelationStatementKey(root));
      if (key?.issue) return {issue:key.issue,flag:undefined};
      if (flag || !diagram || key && representedKeys.has(JSON.stringify([key.iri,key.identity])))
        return {flag,issue};
      return {issue:'The key has no verified Keys compartment on its Class'};
    }
    if (axiom.kind==='PropertyChain') {
      const chain = chains.statements.get(propertyRelationStatementKey(root));
      if (chain?.issue) return {issue:chain.issue,flag:undefined};
      const hidden = ['showObjectProperties','showObjectPropertiesPropertyChains'].find(name=>settings[name]===false);
      if (hidden) return {flag:hidden};
      if (chain && representedChains.has(JSON.stringify([chain.iri,chain.identity])))
        return {flag:undefined,issue:undefined};
      if (!diagram || flag) return {flag,issue};
      if (settings.showClasses===false && settings.showObjectPropertiesType_graph===true)
        return {flag:'showClasses'};
      return {issue:'The ordered property chain has no verified PropertyChains compartment in the diagram'};
    }
    if (axiom.kind==='SubPropertyOf') {
      const property = hierarchy.statements.get(propertyRelationStatementKey(root));
      if (property?.issue) return {issue:property.issue,flag:undefined};
      if (property) {
        const family = property.bucket==='dataProperties' ? 'Data' : 'Object';
        const disabled = [`show${family}Properties`,`show${family}PropertiesSub${family}Properties`]
          .find(name=>settings[name]===false);
        if (disabled) return {flag:disabled};
        if (property.bucket==='objectProperties' &&
            owners[JSON.stringify(['SubObjectPropertyOf',...property.members])])
          return {flag:undefined};
        if (!flag && reviewedSubPropertyPairs.some(pair=>pair.bucket===property.bucket &&
            pair.members[0]===property.members[0] && pair.members[1]===property.members[1]))
          return {issue:'A named subproperty axiom has no verified visible owner'};
      }
    }
    return {flag,issue};
  };
  return buildImportAxiomInventory(ontology,settings,{
    datatypeName,legacyQualifiers, sync:{classifyAnnotation,classifyAxiom}
  });
}

// Keep only the statements and source excerpts referenced by this inventory.
// The original import retains its own immutable source offsets.
export function syncAxiomInventorySnapshot(inventory, ontology) {
  if (!inventory) return null;
  const references = new Map();
  const quads = [];
  const addRef = index => {
    if (!references.has(index)) {
      references.set(index,quads.length);
      quads.push(ontology.sourceRdfQuads[index]);
    }
    return references.get(index);
  };
  const source = ontology.sourceFunctionalSyntax;
  const copy = ({functionalSpans,quadRefs,projection,...entry}) => {
    const excerpts = typeof source==='string' ? [...new Set((functionalSpans ?? [])
      .filter(({start,end})=>Number.isInteger(start) && Number.isInteger(end) &&
        start>=0 && end>start && end<=source.length).map(({start,end})=>source.slice(start,end)))] : [];
    return {...entry,quadRefs:quadRefs.map(addRef),...(excerpts.length?{functionalText:excerpts.join('\n\n')}:{})};
  };
  return {
    schemaVersion:1, quads,
    ...(inventory.unsupported ? {unsupported:inventory.unsupported.map(copy)} : {}),
    ...(inventory.hidden ? {hidden:inventory.hidden.map(group=>({...group,axioms:group.axioms.map(copy)}))} : {})
  };
}

export function shouldSaveSyncAxiomInventory(ontology, settings) {
  const {unsupported,hidden} = importAxiomInventoryOptions(syncAxiomInventorySettings(settings));
  return (unsupported || hidden) && Array.isArray(ontology.sourceRdfQuads);
}
