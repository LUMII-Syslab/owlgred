import { DataFactory, Store } from 'n3';
import { OWLGRED_EXT, restoreRdfTerm, legacyAxiomStatements, reifiedStatements, isBuiltInDatatype } from '../shared/qualifiersRdf12_OWLGrEd.js';

const { namedNode, quad } = DataFactory;
const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL = 'http://www.w3.org/2002/07/owl#';
const XSD = 'http://www.w3.org/2001/XMLSchema#';
const type = RDF + 'type';
const definitions = new Map([
  [OWL + 'Class', 'classes'], [RDFS + 'Class', 'classes'],
  [OWL + 'ObjectProperty', 'objectProperties'], [OWL + 'DatatypeProperty', 'dataProperties'],
  [OWL + 'AnnotationProperty', 'annotationProperties'], [OWL + 'NamedIndividual', 'individuals'],
  [RDFS + 'Datatype', 'dataTypes'], [OWL + 'Datatype', 'dataTypes']
]);
const groups = new Map([
  [OWL + 'AllDisjointClasses', ['DisjointClasses', 'classes']],
  [OWL + 'AllDisjointProperties', ['DisjointProperties', 'objectProperties']],
  [OWL + 'AllDifferent', ['DifferentIndividuals', 'individuals']]
]);
const characteristicFlags = {
  FunctionalProperty: 'Functional', InverseFunctionalProperty: 'InverSefunctional',
  TransitiveProperty: 'Transitive', SymmetricProperty: 'Symmetric',
  AsymmetricProperty: 'Asymmetric', ReflexiveProperty: 'Reflexive', IrreflexiveProperty: 'Irreflexive'
};
const blockFlags = {
  classes: 'showClasses', objectProperties: 'showObjectProperties', dataProperties: 'showDataProperties',
  annotationProperties: 'showAnnotationPropertyDefs', dataTypes: 'showDataTypes', individuals: 'showIndividuals',
  ontology: 'showOntoAnnotations'
};
const blockLabels = {
  classes: 'Classes', objectProperties: 'Object Properties', dataProperties: 'Data Properties',
  annotationProperties: 'Annotation Properties', dataTypes: 'Datatypes', individuals: 'Individuals',
  ontology: 'Ontology Annotations'
};
const structures = new Set([RDF + 'first', RDF + 'rest', ...[
  'unionOf', 'intersectionOf', 'oneOf', 'complementOf', 'datatypeComplementOf', 'onDatatype',
  'withRestrictions', 'onProperty', 'onProperties', 'someValuesFrom', 'allValuesFrom', 'hasValue',
  'hasSelf', 'minCardinality', 'maxCardinality', 'cardinality', 'minQualifiedCardinality',
  'maxQualifiedCardinality', 'qualifiedCardinality', 'onClass', 'onDataRange', 'onDataType'
].map(name => OWL + name)]);
const reificationFields = new Set([type, ...[
  'annotatedSource', 'annotatedProperty', 'annotatedTarget'
].map(name => OWL + name)]);
const negativeFields = new Set([type, ...[
  'sourceIndividual', 'assertionProperty', 'targetIndividual', 'targetValue'
].map(name => OWL + name)]);

export function sourceQuadKey(q) {
  return JSON.stringify([q.subject.id, q.predicate.id, q.object.id, q.graph.id]);
}

function indexedClassAxiom(records) {
  const entries = new Map((records ?? []).map(entry=>[JSON.stringify(entry.statement),entry]));
  return root => entries.size ? entries.get(JSON.stringify(
    [root.subject.value,root.predicate.value,root.object.value,root.graph.value])) : undefined;
}

export function classEnumerationLookup(ontology) {
  return indexedClassAxiom(ontology.classEnumerationAxioms);
}

export function classValueRestrictionLookup(ontology) {
  return indexedClassAxiom(ontology.classValueRestrictionAxioms);
}

export const classExpressionSetting = Object.freeze({
  superClassExpressions:'showSubclasses',
  equivalentClassExpressions:'showEquivalentClasses',
  disjointClassExpressions:'showDisjointClasses'
});

const resourceKey = term => term.termType === 'BlankNode' ? '_:' + term.value : term.value;
const termKey = term => [term.termType, term.value, term.language || '', term.datatype?.value || ''];
const indexBy = (map, key, value) => {
  if (!map.has(key)) map.set(key, []);
  map.get(key).push(value);
};

export const importAxiomInventoryDefaults = Object.freeze({
  keepUnsupportedAxioms: true,
  keepUnvisualizedAxioms: false
});

export function importAxiomInventoryOptions(settings) {
  return {
    unsupported: (settings?.keepUnsupportedAxioms ?? importAxiomInventoryDefaults.keepUnsupportedAxioms) !== false,
    hidden: (settings?.keepUnvisualizedAxioms ?? importAxiomInventoryDefaults.keepUnvisualizedAxioms) === true
  };
}

// Inventory references are offsets into the immutable source provenance saved with the
// diagram. In particular, related blank nodes keep their original dataset identity.
export function buildImportAxiomInventory(ontology, settings, {datatypeName, legacyQualifiers, graphicalInverse, sync} = {}) {
  const {unsupported: keepUnsupported, hidden: keepHidden} = importAxiomInventoryOptions(settings);
  if (!keepUnsupported && !keepHidden) return;

  const inventory = {
    schemaVersion:1,
    ...(keepUnsupported ? {unsupported:[]} : {}),
    ...(keepHidden ? {hidden:[]} : {}),
    settings:Object.fromEntries(Object.entries(settings ?? {}).filter(([key,value]) =>
      key.startsWith('show') && typeof value === 'boolean'))
  };
  if (!ontology.sourceRdfQuads?.length) return inventory;
  const source = ontology.sourceRdfQuads.map(row =>
    quad(...[row.subject, row.predicate, row.object, row.graph].map(restoreRdfTerm)));
  const store = new Store(source);
  const classEnumeration = classEnumerationLookup(ontology);
  const anonymousClassAxiom = indexedClassAxiom(ontology.anonymousClassAxioms);
  const valueRestriction = classValueRestrictionLookup(ontology);
  const assertedRestrictions = new Map((ontology.anonymousClassAssertions ?? [])
    .filter(entry=>entry.hasValueOrSelf || entry.inverseRestriction).map(entry=>[JSON.stringify([entry.iri,entry.node,entry.graph]),entry]));
  const mixedDisjoint = indexedClassAxiom(ontology.mixedDisjointClassGroups);
  const disjointClassGroup = indexedClassAxiom(ontology.anonymousDisjointClassGroups);
  const anonymousUnion = indexedClassAxiom(ontology.anonymousDisjointUnions);
  const position = new Map(source.map((row, id) => [sourceQuadKey(row), id]));
  const rowsFor = (subject, graph) => store.getQuads(subject, null, null, graph);
  const objects = (subject, predicate, graph) => store.getObjects(subject, namedNode(predicate), graph);
  const ids = rows => [...new Set(rows.map(row => position.get(sourceQuadKey(row))))]
    .filter(Number.isInteger).sort((a,b) => a-b);
  const semanticBucket = (term, buckets) => buckets.find(bucket => ontology[bucket]?.[resourceKey(term)]);
  const propertyBucket = term => semanticBucket(term, ['objectProperties','dataProperties','annotationProperties']);
  const ontologyNodes = new Set(source.filter(row => row.predicate.value === type && row.object.value === OWL+'Ontology')
    .map(row => resourceKey(row.subject)));
  const inverse = (term, graph) => term?.termType === 'BlankNode' && objects(term, OWL+'inverseOf', graph).length > 0;
  const rowsByAxiom = new Map();
  const owned = new Set();
  const compoundNodes = new Set();
  const identity = (term, graph) => JSON.stringify([term.id, graph.id]);

  // Follow class expressions, property expressions, RDF lists and facet records.
  // Anonymous individuals are referenced by ID; their other assertions are separate axioms.
  const structural = new Set();
  const facets = new Set();
  for (const row of source) {
    if (row.predicate.value===type && (groups.has(row.object.value) ||
        row.object.value===OWL+'NegativePropertyAssertion' ||
        (sync && [OWL+'Axiom',OWL+'Annotation'].includes(row.object.value))))
      compoundNodes.add(identity(row.subject,row.graph));
    if (row.subject.termType === 'BlankNode' &&
        (structures.has(row.predicate.value) || row.predicate.value === OWL+'inverseOf')) {
      structural.add(identity(row.subject, row.graph));
    }
    if (row.predicate.value !== OWL+'withRestrictions') continue;
    const visited = new Set();
    let cell = row.object;
    while (cell?.termType === 'BlankNode' && !visited.has(cell.id)) {
      visited.add(cell.id);
      for (const facet of objects(cell, RDF+'first', row.graph)) facets.add(identity(facet, row.graph));
      cell = objects(cell, RDF+'rest', row.graph)[0];
    }
  }
  function closure(roots, extra = []) {
    const collected = new Map();
    const seen = new Set();
    const propertyListCells = new Set();
    function visitPropertyList(head, graph) {
      const pending = [head];
      while (pending.length) {
        const cell = pending.pop();
        if (!['BlankNode','NamedNode'].includes(cell?.termType) || cell.value===RDF+'nil') continue;
        const key = identity(cell,graph);
        if (propertyListCells.has(key)) continue;
        propertyListCells.add(key);
        for (const row of rowsFor(cell,graph)) {
          if (row.predicate.value===RDF+'first' || row.predicate.value===RDF+'rest') add(row);
          if (row.predicate.value===RDF+'rest') pending.push(row.object);
        }
      }
    }
    function visit(term, graph) {
      if (!term) return;
      if (term.termType === 'Quad') {
        visit(term.subject, graph);
        visit(term.object, graph);
      }
      if (term.termType !== 'BlankNode') return;
      const key = identity(term, graph);
      if (seen.has(key) || (!facets.has(key) && !structural.has(key))) return;
      seen.add(key);
      for (const row of rowsFor(term, graph)) {
        if (facets.has(key) || structures.has(row.predicate.value) ||
            row.predicate.value === type || row.predicate.value === OWL+'inverseOf') add(row);
      }
    }
    function add(row) {
      const key = sourceQuadKey(row);
      if (collected.has(key)) return;
      collected.set(key,row);
      if ([OWL+'propertyChainAxiom',OWL+'hasKey',OWL+'intersectionOf',OWL+'unionOf',OWL+'oneOf',
        OWL+'members',OWL+'disjointUnionOf']
          .includes(row.predicate.value)) visitPropertyList(row.object,row.graph);
      visit(row.subject,row.graph);
      visit(row.object,row.graph);
    }
    for (const row of [...roots, ...extra]) add(row);
    return [...collected.values()];
  }

  function register(statement, graph, rows, annotations, encoding) {
    for (const row of rows) owned.add(sourceQuadKey(row));
    indexBy(rowsByAxiom, sourceQuadKey(quad(statement.subject,statement.predicate,statement.object,graph)),
      {rows, annotations, encoding});
  }
  const legacyAxioms = legacyAxiomStatements(store);
  for (const record of legacyAxioms) {
    register(record.statement, record.graph, record.rows, record.annotations, 'Annotations');
  }
  for (const row of source) {
    if (row.predicate.value !== type || row.object.value !== OWL+'Annotation') continue;
    const [s,p,o] = [...reificationFields].slice(1).map(iri => objects(row.subject,iri,row.graph)[0]);
    if (s && p?.termType === 'NamedNode' && o) {
      const rows = rowsFor(row.subject,row.graph);
      register(quad(s,p,o),row.graph,rows,rows.filter(q=>!reificationFields.has(q.predicate.value)),'Nested');
    }
  }
  const reifiers = reifiedStatements(store,ontology.prefixes);
  for (const {link, statement, annotations, schema} of reifiers) {
    register(statement,link.graph,[link,...annotations],annotations,schema.length?'PropertyRdf12':'AssertionRdf12');
  }
  const spans = new Map();
  for (const span of ontology.importAxiomSpans ?? []) {
    for (const key of span.keys) indexBy(spans,key,{start:span.start,end:span.end,type:span.type});
  }
  function attachTree(rows, seen = new Set()) {
    const result = [];
    for (const row of rows) {
      const key = sourceQuadKey(row);
      if (seen.has(key)) continue;
      seen.add(key);
      result.push(row);
      for (const record of rowsByAxiom.get(key) ?? []) result.push(...attachTree(record.rows, seen));
    }
    return result;
  }

  const hiddenGroups = keepHidden ? new Map() : null;
  const recorded = new Map();
  function record(outcome, axiom, reason, roots, extra = [], {flag, part, projection} = {}) {
    if (!inventory[outcome]) return;
    const quadRefs = ids(closure(roots,extra));
    if (!quadRefs.length) return;
    const signature = JSON.stringify([outcome,reason,sync ? [ids(roots),flag,part] : quadRefs]);
    const existing = recorded.get(signature);
    if (existing) {
      if (sync) existing.quadRefs = [...new Set([...existing.quadRefs,...quadRefs])].sort((a,b)=>a-b);
      return;
    }
    const functionalSpans = [...new Set(roots.flatMap(row => spans.get(sourceQuadKey(row)) ?? []))];
    const entry = {
      id: 'axiom-' + quadRefs[0] + '-' + (recorded.size+1), type: axiom.kind, reason, quadRefs,
      ...(axiom.owner ? {owner: axiom.owner} : {}),
      ...(functionalSpans.length ? {functionalSpans} : {}),
      ...(part ? {part} : {}), ...(projection ? {projection} : {})
    };
    recorded.set(signature,entry);
    if (outcome === 'unsupported') {
      inventory.unsupported.push(entry);
      return;
    }
    if (!hiddenGroups.has(axiom.bucket)) {
      hiddenGroups.set(axiom.bucket, {id:axiom.bucket, label:blockLabels[axiom.bucket], axioms:[]});
    }
    entry.setting = flag;
    hiddenGroups.get(axiom.bucket).axioms.push(entry);
  }

  const disabled = (...flags) => flags.find(flag => settings?.[flag] === false);
  function modeFlag(gate, graph, text) {
    return disabled(gate) || (settings?.[graph] === false && settings?.[text] !== true ? graph : undefined);
  }
  function anonymousUnionFlag(projection) {
    return disabled('showClasses','showEquivalentClasses','showDisjointClasses') ||
      (projection?.hasRestriction && disabled('showPropertyRestrictions')) ||
      (projection?.named.length>1 &&
        modeFlag('showDisjointClasses','showDisjointClassesType_graph','showDisjointClassesType_text')) || undefined;
  }
  function hiddenFlag(axiom) {
    const {bucket, kind, owner, isRestriction} = axiom;
    const gate = disabled(blockFlags[bucket]);
    if (axiom.anonymousDisjointUnion) return anonymousUnionFlag(axiom.anonymousDisjointUnion.projection);
    if (kind==='PropertyQualifier') return gate || disabled('showPropertyQualifiers','showPropertyQualifiersFromAnnotations');
    if (gate) return gate;
    if (axiom.valueRestriction) {
      const entry = axiom.valueRestriction;
      return disabled('showPropertyRestrictions') ||
        (!graphicalInverse?.has(entry.graphicalRestriction) && disabled(classExpressionSetting[entry.field])) ||
        (entry.hasDataValue ? disabled('showDataProperties') : undefined);
    }
    if (bucket === 'classes') {
      if (kind === 'SubClassOf') return disabled('showSubclasses') ||
        (isRestriction ? disabled('showPropertyRestrictions') :
          !axiom.textExpression && modeFlag('showSubclasses','showSubclassesType_graph','showSubclassesType_text')) || undefined;
      if (kind === 'DisjointClasses') return axiom.enumeration
        ? disabled('showDisjointClasses') || (axiom.isRestriction && disabled('showPropertyRestrictions')) || undefined
        : modeFlag('showDisjointClasses','showDisjointClassesType_graph','showDisjointClassesType_text');
      if (kind === 'EquivalentClasses' || kind === 'ComplementOf')
        return modeFlag('showEquivalentClasses','showEquivalentClassesType_graph','showEquivalentClassesType_text');
      if (kind === 'HasKey') return disabled('showKeys');
      if (kind === 'AnnotationAssertion') return disabled('showClassAnnotations');
    }
    if (bucket === 'objectProperties' || bucket === 'dataProperties') {
      const object = bucket === 'objectProperties';
      const family = object ? 'Object' : 'Data';
      const prefix = 'show' + family + 'Properties';
      const prop = ontology[bucket]?.[owner];
      if (object && !prop?.Qualifiers?.length && settings?.showObjectPropertiesType_graph !== true &&
          settings?.showObjectPropertiesType_text !== true) return 'showObjectPropertiesType_graph';
      if (object && !prop?.Qualifiers?.length && settings?.showObjectPropertiesType_graph !== true &&
          settings?.showObjectPropertiesType_text === true && !prop?.domain?.length) return 'showObjectPropertiesType_graph';
      if (kind === 'AnnotationAssertion') return disabled('show' + family + 'PropertyAnnotations');
      if (axiom.characteristic) return disabled(prefix + 'Is' + characteristicFlags[axiom.characteristic]);
      if (kind.startsWith('Sub')) return disabled(prefix + 'Sub' + family + 'Properties');
      if (kind.startsWith('Equivalent')) return disabled(prefix + 'Equivalent' + family + 'Properties');
      if (kind.startsWith('Disjoint')) return disabled(prefix + 'Disjoint' + family + 'Properties');
      if (kind === 'PropertyChain') return disabled('showObjectPropertiesPropertyChains');
    }
    if (bucket === 'individuals') {
      const ind = ontology.individuals?.[owner];
      const list = settings?.showSameIndividualsType_class_list === true ||
        settings?.showSameIndividualsType_object_list === true;
      const listed = list && settings?.showClasses !== false && !!ind?.types?.length;
      const objectMode = owner?.startsWith('_:') || (!list && settings?.showIndividualsType_object !== false);
      if (kind === 'ClassAssertion') return disabled('showIndividualClassAssertions') ||
        (axiom.assertedRestriction && disabled('showPropertyRestrictions')) ||
        (axiom.assertedRestriction?.hasDataValue && disabled('showDataProperties')) ||
        (!listed && !objectMode ? 'showIndividualsType_object' :
          !listed && settings?.showClassAssertionsType_text === false &&
          (settings?.showClassAssertionsType_graph !== true || settings?.showClasses === false)
            ? 'showClassAssertionsType_text' : undefined);
      if (kind === 'SameIndividual' || kind === 'DifferentIndividuals') {
        const name = kind === 'SameIndividual' ? 'SameIndividuals' : kind;
        return disabled('show' + name) || (!listed && !objectMode ? 'showIndividualsType_object' :
          (settings?.['show' + name + 'Type_graph'] === false && settings?.['show' + name + 'Type_text'] === false
            ? 'show' + name + 'Type_graph' : undefined));
      }
      if (kind === 'AnnotationAssertion' && listed) return 'showIndividualsType_object';
      if (kind === 'Declaration' && listed) return undefined;
      if (!objectMode) return 'showIndividualsType_object';
      if (kind === 'AnnotationAssertion') return disabled('showIndividualAnnotations');
      if (kind.endsWith('PropertyAssertion')) return disabled('showIndividuals' + kind.replace('PropertyAssertion','PropertyAssertions'));
    }
  }

  const restrictionPredicates = new Set([OWL+'onProperty',OWL+'onProperties']);
  const propertyRelations = new Map([
    [RDFS+'subPropertyOf','SubPropertyOf'], [OWL+'equivalentProperty','EquivalentProperties'],
    [OWL+'propertyDisjointWith','DisjointProperties'], [OWL+'inverseOf','InverseObjectProperties'],
    [OWL+'propertyChainAxiom','PropertyChain'], [RDFS+'domain','PropertyDomain'], [RDFS+'range','PropertyRange']
  ]);
  const classRelations = new Map([
    [RDFS+'subClassOf','SubClassOf'], [OWL+'equivalentClass','EquivalentClasses'],
    [OWL+'disjointWith','DisjointClasses'], [OWL+'disjointUnionOf','DisjointUnion'], [OWL+'hasKey','HasKey']
  ]);
  const structuralTypes = new Set([OWL+'Restriction',OWL+'Ontology',RDF+'List',RDF+'Property']);
  const standardAnnotations = new Set([
    ...['comment','label','isDefinedBy','seeAlso'].map(name=>RDFS+name),
    ...['versionInfo','priorVersion','incompatibleWith','backwardCompatibleWith','deprecated'].map(name=>OWL+name)
  ]);
  const ontologyQualifier = ontology.qualifierAnnotationProperty || OWLGRED_EXT+'qualifier';
  const unsupportedGenericProperties = new Set(ontology.unsupportedGenericProperties);
  const declaredIndividuals = new Set(source.filter(q=>q.predicate.value===type && q.object.value===OWL+'NamedIndividual')
    .map(q=>resourceKey(q.subject)));
  const referencedIndividuals = new Set(Object.values(ontology.individuals ?? {}).flatMap(ind =>
    (ind.objFacts ?? []).map(fact=>fact.object)));
  const isAnnotation = iri => Boolean(ontology.annotationProperties?.[iri] ||
    ontology.isAnnotationProp?.has?.(iri) || standardAnnotations.has(iri));
  const graphFlag = {
    SubClassOf:'showSubclassesType_graph', EquivalentClasses:'showEquivalentClassesType_graph',
    DisjointClasses:'showDisjointClassesType_graph', SameIndividual:'showSameIndividualsType_graph',
    DifferentIndividuals:'showDifferentIndividualsType_graph', ClassAssertion:'showClassAssertionsType_graph'
  };
  const supportedAnnotationPlacements = new Set([...Object.keys(graphFlag), 'ComplementOf',
    'ObjectPropertyAssertion','NegativeObjectPropertyAssertion']);
  const reportedIssues = new Map();
  for (const issue of ontology.unprocessedAxioms ?? []) {
    const subject = typeof issue.subject === 'object' ? resourceKey(issue.subject) : issue.subject;
    indexBy(reportedIssues, issue.predicate, {...issue, subject});
  }
  function issueFor(rows) {
    for (const row of rows) {
      const match = reportedIssues.get(row.predicate.value)?.find(issue =>
        (issue.subject === resourceKey(row.subject) || issue.subject === row.subject.value) &&
        (!issue.target || issue.target === row.object.value) &&
        (!issue.object || issue.object.value === row.object.value));
      if (match) return match.type || match.reason;
    }
  }

  function identify(row) {
    const {subject, object, predicate, graph} = row;
    const p = predicate.value, o = object.value, owner = resourceKey(subject);
    if (p !== type && compoundNodes.has(identity(subject,graph))) return;
    if (unsupportedGenericProperties.has(owner) || unsupportedGenericProperties.has(p)) {
      return {kind:p === type ? 'Declaration' : propertyRelations.get(p) || 'RDFStatement',
        bucket:'objectProperties',owner,unsupportedWhole:true,
        issue:'Generic RDF property has no unambiguous OWL property mapping'};
    }
    if (p === type) {
      if (groups.has(o)) {
        const [kind, bucket] = groups.get(o);
        const groupRows = rowsFor(subject,graph);
        const members = groupRows.filter(q=>[OWL+'members',OWL+'distinctMembers'].includes(q.predicate.value));
        const mixed = o===OWL+'AllDisjointClasses' && mixedDisjoint(row);
        const anonymousGroup = sync && o===OWL+'AllDisjointClasses' && disjointClassGroup(row);
        if (mixed) {
          const hidden = disabled('showClasses','showDisjointClasses');
          const issue = !mixed.enumerations.length
            ? 'The disjoint class group requires distinct operands and complete ObjectOneOf lists of named individuals'
            : mixed.enumerations.length>1 && !hidden
              ? 'Disjointness between anonymous enumeration operands has no verified diagram representation' : undefined;
          return {kind,bucket,owner:mixed.named[0] ?? owner,structuralRows:members,
            mixedDisjoint:mixed,unsupportedWhole:true,issue,
            ...(anonymousGroup ? {anonymousClassGroup:true} : {}),
            inlineAnnotations:groupRows.filter(q=>q.predicate.value!==type && !members.includes(q))};
        }
        const first = members.flatMap(q=>closure([q]).filter(item=>item.predicate.value===RDF+'first').map(item=>item.object));
        const kindBucket = bucket === 'objectProperties'
          ? first.map(propertyBucket).find(Boolean) || bucket : bucket;
        const anonymousClassGroup = anonymousGroup || sync && o===OWL+'AllDisjointClasses' &&
          first.some(term=>term.termType==='BlankNode');
        return {kind, bucket:kindBucket, owner:resourceKey(first[0] ?? subject), structuralRows:members,
          ...(anonymousClassGroup ? {anonymousClassGroup:true,unsupportedWhole:true} : {}),
          ...(sync && first.every(term=>term.termType==='NamedNode') ? {members:first.map(term=>term.value)} : {}),
          inlineAnnotations:groupRows.filter(q=>q.predicate.value!==type && !members.includes(q))};
      }
      if (o === OWL+'NegativePropertyAssertion') {
        const factRows = rowsFor(subject,graph);
        const s = objects(subject,OWL+'sourceIndividual',graph)[0];
        const property = objects(subject,OWL+'assertionProperty',graph)[0];
        const value = objects(subject,OWL+'targetValue',graph)[0] ?? objects(subject,OWL+'targetIndividual',graph)[0];
        if (!s || !property || !value) return {kind:'NegativePropertyAssertion', bucket:'individuals',
          issue:'Malformed negative property assertion', structuralRows:factRows};
        return {kind:value.termType==='Literal'?'NegativeDataPropertyAssertion':'NegativeObjectPropertyAssertion',
          bucket:'individuals', owner:resourceKey(s), property:property.value, value,
          unsupportedWhole:inverse(property,graph),
          issue:inverse(property,graph)?'Inverse expression in a negative property assertion':undefined,
          structuralRows:factRows.filter(q=>negativeFields.has(q.predicate.value)),
          inlineAnnotations:factRows.filter(q=>!negativeFields.has(q.predicate.value))};
      }
      if (sync && [OWL+'Axiom',OWL+'Annotation'].includes(o)) return {
        kind:'AxiomAnnotation',bucket:'ontology',owner,structuralRows:rowsFor(subject,graph),
        issue:'OWL axiom annotation has no asserted base statement or is incomplete',unsupportedWhole:true
      };
      const bucket = definitions.get(o);
      if (bucket) {
        if (structural.has(identity(subject,graph)) || (bucket==='dataTypes' && isBuiltInDatatype(owner))) return;
        return {kind:'Declaration',bucket,owner};
      }
      const characteristic = o.startsWith(OWL) && o.slice(OWL.length);
      if (Object.hasOwn(characteristicFlags,characteristic)) return {
        kind:'PropertyCharacteristic', bucket:propertyBucket(subject)||'objectProperties', owner, characteristic,
        issue:inverse(subject,graph)?'Inverse expression in a property characteristic':undefined};
      const restriction = object.termType==='BlankNode' &&
        assertedRestrictions.get(JSON.stringify([owner,object.value,graph.value]));
      if (!structuralTypes.has(o) && (restriction || ontology.individuals?.[owner] ||
          sync && subject.termType==='NamedNode' && object.termType==='BlankNode')) {
        return {kind:'ClassAssertion',bucket:'individuals',owner,assertedRestriction:restriction,
          issue:restriction && !restriction.text ? 'The asserted restriction could not be resolved' : undefined};
      }
      if (sync && !structuralTypes.has(o) && !structural.has(identity(subject,graph)))
        return {kind:'RDFStatement',bucket:'ontology',owner,issue:'RDF type statement has no supported sync representation'};
      return;
    }
    if (p === OWL+'imports' || p === OWL+'versionIRI') return {
      kind:p===OWL+'imports'?'Import':'OntologyVersionIRI', bucket:'ontology', owner,
      issue:p===OWL+'imports'?'Ontology import references are omitted from the diagram':'Ontology version IRI loses its header role',
      projection:p===OWL+'versionIRI'?{kind:'AnnotationAssertion',value:o}:undefined};
    if (p === OWL+'sameAs' || p === OWL+'differentFrom') return {
      kind:p===OWL+'sameAs'?'SameIndividual':'DifferentIndividuals',bucket:'individuals',owner};
    if (classRelations.has(p)) {
      if (sync && subject.termType==='BlankNode' &&
          (p===RDFS+'subClassOf' || ([OWL+'equivalentClass',OWL+'disjointWith'].includes(p) && object.termType==='BlankNode'))) {
        return {kind:classRelations.get(p),bucket:'classes',owner,unsupportedWhole:true,
          anonymousClassAxiom:anonymousClassAxiom(row) ?? {}};
      }
      const restriction = valueRestriction(row);
      if (restriction) return {kind:classRelations.get(p),bucket:'classes',owner:restriction.owner,
        valueRestriction:restriction,
        issue:restriction.text ? undefined : 'The class restriction could not be resolved'};
      if (p===OWL+'disjointUnionOf') {
        const union = anonymousUnion(row);
        if (union) {
          const projection = union.projection;
          const issue = !projection ? 'The anonymous DisjointUnion operands could not be resolved' :
            projection.anonymous.length>1 && !anonymousUnionFlag(projection)
              ? 'Disjointness between anonymous DisjointUnion operands has no verified diagram representation' : undefined;
          return {kind:'DisjointUnion',bucket:'classes',owner,anonymousDisjointUnion:union,unsupportedWhole:true,issue};
        }
      }
      if (p===OWL+'disjointWith') {
        const enumeration = classEnumeration(row);
        if (enumeration) return {kind:'DisjointClasses',bucket:'classes',owner:enumeration.owner,
          enumeration:true,isRestriction:enumeration.restriction,
          issue:enumeration.text ? undefined : 'The ObjectOneOf list could not be resolved to named individuals'};
      }
      if (p === OWL+'equivalentClass' && (ontology.dataTypes?.[owner] || ontology.dataTypes?.[resourceKey(object)])) {
        return {kind:'DatatypeDefinition',bucket:'dataTypes',owner};
      }
      const complement = p === OWL+'equivalentClass' && [subject,object].some(term =>
        term.termType==='BlankNode' && objects(term,OWL+'complementOf',graph).length);
      return {kind:complement?'ComplementOf':classRelations.get(p),bucket:'classes',owner,
        textExpression:object.termType==='BlankNode',
        isRestriction:object.termType==='BlankNode' &&
          rowsFor(object,graph).some(q=>restrictionPredicates.has(q.predicate.value)),
        issue:p===OWL+'hasKey' && o===RDF+'nil'?'An empty key imports as rdf:nil':undefined};
    }
    if (propertyRelations.has(p)) {
      if (p === OWL+'inverseOf' && inverse(subject,graph)) return;
      const bucket = propertyBucket(subject) || propertyBucket(object) || 'objectProperties';
      const hasInverseOperand = inverse(subject,graph) ||
        (![RDFS+'domain',RDFS+'range',OWL+'propertyChainAxiom'].includes(p) && inverse(object,graph));
      return {kind:propertyRelations.get(p),bucket,owner,
        issue:hasInverseOperand?'Inverse expression in a property axiom':undefined};
    }
    if (structures.has(p)) return;
    if (p === ontologyQualifier && ['objectProperties','dataProperties'].includes(propertyBucket(subject)) &&
        object.termType==='NamedNode') return {kind:'PropertyQualifier',bucket:propertyBucket(subject),owner,property:p};
    const entityBucket = semanticBucket(subject,['classes','objectProperties','dataProperties','individuals',
      'annotationProperties','dataTypes']);
    if (isAnnotation(p) || ontologyNodes.has(owner)) {
      const individual = entityBucket==='individuals' && ontology.individuals[owner];
      const annotationOnly = individual && subject.termType==='NamedNode' &&
        !declaredIndividuals.has(owner) && !referencedIndividuals.has(owner) &&
        !individual.types?.length && !individual.objFacts?.length && !individual.dataFacts?.length &&
        !store.countQuads(null,namedNode(OWL+'hasValue'),subject,null) &&
        !store.countQuads(null,namedNode(RDF+'first'),subject,null);
      return {
        kind:'AnnotationAssertion',bucket:ontologyNodes.has(owner)?'ontology':entityBucket || 'ontology',
        owner, property:p, value:object, annotationOnly,
        issue:object.termType==='BlankNode'?'Blank node annotation value has no diagram placement':
          object.termType==='NamedNode' && entityBucket!=='annotationProperties'?'Annotation IRI value imports as a string':
          object.termType==='Literal' && !object.language && object.datatype.value!==XSD+'string'
            ? 'Annotation literal loses its datatype':undefined
      };
    }
    if (p.startsWith(OWL)) return {kind:'OWLStatement',bucket:entityBucket||'ontology',owner,
      issue:'OWL predicate has no supported diagram mapping'};
    if (ontology.individuals?.[owner]) return {
      kind:object.termType==='Literal'?'DataPropertyAssertion':'ObjectPropertyAssertion',
      bucket:'individuals',owner,property:p,value:object};
    if (sync && !facets.has(identity(subject,graph)) && !structural.has(identity(subject,graph)))
      return {kind:'RDFStatement',bucket:'ontology',owner,issue:'RDF statement has no supported sync representation'};
  }

  function annotationPlacement(axiom, root, row, encoding, baseFlag) {
    if (axiom.mixedDisjoint && !axiom.anonymousClassGroup || axiom.anonymousDisjointUnion) {
      const flag = baseFlag || disabled('showClassAnnotations');
      return flag ? {flag} : {reason:'Projected disjoint pairs have no exact group Annotation compartment'};
    }
    if (axiom.valueRestriction) {
      const flag = baseFlag || disabled('showClassAnnotations');
      return flag ? {flag} : {reason:'Textual restriction axioms have no exact Annotation compartment'};
    }
    const {kind,bucket,owner,property} = axiom;
    const legacyQualifier = kind.endsWith('PropertyAssertion') && legacyQualifiers?.get(property)?.has(row.predicate.value);
    const syncDecision = sync?.classifyAnnotation({axiom,root,row,encoding,baseFlag,members:axiom.members,legacyQualifier});
    if (syncDecision) return syncDecision;
    if (encoding === 'Nested') return {reason:'Nested annotation has no diagram placement'};
    if (kind === 'PropertyQualifier') return baseFlag?{flag:baseFlag}:undefined;
    const qualifier = encoding === 'AssertionRdf12' || encoding === 'PropertyRdf12' || legacyQualifier;
    if (qualifier) {
      const isProperty = encoding === 'PropertyRdf12';
      const setting = isProperty?'showPropertyQualifiers':'showAssertionQualifiers';
      const flag = baseFlag || disabled(setting, setting+'From'+(encoding==='Annotations' || encoding==='Inline'?'Annotations':'Rdf12'),
        ...(isProperty?[]:['showIndividualsType_object']));
      return flag?{flag}:undefined;
    }
    if (kind === 'SubPropertyOf' && bucket === 'objectProperties') {
      if (!ontology.objectProperties?.[owner]?.Qualifiers?.length) {
        return {reason:'Axiom annotation requires a graphical subproperty line between property boxes'};
      }
      return baseFlag?{flag:baseFlag}:undefined;
    }
    if (!supportedAnnotationPlacements.has(kind)) return {reason:'Axiom annotation has no diagram placement'};
    const flag = baseFlag ||
      (kind==='ClassAssertion' && (settings?.showClassAssertionsType_graph!==true || settings?.showClasses===false)
        ? 'showClassAssertionsType_graph' : disabled(graphFlag[kind]));
    return flag?{flag}:undefined;
  }

  const hasDataPropertyLists = store.countQuads(null,namedNode(OWL+'onProperties'),null,null) > 0;
  const consumed = new Set();
  for (const root of source) {
    const key = sourceQuadKey(root);
    if (owned.has(key) || consumed.has(key)) continue;
    const axiom = identify(root);
    if (!axiom) continue;
    const structuralRows = axiom.structuralRows ?? [];
    for (const row of [...structuralRows,...(axiom.inlineAnnotations ?? [])]) {
      if (row!==root) consumed.add(sourceQuadKey(row));
    }
    let flag = keepHidden ? hiddenFlag(axiom) : undefined;
    const attachments = rowsByAxiom.get(key) ?? [];
    if (!sync && !keepUnsupported && !flag && !attachments.length && !axiom.inlineAnnotations?.length &&
        axiom.kind!=='DisjointUnion') continue;

    // A supported visible axiom usually needs neither a closure nor quad references.
    const completeAnnotationRows = initial => {
      if (!sync) return initial;
      const rows = new Map(initial.map(row=>[sourceQuadKey(row),row]));
      const visited = new Set();
      const anonymousClass = axiom.anonymousClassAxiom || axiom.anonymousClassGroup;
      for (const row of rows.values()) {
        // The left operand can contain an unsupported constructor that the
        // structural RDF traversal does not recognize.
        for (const term of anonymousClass ? [row.subject,row.object] : [row.object]) {
          if (term.termType!=='BlankNode') continue;
          const id = identity(term,row.graph);
          if (visited.has(id)) continue;
          visited.add(id);
          for (const extra of rowsFor(term,row.graph)) {
            const key = sourceQuadKey(extra);
            if (anonymousClass && classRelations.has(extra.predicate.value) && !rows.has(key)) continue;
            rows.set(key,extra);
          }
        }
      }
      return anonymousClass ? attachTree([...rows.values()]) : [...rows.values()];
    };
    let base;
    let baseProjection;
    const baseRows = () => base ??= closure([root],structuralRows);
    const projection = () => baseProjection ??= {baseQuadRefs:ids(baseRows())};
    let issue = axiom.issue;
    if (!issue && hasDataPropertyLists && axiom.bucket==='classes' &&
        baseRows().some(q=>q.predicate.value===OWL+'onProperties')) {
      issue = 'Data restriction over multiple data properties has no diagram placement';
    }
    if (reportedIssues.size) issue ||= issueFor(baseRows());
    if (sync) {
      const result = sync.classifyAxiom({axiom,root,flag,issue});
      if (Object.hasOwn(result,'flag')) flag = keepHidden ? result.flag : undefined;
      if (Object.hasOwn(result,'issue')) issue = result.issue;
      if (Object.hasOwn(result,'projection')) axiom.projection = result.projection;
    }
    if (issue && (axiom.unsupportedWhole || (!axiom.value && !axiom.projection))) {
      if (keepUnsupported) {
        record('unsupported',axiom,issue,[root],completeAnnotationRows(attachTree([...baseRows(),...(axiom.inlineAnnotations??[])])));
      }
      continue;
    }
    if (flag && (axiom.anonymousClassAxiom || axiom.anonymousClassGroup)) {
      record('hidden',axiom,'Axiom hidden by import settings',[root],
        completeAnnotationRows(attachTree([...baseRows(),...(axiom.inlineAnnotations??[])])),{flag});
      continue;
    }
    if (keepHidden && !flag && axiom.kind==='DisjointUnion' && !axiom.anonymousDisjointUnion) {
      const disjoint = modeFlag('showDisjointClasses','showDisjointClassesType_graph','showDisjointClassesType_text');
      const equivalent = modeFlag('showEquivalentClasses','showEquivalentClassesType_graph','showEquivalentClassesType_text');
      if (disjoint && equivalent) flag = disjoint;
      else if (disjoint || equivalent) record('hidden',axiom,'Part of DisjointUnion hidden by import settings',
        [root],baseRows(),{flag:disjoint||equivalent,part:disjoint?'disjointClasses':'equivalentClasses',projection:projection()});
    }
    if (keepUnsupported && axiom.annotationOnly) {
      record('unsupported',axiom,'Annotation subject imports as a named individual without an individual declaration',
        [root],baseRows(),{part:'subject',projection:{...projection(),kind:'NamedIndividualDeclaration',iri:axiom.owner}});
    }
    const keptRows = [];
    let retainedSource;
    const fullSourceAxiom = () => retainedSource ??= completeAnnotationRows(attachTree([...baseRows(),...(axiom.inlineAnnotations ?? [])]));
    function annotationRows(annotationRows, encoding, context, recurse) {
      for (const row of annotationRows) {
        const decisions = annotationPlacement(axiom,root,row,encoding,flag);
        if (decisions && (decisions.reason || decisions.flag !== flag)) {
          const {reason, flag:annotationFlag} = decisions;
          if (reason ? keepUnsupported : keepHidden) {
            record(reason?'unsupported':'hidden',axiom,reason||'Axiom annotation hidden by import settings',
              [root], sync ? fullSourceAxiom() : [...baseRows(),...context,...attachTree([row])],
              {flag:annotationFlag,part:'annotation',projection:{...projection(),annotationQuadRefs:ids([row])}});
          }
          continue;
        }
        if (flag) keptRows.push(...context,row);
        if (!keepUnsupported || !recurse) continue;
        for (const nested of rowsByAxiom.get(sourceQuadKey(row)) ?? []) {
          const contextRows = nested.rows.filter(q=>!nested.annotations.includes(q));
          annotationRowsForNested(nested.annotations,contextRows,row,context);
        }
      }
    }
    function annotationRowsForNested(rows, contextRows, baseRow, parentContext) {
      if (!keepUnsupported) return;
      record('unsupported',axiom,'Nested annotation has no diagram placement',[root],
        sync ? fullSourceAxiom() : [...baseRows(),...parentContext,baseRow,...contextRows,...attachTree(rows)],
        {part:'annotation',projection:{...projection(),annotationQuadRefs:ids(rows)}});
    }
    annotationRows(axiom.inlineAnnotations ?? [],'Inline',[],true);
    for (const attachment of attachments) {
      if (!sync && attachment.encoding==='PropertyRdf12') continue;
      if (attachment.encoding==='Nested') {
        annotationRowsForNested(attachment.annotations,attachment.rows,root,[]);
      } else {
        const context = attachment.rows.filter(q=>!attachment.annotations.includes(q));
        annotationRows(attachment.annotations,attachment.encoding,context,true);
      }
    }
    if (flag && !axiom.projection) {
      record('hidden',axiom,'Axiom hidden by import settings',[root],[...baseRows(),...keptRows],{flag});
    }
    if (keepUnsupported && axiom.kind.endsWith('DataPropertyAssertion') && axiom.value?.termType==='Literal') {
      const {value} = axiom;
      const fact = ontology.individuals?.[axiom.owner]?.dataFacts?.find(f =>
        f.p===axiom.property && f.value===value.value && (f.lang||'')===value.language &&
        (f.dt||XSD+'string')===value.datatype.value && !!f.negative===axiom.kind.startsWith('Negative'));
      if (!fact?.qualifierBox) {
        if (value.value==='') issue = 'The assertion row cannot round-trip an empty literal';
        else if (!value.language && datatypeName && !datatypeName(value.datatype.value)) issue = 'The assertion row loses the literal datatype';
      }
    }
    if (keepUnsupported && issue) record('unsupported',axiom,issue,[root],completeAnnotationRows(baseRows()),{
      part:'value', projection:{...projection(),...axiom.projection,
        ...(axiom.value?{lexicalValue:axiom.value.value}:{})}
    });
  }
  for (const {statement, graph, rows} of keepUnsupported ? legacyAxioms : []) {
    if (position.has(sourceQuadKey(quad(statement.subject,statement.predicate,statement.object,graph)))) continue;
    const axiom = {kind:'AxiomAnnotation'};
    record('unsupported',axiom,'OWL axiom annotation has no asserted base statement',rows,attachTree(rows));
  }

  // An RDF 1.2 reifier can describe a schema pattern rather than an asserted
  // triple. Its link is the source anchor when no asserted triple exists.
  for (const {link, statement, annotations, schema} of reifiers) {
    const key = sourceQuadKey(quad(statement.subject,statement.predicate,statement.object,link.graph));
    if (!schema.length && position.has(key)) continue;
    const property = statement.predicate.value;
    const bucket = propertyBucket(statement.predicate) || 'objectProperties';
    const axiom = {kind:schema.length?'PropertyQualifier':'StatementMetadata',bucket,owner:property};
    const flag = keepHidden ? disabled(blockFlags[bucket],'showPropertyQualifiers','showPropertyQualifiersFromRdf12') : undefined;
    if (!keepUnsupported && !flag) continue;
    const definition = ontology[bucket]?.[property];
    const validPattern = definition?.domain.includes(statement.subject.value) &&
      (definition.rangeExpression
        ? store.countQuads(statement.predicate,namedNode(RDFS+'range'),statement.object,null) > 0
        : statement.object.termType==='NamedNode' && (!definition.range.length || definition.range.includes(statement.object.value)));
    if (sync || !schema.length || !validPattern) {
      record('unsupported',axiom,sync ? 'Qualifier synchronization is not implemented' :
        'RDF 1.2 metadata has no matching diagram placement',[link],annotations);
    } else if (flag) {
      record('hidden',axiom,'Property qualifier hidden by import settings',[link],annotations,{flag});
    }
  }
  // Functional Syntax can map one n-ary axiom to several RDF roots. If
  // all recorded roots share a single source axiom, report that axiom once.
  function mergeFunctionalRoots(entries) {
    const bySpan = new Map();
    return entries.filter(entry => {
      if (entry.part || entry.functionalSpans?.length !== 1) return true;
      const {start,end} = entry.functionalSpans[0];
      const key = JSON.stringify([start,end,entry.reason,entry.setting]);
      const first = bySpan.get(key);
      if (!first) {
        bySpan.set(key,entry);
        return true;
      }
      first.quadRefs = [...new Set([...first.quadRefs,...entry.quadRefs])].sort((a,b)=>a-b);
      return false;
    });
  }
  if (keepUnsupported) inventory.unsupported = mergeFunctionalRoots(inventory.unsupported);
  if (keepHidden) inventory.hidden = [...hiddenGroups.values()].map(group=>({...group,axioms:mergeFunctionalRoots(group.axioms)}));
  return inventory;
}

export function formatImportAxiomRdf(quads) {
  const term = value => {
    if (value.termType==='NamedNode') return '<'+value.value+'>';
    if (value.termType==='BlankNode') return '_:'+value.value;
    if (value.termType==='Quad') return '<<( '+statement(value)+' )>>';
    if (value.termType==='Literal') return JSON.stringify(value.value) +
      (value.language?'@'+value.language+(value.direction?'--'+value.direction:''):
        value.datatype && value.datatype!==XSD+'string'?'^^<'+value.datatype+'>':'');
    return value.value;
  };
  const statement = row => [row.subject,row.predicate,row.object].map(term).join(' ');
  return quads.map(row=>statement(row)+(row.graph && row.graph.termType!=='DefaultGraph'?' '+term(row.graph):'')+' .').join('\n');
}

export function printImportAxiomInventory(inventory, ontology, diagramId) {
  if (!inventory) return;
  function text(entry) {
    const span = entry.functionalSpans?.[0];
    if (span && ontology.sourceFunctionalSyntax) return ontology.sourceFunctionalSyntax.slice(span.start,span.end);
    return formatImportAxiomRdf(entry.quadRefs.map(i=>ontology.sourceRdfQuads[i]).filter(Boolean));
  }
  const rows = entries => entries.map(entry=>({
    id:entry.id, type:entry.type, part:entry.part || 'whole', reason:entry.reason,
    ...(entry.setting?{setting:entry.setting}:{}), axiom:text(entry)
  }));
  console.groupCollapsed('OWLGrEd import inventory',diagramId);
  if (inventory.unsupported) {
    console.info('Unsupported axioms: '+inventory.unsupported.length);
    if (inventory.unsupported.length) console.table(rows(inventory.unsupported));
  }
  if (inventory.hidden) {
    console.info('Hidden by import settings: '+inventory.hidden.reduce((sum,group)=>sum+group.axioms.length,0));
    for (const group of inventory.hidden) {
      console.groupCollapsed(group.label+' ('+group.axioms.length+')');
      console.table(rows(group.axioms));
      console.groupEnd();
    }
  }
  console.groupEnd();
}
