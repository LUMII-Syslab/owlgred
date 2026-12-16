/**
 * syncOntology.js - OWLGrEd read-only delta planner and review stage (v0.5)
 *
 * Inputs:
 *   oldOntology     readExistingDiagram() output, including optional _graphics indexes
 *   newOntology     saveOntologyN3() or saveOntologyRDFlib() output
 *   syncParameters  options returned by load_ontology_OWLGrEd.js upload form
 *   importSettings  existing OWLGrEd import parameters; deliberately NOT used to
 *                   filter semantic changes. visualizeOntology() owns display rules.
 *
 * Output: { version, mode, parameters, ontology (delta only), changes, summary, report, warnings, metadata }
 *
 * This module performs NO collection calls, writes, layout, or rendering.
 * reviewSyncChanges() resolves Review to Keep and returns only approved delta operations.
 * Explicit 'delete' of missing compartments/rows is planned for exact-match
 * graphical removal, subject to live validation by the renderer.
 * It is intentionally conservative, NOT a graphical-write-ready diff.
 * Ambiguous restrictions, missing graphical ownership, blank nodes, and
 * redundant representations still require review before graphical deletion.
 */

import { isBuiltInDatatype } from '../shared/qualifiersRdf12_OWLGrEd.js';
import { propertyPairKey, projectPropertyDisjointness, projectPropertyEquivalence, projectPropertyHierarchy, projectPropertyInverses, subPropertyPairKey, withNamedPropertyPairs } from '../shared/propertyDisjointness_OWLGrEd.js';
import { classKeyIdentity, projectClassKeys } from '../shared/classKeys_OWLGrEd.js';
import { decodePropertyListCell, projectPropertyChains, propertyChainIdentity } from '../shared/propertyChains_OWLGrEd.js';
import { parse as parseManchester } from '../grammars/class_expression_grammar_parser_OWLGrEd.js';
import { parse as parseDataRange } from '../grammars/data_range_grammar_parser_OWLGrEd.js';
import { connectedAnnotationIdentity, connectedAnnotationTerm, connectedAnnotationVisible, hasLegacyAnnotationRoute, standardAnnotationIri }
  from '../shared/connectedAnnotation_OWLGrEd.js';

export const SYNC_DEFAULT_PARAMETERS = Object.freeze({
  addNewElements: true,
  updateExistingElements: true,
  missingElements: 'keep',
  missingRelationships: 'review',
  missingCompartmentRows: 'review',
  conflictPolicy: 'review',
  namespacePolicy: 'merge',
  newElementPlacement: 'near'
});

const ENUMS = Object.freeze({
  missingElements: ['keep', 'review', 'delete'],
  missingRelationships: ['keep', 'review', 'delete'],
  missingCompartmentRows: ['keep', 'review', 'delete'],
  conflictPolicy: ['review', 'keep', 'new'],
  namespacePolicy: ['merge', 'replace', 'keep'],
  newElementPlacement: ['near', 'auto', 'none']
});

const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL = 'http://www.w3.org/2002/07/owl#';
const INDIVIDUAL_SYMMETRIC = Object.freeze({
  [OWL + 'sameAs']: 'Same individual',
  [OWL + 'differentFrom']: 'Different individuals'
});
const BUCKETS = Object.freeze({
  classes: { label: 'Class', graphicalType: 'Class' },
  individuals: { label: 'Individual', graphicalType: 'Object' },
  objectProperties: { label: 'Object property', graphicalType: 'ObjectProperty' },
  dataProperties: { label: 'Data property', graphicalType: 'DataProperty' },
  annotationProperties: { label: 'Annotation property', graphicalType: 'AnnotationProperty' },
  dataTypes: { label: 'Datatype', graphicalType: 'DataType' }
});

// Mirrored/derived fields are deliberately omitted: Class.instances mirrors
// Individual.types; Class.dataProperties/objectProperties mirror property
// domains. Emitting both would give duplicate proposed operations.
const FIELD_SCHEMA = Object.freeze({
  classes: {
    scalar: [],
    sets: ['superClasses'],
    rows: ['restrictions']
  },
  individuals: {
    scalar: [],
    sets: ['types'],
    rows: ['dataFacts', 'objFacts']
  },
  objectProperties: {
    // Object-property multiplicity is attached to an Association occurrence/end.
    // It is compared by (property IRI, domain, range) separately below.
    scalar: [],
    sets: ['domain', 'range', 'superProperties'],
    characteristics: true
  },
  dataProperties: {
    scalar: ['rangeExpression', 'multiplicity'],
    sets: ['domain', 'range', 'superProperties'],
    rows: [],
    characteristics: true
  },
  annotationProperties: {
    scalar: [],
    sets: ['domain', 'range', 'superProperties'],
    rows: []
  },
  dataTypes: {
    scalar: ['base', 'definitionExpression'],
    sets: ['equivalentDatatypes', 'disjointDatatypes'],
    rows: ['restrictions']
  }
});

// The seven OWL ObjectProperty flags have distinct graphical compartments on
// each Association end (the inverse role uses the same name plus 'Inv').
export const ASSOCIATION_CHARACTERISTICS = Object.freeze({
  FunctionalProperty: 'Functional',
  InverseFunctionalProperty: 'InverseFunctional',
  TransitiveProperty: 'Transitive',
  SymmetricProperty: 'Symmetric',
  AsymmetricProperty: 'Asymmetric',
  ReflexiveProperty: 'Reflexive',
  IrreflexiveProperty: 'Irreflexive'
});

// Symmetric OWL links are compared once as an unordered pair, even when one
// reader stores both directions and another stores one asserted direction.
const SYMMETRIC_RELATIONS = Object.freeze([
  { bucket: 'classes', field: 'equivalentClasses', label: 'Equivalent classes' },
  { bucket: 'classes', field: 'disjointWith', label: 'Disjoint classes' },
  { bucket: 'classes', field: 'complementOf', label: 'Complement classes' },
  { bucket: 'annotationProperties', field: 'equivalentProperties', label: 'Equivalent annotation properties' },
  { bucket: 'annotationProperties', field: 'disjointProperties', label: 'Disjoint annotation properties' }
]);

const CLASS_EXPRESSION_ROOTS = Object.freeze({
  superClassExpressions: ['SuperClasses', 'SuperClass'],
  equivalentClassExpressions: ['EquivalentClasses', 'EquivalentClass'],
  disjointClassExpressions: ['DisjointClasses', 'DisjointClass']
});

const GROUPS = Object.freeze({
  allEquivalentClasses: 'Equivalent class group',
  allDisjointClasses: 'Disjoint class group',
  allDifferent: 'Different individuals group',
  sameAsGroups: 'Same individuals group'
});

export function normalizeSyncParameters(parameters = {}) {
  const input = isRecord(parameters) ? parameters : {};
  const normalized = { ...SYNC_DEFAULT_PARAMETERS };
  for (const key of ['addNewElements', 'updateExistingElements']) {
    if (typeof input[key] === 'boolean') normalized[key] = input[key];
  }
  for (const [key, allowed] of Object.entries(ENUMS)) {
    if (allowed.includes(input[key])) normalized[key] = input[key];
  }
  return normalized;
}

function isRecord(value) {
  return value !== null && typeof value === 'object' && !Array.isArray(value);
}

function objectOrEmpty(value) { return isRecord(value) ? value : {}; }
function arrayOrEmpty(value) { return Array.isArray(value) ? value : []; }
function uniqueSorted(items) { return [...new Set(items)].sort(); }

/** Stable, JSON-safe value fingerprint; strips reader/graphical bookkeeping. */
function sanitize(value, field = '') {
  if (value instanceof Set) return [...value].map(v => sanitize(v, field)).sort(compareSerialized);
  if (Array.isArray(value)) {
    const items = value.map(v => sanitize(v, field));
    // Within a class key, property order is irrelevant; within property chains
    // it is semantically significant. Do not sort arbitrary other arrays.
    if (field === 'keyItems' || field === 'keys') items.sort(compareSerialized);
    return items;
  }
  if (isRecord(value)) {
    const result = {};
    for (const key of Object.keys(value).sort()) {
      if (key.startsWith('_') || key === 'bnode' || key === 'prefixed' ||
          key === 'label') continue;
      result[key] = sanitize(value[key], key === 'keys' ? 'keyItems' : field);
    }
    return result;
  }
  return value === undefined ? null : value;
}
function serialize(value, field = '') { return JSON.stringify(sanitize(value, field)); }
function compareSerialized(a, b) { return JSON.stringify(a).localeCompare(JSON.stringify(b)); }
function same(a, b, field = '') { return serialize(a, field) === serialize(b, field); }

function compactName(iri, ontology) {
  if (typeof iri !== 'string') return String(iri ?? '(unnamed)');
  const prefixes = objectOrEmpty(ontology?.prefixes);
  // Prefer an explicit longest prefix; never use display names as identity.
  let candidate = iri;
  let bestLength = -1;
  for (const [prefix, base] of Object.entries(prefixes)) {
    if (typeof base !== 'string' || !base || !iri.startsWith(base) || base.length < bestLength) continue;
    if (base.length === bestLength && prefix !== '' && prefix !== ':') continue;
    const local = iri.slice(base.length);
    if (!local) continue;
    bestLength = base.length;
    candidate = prefix === '' || prefix === ':' ? local : `${prefix}:${local}`;
  }
  return candidate;
}

function graphicalReferences(oldOntology, bucket, iri) {
  const entity = oldOntology?.[bucket]?.[iri];
  const graphics = arrayOrEmpty(entity?._graphics);
  const semanticIndex = objectOrEmpty(oldOntology?._semanticIndex);
  const diagramElements = objectOrEmpty(oldOntology?._diagramElements);
  const expected = JSON.stringify(['OWLGrEd', 1, BUCKETS[bucket].graphicalType, iri]);
  const ids = new Set();
  const semanticKeys = new Set();
  let ambiguous = false;
  for (const graphic of graphics) {
    if (!graphic || typeof graphic !== 'object') continue;
    if (graphic.elementId) ids.add(graphic.elementId);
    if (graphic.semanticKey) semanticKeys.add(graphic.semanticKey);
    if (graphic.semanticKeyStatus && graphic.semanticKeyStatus !== 'unique') ambiguous = true;
  }
  if (semanticIndex[expected]) ids.add(semanticIndex[expected]);
  for (const id of ids) {
    const g = diagramElements[id];
    if (g?.semanticKey) semanticKeys.add(g.semanticKey);
    if (g?.semanticKeyStatus && g.semanticKeyStatus !== 'unique') ambiguous = true;
  }
  return {
    elementIds: [...ids].sort(),
    semanticKeys: [...semanticKeys].sort(),
    status: ambiguous ? 'ambiguous' : ids.size ? 'candidate' : 'unresolved'
  };
}

function resultBuilder(oldOntology, newOntology, parameters) {
  const result = {
    version: 3,
    mode: 'preview',
    parameters,
    changes: [],
    summary: {},
    report: { title: 'Ontology synchronization preview', sections: [] },
    warnings: [],
    metadata: {
      semanticOnly: true,
      importParametersApplied: false,
      graphicalWritesAllowed: false,
      canApplyAutomatically: false,
      // No saved baseline means this is a two-way diff; manual edits cannot
      // reliably be distinguished from changes introduced by a new OWL file.
      threeWayConflictDetection: false,
      // Connected Annotation support is limited to named Classes and Individuals.
      deferredFeatures: ['qualifiers', 'classifierValues', 'otherAnnotationBoxTargets']
    }
  };
  const note = (code, message, detail) => {
    if (!result.warnings.some(x => x.code === code && x.detail === detail)) {
      result.warnings.push({ code, message, ...(detail === undefined ? {} : { detail }) });
    }
  };

  function add(change) {
    const policy = decidePolicy(change, parameters);
    const graphic = change.bucket && change.iri && oldOntology?.[change.bucket]?.[change.iri]
      ? graphicalReferences(oldOntology, change.bucket, change.iri)
      : { elementIds: [], semanticKeys: [], status: 'unresolved' };
    let status = policy.status;
    let reason = policy.reason || null;
    if (graphic.status === 'ambiguous' && change.operation !== 'add' &&
        !(change.bucket==='objectProperties' &&
          ['associationPropertyRelation','associationAnnotation','associationPropertyChain'].includes(change.field) &&
          typeof (change.oldValue ?? change.newValue)?.propertyIri==='string' &&
          typeof (change.oldValue ?? change.newValue)?.domainIri==='string' &&
          typeof (change.oldValue ?? change.newValue)?.rangeIri==='string')) {
      // Multiple DISTINCT Association occurrences may share one property IRI.
      // Each per-row task is validated against its exact ordered Class pair.
      status = 'review';
      reason = 'Existing graphical element has ambiguous semantic matching';
    }
    if (change.uncertain && !(['anonymousSubclassLine','anonymousInstanceOfLine'].includes(change.field) && policy.status==='kept')) {
      status = 'review';
      reason = change.uncertain;
    }
    // Adding a textual ObjectProperty Attribute to an existing Class is an
    // in-place change to that Class, not an independent new graphical box.
    if (change.bucket === 'classes' &&
        ['attributes','attributeItems'].includes(change.field) &&
        (change.newValue ?? change.oldValue)?.kind === 'object' &&
        parameters.updateExistingElements === false) {
      status = 'kept';
      reason = 'updateExistingElements=false: existing Class object-property attributes are unchanged';
    }
    // A new graphical occurrence on an EXISTING object property changes its
    // representation. Respect both the Add and Update sync toggles.
    if (change.operation==='add' && change.category==='relationship' &&
        change.bucket==='objectProperties' && change.field==='associationLinks' &&
        (oldOntology?.objectProperties?.[change.newValue?.propertyIri] ||
         (change.newValue?.inversePartnerIri &&
          oldOntology?.objectProperties?.[change.newValue.inversePartnerIri])) &&
        !parameters.updateExistingElements) {
      status='kept';
      reason='updateExistingElements=false: existing object-property Associations and inverse roles are unchanged';
    }
    // Multiplicity is an in-place change to an Association's existing end.
    // Do not bypass an explicit freeze of existing elements even for a
    // separately approved missing-compartment-row removal.
    // A flag is a row on an EXISTING Association end, even if its semantic
    // transition is false -> true. The addNewElements toggle controls new
    // graphical elements, NOT an in-place flag on an existing line.
    if (change.bucket==='objectProperties' &&
        ['associationCharacteristic','associationPropertyRelation','associationAnnotation','associationPropertyChain'].includes(change.field) &&
        parameters.updateExistingElements===false) {
      status='kept';
      reason='updateExistingElements=false: existing Association compartments are unchanged';
    }
    if (change.bucket==='objectProperties' && change.field==='associationMultiplicity' &&
        parameters.updateExistingElements===false) {
      status='kept';
      reason='updateExistingElements=false: Association multiplicity is unchanged';
    }
    // A new rdf:type on an EXISTING Object is an edit to that Object; a
    // separate new Object entity is still controlled by addNewElements.
    // Creating an InstanceOf line also requires the renderer's Add permission.
    if (change.bucket==='individuals' && change.field==='types' &&
        change.category==='relationship') {
      if (parameters.updateExistingElements===false) {
        status='kept';
        reason='updateExistingElements=false: existing Individual class assertions are unchanged';
      } else if (change.operation==='add' && !change.uncertain &&
                 graphic.status!=='ambiguous') {
        status='planned';reason=null;
      }
    }
    // ObjectList row edits target an existing graphical box, not a new
    // individual entity. Row deletions also remove a ClassAssertion.
    if (change.bucket==='classes' && change.field==='objectListRow') {
      const oldValue=change.oldValue, newValue=change.newValue;
      const hasRemovedCells=change.operation==='update' &&
        objectListRemovedCells(oldValue?.items,newValue?.items);
      const removesMembership=change.operation==='remove';
      if (change.uncertain || !parameters.updateExistingElements &&
          (change.operation!=='add' || objectListHasBox(oldOntology,change.iri))) {
        status=change.uncertain?'review':'kept';
        reason=change.uncertain || 'updateExistingElements=false';
      } else if ((hasRemovedCells || removesMembership) &&
          (parameters.missingCompartmentRows!=='delete' ||
           (removesMembership && parameters.missingRelationships!=='delete'))) {
        status='kept';
        reason='ObjectList row removal requires missingCompartmentRows=delete; membership also requires missingRelationships=delete';
      } else if (change.operation==='add' && !objectListHasBox(oldOntology,change.iri) &&
          !parameters.addNewElements) {
        status='kept';reason='addNewElements=false: new ObjectList boxes disabled';
      } else {
        status='planned';reason=null;
      }
    }
    // AnnotationProperty/DataType fields are edits to an existing box.
    // addNewElements controls new boxes; updateExistingElements controls
    // additional rows and field values inside boxes already on the diagram.
    if (['annotationProperties','dataTypes'].includes(change.bucket) &&
        change.category !== 'entity') {
      if (!parameters.updateExistingElements) {
        status='kept';
        reason='updateExistingElements=false: existing named box remains unchanged';
      } else if (change.operation==='add' && graphic.status!=='ambiguous' &&
                 !change.uncertain) {
        status='planned';
        reason=null;
      }
    }
    if (change.bucket==='annotationProperties' &&
        ['domain','range','superProperties'].includes(change.field) &&
        change.category==='relationship' && change.operation==='remove') {
      status=parameters.updateExistingElements && graphic.status!=='ambiguous' &&
        !change.uncertain && parameters.missingCompartmentRows==='delete' &&
        typeof change.oldValue==='string' && !change.oldValue.startsWith('_:')
          ? 'planned' : 'kept';
      reason=status==='kept'
        ? 'AnnotationProperty compartment removal requires updateExistingElements and missingCompartmentRows=delete'
        : null;
    }
    // An explicit 'Delete missing compartments / rows' choice authorizes
    // removal of exact-matched rows. The renderer still checks the live
    // compartment and its owner before any write. Entity and relationship
    // removals are different: their graphical dependencies need review.
    const exactAssociationRelation = change.category === 'relationship' &&
      change.bucket === 'objectProperties' && change.field === 'associationLinks' &&
      typeof change.oldValue?.propertyIri === 'string' &&
      typeof change.oldValue?.domainIri === 'string' &&
      typeof change.oldValue?.rangeIri === 'string';
    const verifiedRestrictionLine = change.category === 'relationship' &&
      change.bucket === 'classes' && change.field === 'restrictionLine' &&
      typeof change.oldValue?.subjectIri === 'string' &&
      typeof change.oldValue?.fillerIri === 'string' &&
      typeof change.oldValue?.propertyIri === 'string';
    const namedClassRelation = change.category === 'relationship' &&
      change.bucket === 'classes' &&
      ['equivalentClasses','disjointWith','complementOf'].includes(change.field) &&
      Array.isArray(change.oldValue) && change.oldValue.length === 2 &&
      change.oldValue.every(v => typeof v === 'string' && v && !v.startsWith('_:'));
    const namedSuperclassRelation = change.category === 'relationship' &&
      change.bucket === 'classes' && change.field === 'superClasses' &&
      typeof change.oldValue === 'string' && !change.oldValue.startsWith('_:');
    const individualTextPair = change.category==='relationship' &&
      change.bucket==='individuals' &&
      [OWL+'sameAs',OWL+'differentFrom'].includes(change.field) &&
      Array.isArray(change.oldValue) && change.oldValue.length===2 &&
      change.oldValue.every(v=>typeof v==='string' && !!v && !v.startsWith('_:'));
    const individualTextType = change.category==='relationship' &&
      change.bucket==='individuals' && change.field==='types' &&
      typeof change.oldValue==='string' && !!change.oldValue &&
      !change.oldValue.startsWith('_:');
    if (change.operation === 'remove' && policy.requested === 'delete' &&
        !['compartment', 'annotation', 'assertion'].includes(change.category) &&
        !(change.bucket==='annotationProperties' && ['domain','range','superProperties'].includes(change.field) &&
          parameters.missingCompartmentRows==='delete') &&
        !['allDisjointClasses','allEquivalentClasses','allDifferent','sameAsGroups'].includes(change.field) &&
        !['anonymousSubclassLine','anonymousInstanceOfLine'].includes(change.field) &&
        !namedSuperclassRelation && !namedClassRelation && !exactAssociationRelation && !verifiedRestrictionLine && !individualTextType && !individualTextPair) {
      status = 'review';
      reason = 'Deletion requested; graphical ownership and dependencies must be checked';
    }
    if (change.operation === 'remove' && policy.requested === 'replace' &&
        change.category === 'namespace') {
      status = 'review';
      reason = 'Namespace removal requires checking prefixed displays and references';
    }
    // Existing named boxes must have a unique graphical identity even for
    // ADD operations (new compartments are edits to that box).
    if (['annotationProperties','dataTypes'].includes(change.bucket) &&
        change.category!=='entity' && graphic.status==='ambiguous') {
      status='review';
      reason='Existing named box has an ambiguous graphical identity';
    }
    const entry = {
      id: `sync-${String(result.changes.length + 1).padStart(5, '0')}`,
      operation: change.operation,
      category: change.category,
      bucket: change.bucket ?? null,
      iri: change.iri ?? null,
      field: change.field ?? null,
      title: change.title,
      description: change.description ?? '',
      oldValue: change.oldValue === undefined ? null : cloneSyncData(change.oldValue),
      newValue: change.newValue === undefined ? null : cloneSyncData(change.newValue),
      status,
      requestedPolicy: policy.requested,
      reason,
      ...(change.category==='annotation' && change.uncertain ? {uncertain:change.uncertain} : {}),
      graphical: graphic,
      // Never pass this preview directly to destructive write methods.
      approved: false
    };
    if (status==='review' && !change.uncertain && change.field==='anonymousSubclassLine' &&
        change.operation==='remove' && change.oldValue.lineId) {
      entry.reviewDelete = {
        lineId:change.oldValue.lineId,
        annotations:cloneSyncData(oldOntology._anonymousSubclassAnnotationRows?.[change.oldValue.lineId]?.annotations ?? [])
      };
    }
    result.changes.push(entry);
    if (status === 'review' && change.uncertain) note('UNSAFE_MATCH',
      'Some changes need manual review before graphical operations.', change.uncertain);
    return entry;
  }
  return { result, add, note };
}

function decidePolicy(change, parameters) {
  const value = change.oldValue ?? change.newValue;
  if (change.field==='anonymousSubclassLine') {
    if (!parameters.updateExistingElements || change.keep)
      return {requested:'keep',status:'kept',reason:change.keep};
    if (change.operation==='add' && (!parameters.addNewElements || parameters.newElementPlacement==='none'))
      return {requested:'keep',status:'kept',reason:'The sync settings do not allow placing a new Generalization'};
    if (change.operation==='remove' && (parameters.missingRelationships==='keep' ||
        value.annotated && parameters.missingCompartmentRows==='keep'))
      return {requested:'keep',status:'kept',reason:'The sync settings keep the relationship or its annotations'};
    if (change.uncertain || change.operation==='remove' && (parameters.missingRelationships!=='delete' ||
        value.annotated && parameters.missingCompartmentRows!=='delete'))
      return {requested:'review',status:'review',reason:change.uncertain ||
        'Removing the Generalization requires Delete for the relationship and any Annotation rows'};
    return {requested:change.operation==='add'?'add':'delete',status:'planned'};
  }
  if (change.field==='classNameExpression') {
    if (!parameters.updateExistingElements) return {requested:'keep',status:'kept'};
    if (change.operation==='add') return {requested:'update',status:'planned'};
    const rules = [parameters.missingRelationships,parameters.missingCompartmentRows];
    const requested = rules.includes('keep') ? 'keep' : rules.includes('review') ? 'review' : 'delete';
    return {requested,status:requested==='delete' ? 'planned' : requested==='review' ? 'review' : 'kept',
      reason:requested==='delete' ? null : 'Replacing or removing the assertion requires both Delete settings'};
  }
  if (change.field==='anonymousInstanceOfLine') {
    if (change.operation==='add') {
      if (!parameters.addNewElements || !parameters.updateExistingElements || parameters.newElementPlacement==='none')
        return {requested:'keep',status:'kept',reason:'The sync settings do not allow adding an InstanceOf line to existing boxes'};
      return {requested:'add',status:change.uncertain?'review':'planned'};
    }
    if (parameters.missingRelationships==='keep' || value.annotated && parameters.missingCompartmentRows==='keep')
      return {requested:'keep',status:'kept',reason:'The sync settings keep the InstanceOf line or its annotations'};
    if (change.uncertain || parameters.missingRelationships==='review' ||
        value.annotated && parameters.missingCompartmentRows==='review')
      return {requested:'review',status:'review',reason:'Decide whether to remove the saved InstanceOf line'};
    return {requested:'delete',status:'planned'};
  }
  if (change.field==='inverseOf' && change.bucket==='objectProperties') {
    if (change.keep) return {requested:'keep',status:'kept',reason:change.keep};
    return {requested:'review',status:'review',reason:change.uncertain};
  }
  if (value?.disjointPair || value?.equivalentPair || value?.subPropertyPair || ['associationPropertyChain','keys'].includes(change.field)) {
    if (!parameters.updateExistingElements) return {requested:'keep',status:'kept'};
    if (change.operation==='add') return {requested:'update',status:'planned'};
    const rules = [parameters.missingRelationships,parameters.missingCompartmentRows];
    const requested = rules.includes('keep') ? 'keep' : rules.includes('review') ? 'review' : 'delete';
    return {requested,status:requested==='delete' ? 'planned' : requested==='review' ? 'review' : 'kept',
      reason:requested==='delete' ? null : 'Removing this axiom requires Delete for missing relationships and compartment rows'};
  }
  if (change.field==='forkDefinition') return change.keep
    ? {requested:'keep',status:'kept',reason:change.keep}
    : {requested:'update',status:'planned'};
  if (['allEquivalentClasses','allDifferent','sameAsGroups'].includes(change.field) && change.keep)
    return {requested:'keep',status:'kept',reason:change.keep};
  if (['allDisjointClasses','allEquivalentClasses','allDifferent','sameAsGroups'].includes(change.field) && change.operation==='remove') {
    const requested = parameters.missingRelationships;
    if (!parameters.updateExistingElements || requested==='keep') return {requested:'keep',status:'kept'};
    return {requested,status:requested==='delete'?'planned':'review',
      reason:requested==='review'?'Group removal requires Review':null};
  }
  if (change.field==='connectedAnnotation') {
    if (change.operation==='add') {
      const allowed = parameters.addNewElements && parameters.newElementPlacement!=='none' &&
        (change.newValue?.newTarget || parameters.updateExistingElements);
      return {requested:allowed?'add':'keep',status:allowed?'planned':'kept'};
    }
    if (!parameters.updateExistingElements) return {requested:'keep',status:'kept'};
    if (['update','repair'].includes(change.operation)) return {requested:'update',status:'planned'};
    const rules = [parameters.missingElements,parameters.missingRelationships,parameters.missingCompartmentRows];
    const requested = rules.includes('keep') ? 'keep' : rules.includes('review') ? 'review' : 'delete';
    return {requested,status:requested==='delete'?'planned':requested==='review'?'review':'kept',
      reason:requested==='delete' ? null :
        'Removing a connected Annotation requires Delete for missing elements, relationships, and compartment rows'};
  }
  if (['ontologyAnnotation', 'axiomAnnotation'].includes(change.field)) {
    if (change.operation === 'add' && change.field === 'ontologyAnnotation')
      return {requested: parameters.addNewElements ? 'add' : 'keep',
        status: parameters.addNewElements ? 'planned' : 'kept'};
    if (!parameters.updateExistingElements) return {requested:'keep', status:'kept'};
    const replacesAnnotation = change.operation==='update' && change.oldValue?.anonymousSubclass;
    const requested = change.operation==='remove' || replacesAnnotation ? parameters.missingCompartmentRows : 'update';
    return {requested, status: requested === 'keep' ? 'kept' : requested === 'review' ? 'review' : 'planned'};
  }

  if (change.category==='compartment' && change.bucket==='classes' &&
      Object.hasOwn(CLASS_EXPRESSION_ROOTS, change.field)) {
    if (change.operation==='add') {
      const allowed = change.newValue?.newClass ? parameters.addNewElements : parameters.updateExistingElements;
      return {requested: allowed ? 'update' : 'keep', status: allowed ? 'planned' : 'kept'};
    }
    if (change.operation==='update' && !change.newValue?.replacesExpression) {
      const allowed = parameters.updateExistingElements;
      return {requested:allowed ? 'update' : 'keep', status:allowed ? 'planned' : 'kept'};
    }
    const {missingCompartmentRows, missingRelationships, updateExistingElements} = parameters;
    if (!updateExistingElements || [missingCompartmentRows, missingRelationships].includes('keep'))
      return {requested:'keep', status:'kept'};
    const approved = missingCompartmentRows==='delete' && missingRelationships==='delete';
    return {requested:approved?'delete':'review', status:approved?'planned':'review',
      reason:approved ? null : 'Replacing or removing a textual Class axiom needs both missing Relationships and missing Compartment rows set to Delete'};
  }

  if (change.bucket === 'objectProperties' &&
      ['associationCharacteristic','associationPropertyRelation','associationAnnotation','associationPropertyChain'].includes(change.field) &&
      change.operation === 'add') {
    // A flag is an edit to an existing line, not the creation of an element.
    return { requested: parameters.updateExistingElements ? 'update' : 'keep',
      status: parameters.updateExistingElements ? 'planned' : 'kept' };
  }
  // Adding an assertion to an EXISTING graphical owner is an update, not
  // necessarily a new graphical element (LinkObject inverse role, existing
  // standalone assertion box, or a nested Object data-fact compartment).
  // The renderer enforces addNewElements when a new line/box is required.
  if (change.bucket==='individuals' &&
      ['objFacts','dataFacts'].includes(change.field) &&
      change.category==='assertion' && change.operation==='add') {
    return {requested:parameters.updateExistingElements?'update':'keep',
      status:parameters.updateExistingElements?'planned':'kept'};
  }
  if (change.category === 'namespace') {
    if (change.operation === 'add') return {
      requested: parameters.namespacePolicy,
      status: parameters.namespacePolicy === 'keep' ? 'kept' : 'planned'
    };
    if (change.operation === 'remove') return {
      requested: parameters.namespacePolicy,
      status: parameters.namespacePolicy === 'replace' ? 'review' : 'kept'
    };
    // Confirmed rule: a changed mapping for an existing prefix is ALWAYS a
    // review conflict, even if the namespace form requested Replace.
    return { requested: parameters.namespacePolicy, status: 'review',
      reason: 'Same prefix maps to different namespace IRIs' };
  }
  if (change.operation === 'add') return {
    requested: parameters.addNewElements ? 'add' : 'keep',
    status: parameters.addNewElements ? 'planned' : 'kept'
  };
  if (change.operation === 'update') return {
    requested: parameters.updateExistingElements ? 'update' : 'keep',
    status: parameters.updateExistingElements ? 'planned' : 'kept'
  };
  if (change.operation === 'remove') {
    const key = change.category === 'entity' ? 'missingElements' :
      change.category === 'relationship' || change.category === 'group' ? 'missingRelationships' :
      'missingCompartmentRows';
    const p = parameters[key];
    // Review still defaults to Keep. Explicit Delete for a compartment/row
    // becomes planned, subject to the renderer's exact-live-match safeguards.
    // Other deletion categories remain review-only until dependency handling
    // and ownership checks are implemented. A named superclass is special:
    // the renderer separately validates a textual row or direct Generalization
    // line or a fork subclass connector before removing it. Other relationship
    // deletions remain deferred.
    const exactRow = key === 'missingCompartmentRows' &&
      ['compartment', 'annotation', 'assertion'].includes(change.category);
    const annotationPropertySuperRow = change.bucket==='annotationProperties' &&
      change.field==='superProperties' && change.category==='relationship' &&
      typeof change.oldValue==='string' && !change.oldValue.startsWith('_:');
    // A named superclass removal can be approved semantically. The renderer
    // still checks each graphical representation against live diagram state:
    // textual SuperClasses rows, direct Generalization lines and fork subclass links.
    const exactAssociationRelation = key === 'missingRelationships' &&
      change.category === 'relationship' && change.bucket === 'objectProperties' &&
      change.field === 'associationLinks' &&
      typeof change.oldValue?.propertyIri === 'string' &&
      typeof change.oldValue?.domainIri === 'string' &&
      typeof change.oldValue?.rangeIri === 'string';
    const verifiedRestrictionLine = key === 'missingRelationships' &&
      change.category === 'relationship' && change.bucket === 'classes' &&
      change.field === 'restrictionLine' &&
      typeof change.oldValue?.subjectIri === 'string' &&
      typeof change.oldValue?.fillerIri === 'string' &&
      typeof change.oldValue?.propertyIri === 'string';
    // Binary named Class relationships are safe to propose for removal. The
    // renderer independently verifies the line/group, live endpoints and
    // connected-element dependencies before any graphical deletion.
    const namedClassRelation = key === 'missingRelationships' &&
      change.category === 'relationship' && change.bucket === 'classes' &&
      ['equivalentClasses','disjointWith','complementOf'].includes(change.field) &&
      Array.isArray(change.oldValue) && change.oldValue.length === 2 &&
      change.oldValue.every(v => typeof v === 'string' && v && !v.startsWith('_:'));
    const namedSuperclassRelation = key === 'missingRelationships' &&
      change.category === 'relationship' && change.bucket === 'classes' &&
      change.field === 'superClasses' && typeof change.oldValue === 'string' &&
      !change.oldValue.startsWith('_:');
    // An Object.ClassName is a single textual rdf:type. Approve the semantic
    // removal only when explicitly requested; the renderer must still prove
    // that the exact ClassName cell owns the assertion (not an InstanceOf line).
    const individualTextPair = key==='missingRelationships' &&
      change.category==='relationship' && change.bucket==='individuals' &&
      [OWL+'sameAs',OWL+'differentFrom'].includes(change.field) &&
      Array.isArray(change.oldValue) && change.oldValue.length===2 &&
      change.oldValue.every(v=>typeof v==='string' && !!v && !v.startsWith('_:'));
    const individualTextType = key === 'missingRelationships' &&
      change.category === 'relationship' && change.bucket === 'individuals' &&
      change.field === 'types' && typeof change.oldValue === 'string' &&
      !!change.oldValue && !change.oldValue.startsWith('_:');
    return {
      requested: p,
      status: p === 'keep' ? 'kept' :
        (p === 'delete' && (exactRow || annotationPropertySuperRow || namedSuperclassRelation || namedClassRelation || exactAssociationRelation || verifiedRestrictionLine || individualTextType || individualTextPair) ? 'planned' : 'review')
    };
  }
  return { requested: parameters.conflictPolicy, status: 'review' };
}

function summarize(result) {
  const summary = {
    total: result.changes.length,
    added: 0, updated: 0, removed: 0,
    planned: 0, review: 0, kept: 0, approved: 0,
    byCategory: {},
    byBucket: {}
  };
  for (const c of result.changes) {
    if (c.operation === 'add') summary.added++;
    if (c.operation === 'update') summary.updated++;
    if (c.operation === 'remove') summary.removed++;
    summary[c.status] = (summary[c.status] || 0) + 1;
    summary.byCategory[c.category] = (summary.byCategory[c.category] || 0) + 1;
    if (c.bucket) summary.byBucket[c.bucket] = (summary.byBucket[c.bucket] || 0) + 1;
  }
  result.summary = summary;
  const categories = ['entity', 'relationship', 'annotation', 'assertion', 'compartment', 'field', 'group', 'namespace', 'axiom'];
  result.report.sections = categories.map(category => {
    const changes = result.changes.filter(c => c.category === category);
    return {
      category,
      title: ({ entity: 'Entities', relationship: 'Relationships', annotation: 'Annotations',
        assertion: 'Individual assertions', compartment: 'Rows and compartments',
        field: 'Field values', group: 'Relationship groups', namespace: 'Namespaces',
        axiom: 'Axioms requiring normalization' })[category],
      items: changes.map(({id,title,description,status,reason,namespaceReview,identityReview,reviewBlocker})=>({
        id,title,description,status,...(reason ? {reason} : {}),
        ...(namespaceReview ? {namespaceReview} : {}),...(identityReview ? {identityReview} : {}),
        ...(reviewBlocker ? {reviewBlocker} : {})
      }))
    };
  }).filter(s => s.items.length);
  return result;
}

/** Human-readable plain text preview; no UI/runtime dependencies. */
export function formatSyncReport(result) {
  const s = result?.summary || {};
  const lines = [
    'Ontology synchronization preview (no diagram changes made)',
    `Detected: ${s.total || 0} changes - ${s.added || 0} additions, ${s.updated || 0} updates, ${s.removed || 0} removal candidates.`,
    result?.mode === 'reviewed'
      ? `Decisions: ${s.approved || 0} approved, ${s.kept || 0} kept (Review defaults to Keep).`
      : `Policies: ${s.planned || 0} planned, ${s.review || 0} require review, ${s.kept || 0} kept.`
  ];
  for (const section of result?.report?.sections || []) {
    lines.push('', section.title + ':');
    for (const item of section.items) {
      lines.push(`  [${item.status}] ${item.title}${item.description ? ' - ' + item.description : ''}${item.reason ? ' (' + item.reason + ')' : ''}`);
      if (item.reviewBlocker)
        lines.push('    Keep only · '+item.reviewBlocker.detail,'    '+item.reviewBlocker.check);
      const review = item.identityReview ?? item.namespaceReview;
      if (review) {
        const saved = item.identityReview?.savedFromDefault ? 'Saved default namespace used to infer identity' : 'Saved IRI';
        lines.push(`    ${saved} - ${review.saved ?? 'None recorded'}`,
          `    Uploaded IRI - ${review.uploaded ?? 'None declared'}`);
        for (const use of review.uses ?? [])
          lines.push('    '+[use.name,use.type,use.owner,use.field].filter(Boolean).join(' · '));
      }
    }
  }
  if (result?.warnings?.length) {
    lines.push('', 'Warnings:');
    for (const w of result.warnings) lines.push('  - ' + w.message);
  }
  return lines.join('\n');
}

// Whole-row identity rules. These are intentionally separate from the generic
// value serializer: a repeated compartment with different content is a new
// row plus a removed row, NOT an update of the old compartment ID.
//
// All inputs are OWL ontology records, not graphical compartments. In those
// records annotation Type/Value/Language correspond to p/v/lang.
function rowFingerprint(value, field) {
  if (field === 'annotations' && isRecord(value)) {
    // The user-defined identity is exactly Type + Value + Language. A
    // synthetic rdf:langString/xsd:string `dt` from the readers must not
    // falsely turn an otherwise identical graphical annotation into a change.
    return JSON.stringify([
      String(value.p ?? ''),
      String(value.v ?? ''),
      String(value.lang ?? '').trim().replace(/^@/, '')
    ]);
  }
  if (field === 'dataFacts' && isRecord(value)) {
    // Exact assertion identity (property, lexical value, datatype, language,
    // negative flag); null and missing optional values have the same meaning.
    return JSON.stringify([value.p ?? '', String(value.value ?? ''),
      value.dt ?? null, value.lang || null, value.negative === true]);
  }
  if (field === 'objFacts' && isRecord(value)) {
    return JSON.stringify([value.p ?? '', value.object ?? '',
      value.negative === true]);
  }
  return serialize(value, field);
}

function collectedCounts(values, field) {
  const result = new Map();
  for (const value of arrayOrEmpty(values)) {
    const key = rowFingerprint(value, field);
    const entry = result.get(key) || { count: 0, value };
    entry.count++;
    result.set(key, entry);
  }
  return result;
}

// Compare unordered lists as MULTISETS; preserve duplicate annotations/facts.
function multisetDelta(oldItems, newItems, field) {
  const oldCount = collectedCounts(oldItems, field);
  const newCount = collectedCounts(newItems, field);
  const removed = [], added = [];
  for (const key of uniqueSorted([...oldCount.keys(), ...newCount.keys()])) {
    const a = oldCount.get(key)?.count || 0;
    const b = newCount.get(key)?.count || 0;
    for (let i = 0; i < a - b; i++) removed.push(oldCount.get(key).value);
    for (let i = 0; i < b - a; i++) added.push(newCount.get(key).value);
  }
  return { removed, added };
}

function namedEntity(iri, newOntology, oldOntology) {
  return compactName(iri, newOntology || oldOntology);
}

function diffStringSet(ctx, bucket, iri, field, oldItems, newItems) {
  const before = uniqueSorted(arrayOrEmpty(oldItems).filter(v => typeof v === 'string'));
  const after = uniqueSorted(arrayOrEmpty(newItems).filter(v => typeof v === 'string'));
  const managed = value=>bucket==='classes' && field==='superClasses' && ctx.managedForks?.has(value);
  const oldSet = new Set(before), newSet = new Set(after);
  const subject = namedEntity(iri, ctx.newOntology, ctx.oldOntology);
  for (const value of after) if (!oldSet.has(value) && !managed(value)) {
    ctx.add({ operation: 'add', category: 'relationship', bucket, iri, field,
      title: `${subject}: added ${humanField(field)} ${namedEntity(value, ctx.newOntology, ctx.oldOntology)}`,
      description: `New ${humanField(field)} relationship`, newValue: value,
      uncertain: value.startsWith('_:') ? 'Anonymous class blank-node identifiers are not stable across imports' : null });
  }
  for (const value of before) if (!newSet.has(value) && !managed(value)) {
    ctx.add({ operation: 'remove', category: 'relationship', bucket, iri, field,
      title: `${subject}: removed ${humanField(field)} ${namedEntity(value, ctx.newOntology, ctx.oldOntology)}`,
      description: `Not present in uploaded ontology`, oldValue: value,
      uncertain: value.startsWith('_:') ? 'Anonymous class blank-node identifiers are not stable across imports' : null });
  }
}

function humanField(field) {
  const terms = {
    superClasses: 'superclass', types: 'class membership', domain: 'domain', range: 'range',
    superProperties: 'superproperty', equivalentDatatypes: 'equivalent datatype',
    disjointDatatypes: 'disjoint datatype',
    annotations: 'annotation', dataFacts: 'data assertion', objFacts: 'object assertion',
    keys: 'key', restrictions: 'restriction', propertyChains: 'property chain',
    Qualifiers: 'qualifier', superClassExpressions: 'superclass expression',
    equivalentClassExpressions: 'equivalent-class expression',
    disjointClassExpressions: 'disjoint-class expression'
  };
  return terms[field] || field.replace(/([a-z])([A-Z])/g, '$1 $2').toLowerCase();
}

function effectiveAnnotations(entity) {
  const result = arrayOrEmpty(entity?.annotations).map(v => sanitize(v));
  // saveOntologyN3() uses .label, while the diagram reader normally encodes
  // it as rdfs:label Annotation rows. Don't count a cached label twice.
  if (entity?.label != null && !result.some(a => a?.p === RDFS + 'label')) {
    result.push({ p: RDFS + 'label', v: entity.label, lang: null });
  }
  if (entity?.comment != null && !result.some(a => a?.p === RDFS + 'comment')) {
    result.push({ p: RDFS + 'comment', v: entity.comment, lang: null });
  }
  return result;
}

function rowTitle(field, row, ontology) {
  const quoted = value => {
    const text = String(value ?? '');
    return JSON.stringify(text.length > 72 ? text.slice(0, 69) + '...' : text);
  };
  if (field === 'annotations') {
    const p = namedEntity(row?.p || '?', ontology);
    return `${p}${row?.lang ? '@' + row.lang : ''} = ${quoted(row?.v)}`;
  }
  if (field === 'keys' && Array.isArray(row)) {
    return row.map(item =>
      `${item?.inverse ? 'inv(' : ''}${namedEntity(item?.iri || '?', ontology)}${item?.inverse ? ')' : ''}`
    ).join(' + ');
  }
  if (field === 'propertyChains' && Array.isArray(row)) {
    return row.map(item =>
      `${item?.inverse ? 'inv(' : ''}${namedEntity(item?.iri || '?', ontology)}${item?.inverse ? ')' : ''}`
    ).join(' o ');
  }
  if (field === 'dataFacts') {
    return `${namedEntity(row?.p || '?', ontology)} = ${quoted(row?.value)}` +
      (row?.dt ? `^^${namedEntity(row.dt, ontology)}` : '') +
      (row?.lang ? `@${row.lang}` : '') + (row?.negative ? ' (negative)' : '');
  }
  if (field === 'objFacts') {
    return `${namedEntity(row?.p || '?', ontology)} → ${namedEntity(row?.object || '?', ontology)}` +
      (row?.negative ? ' (negative)' : '');
  }
  if (field === 'restrictions') return namedEntity(row?.onProperty || '?', ontology);
  return humanField(field);
}

function diffRows(ctx, bucket, iri, field, oldRows, newRows, hasExistingPlacement) {
  const { removed, added } = multisetDelta(oldRows, newRows, field);
  const subject = bucket ? namedEntity(iri, ctx.newOntology, ctx.oldOntology) : 'Ontology';
  const category = field === 'annotations' ? 'annotation' :
    field === 'objFacts' || field === 'dataFacts' ? 'assertion' :
    field === 'restrictions' ? 'axiom' : 'compartment';
  const uncertain = field === 'restrictions' && bucket === 'classes'
    ? 'Graphical Restriction lines are not yet fully normalized against OWL restriction axioms'
    : null;

  // For annotations and assertions, unchanged rows are reused; changed rows generate
  // a removal and an addition. The multiset preserves duplicate counts.
  for (const row of added) {
    if (hasExistingPlacement?.(row)) continue;
    ctx.add({ operation: 'add', category, bucket, iri, field,
      title: `${subject}: added ${humanField(field)} ${rowTitle(field, row, ctx.newOntology)}`,
      newValue: row, uncertain });
  }
  for (const row of removed) {
    ctx.add({ operation: 'remove', category, bucket, iri, field,
      title: `${subject}: removed ${humanField(field)} ${rowTitle(field, row, ctx.oldOntology)}`,
      oldValue: row, uncertain });
  }
}


// ObjectList display follows the current exporter: the FIRST JSON cell has
// id="IRI", other cells have a property name; *_out means object assertion.
// Never derive a row from annotations or negative/typed/lang assertions since
// the existing ObjectList exporter cannot express those accurately.
const OL_XSD='http://www.w3.org/2001/XMLSchema#';
const OL_OWL='http://www.w3.org/2002/07/owl#';
function objectListEnabled(settings={}) {
  return (settings.showIndividuals??true)===true &&
    settings.showIndividualsType_object===false &&
    settings.showSameIndividualsType_class_list!==true &&
    (settings.showSameIndividualsType_object_list===true ||
     settings.showIndividualsType_object_list===true);
}
function objectListHasBox(ontology,classIri) {
  const key=JSON.stringify(['OWLGrEd',1,'ObjectList',classIri]);
  return Object.values(objectOrEmpty(ontology?._diagramElements)).some(g=>
    g?.elementTypeName==='ObjectList' && g?.semanticKey===key);
}
function objectListName(iri,ontology) {
  if (typeof iri!=='string' || !iri || iri.startsWith('_:')) return null;
  const compact=compactName(iri,ontology);
  return typeof compact==='string' && compact && !compact.startsWith('_:') ? compact : null;
}
function objectListRecord(ind,ontology,settings={}) {
  const name=objectListName(ind.iri,ontology);
  if (!name) return {issue:'Individual has no supported named IRI'};
  const items=[{id:'IRI',name:'IRI',input:name,value:name}];
  for (const f of arrayOrEmpty(ind.dataFacts)) {
    if(f?.negative===true && (settings.showIndividualsNegativeDataPropertyAssertions??true)===false)continue;
    if(f?.negative!==true && (settings.showIndividualsDataPropertyAssertions??true)===false)continue;
    const prop=objectListName(f.p,ontology);
    if (!prop || typeof f.value!=='string' || f.negative===true ||
        f.lang || (f.dt && f.dt!==OL_XSD+'string'))
      return {issue:'ObjectList cannot faithfully represent a negative, typed, language-tagged or anonymous data assertion'};
    items.push({id:prop,name:prop,value:f.value,input:f.value});
  }
  for (const f of arrayOrEmpty(ind.objFacts)) {
    if ([OL_OWL+'sameAs',OL_OWL+'differentFrom'].includes(f.p)) continue;
    if(f?.negative===true && (settings.showIndividualsNegativeObjectPropertyAssertions??true)===false)continue;
    if(f?.negative!==true && (settings.showIndividualsObjectPropertyAssertions??true)===false)continue;
    const prop=objectListName(f.p,ontology),obj=objectListName(f.object,ontology);
    if (!prop || !obj || f.negative===true)
      return {issue:'ObjectList cannot faithfully represent a negative or anonymous object assertion'};
    items.push({id:prop+'_out',name:prop,value:obj,input:obj});
  }
  return {items};
}
function objectListCells(items) {
  return arrayOrEmpty(items).slice(1).map(item=>JSON.stringify([
    item.name,item.id?.endsWith('_out')?'object':'data',item.value])).sort();
}
function objectListRemovedCells(oldItems,newItems) {
  const a=objectListCells(oldItems),b=objectListCells(newItems);
  for(const x of a){const at=b.indexOf(x);if(at<0)return true;b.splice(at,1);}
  return false;
}
function objectListRowSame(a,b,prefixes={}) {
  if (!a || !b || a.individualIri!==b.individualIri) return false;
  const norm=items=>arrayOrEmpty(items).slice(1).map(item=>{
    const prop=typeof item.name==='string' && item.name.includes(':') ?
      (prefixes[item.name.split(':')[0]]||'')+item.name.split(':').slice(1).join(':') :
      (prefixes['']||prefixes[':']||'')+item.name;
    const val=item.id?.endsWith('_out') ?
      (typeof item.value==='string' && item.value.includes(':') ?
        (prefixes[item.value.split(':')[0]]||'')+item.value.split(':').slice(1).join(':') :
        (prefixes['']||prefixes[':']||'')+item.value) : item.value;
    return JSON.stringify([prop,item.id?.endsWith('_out')?'object':'data',val]);
  }).sort();
  return JSON.stringify(norm(a.items))===JSON.stringify(norm(b.items));
}
function objectListStoredRow(row,ontology) {
  const node=row?.subCompartments?.Individuals?.Individuals?.Individual;
  let items=null;
  for(const raw of [node?.input,node?.value]) {
    if(Array.isArray(raw)){items=raw;break;}
    if(typeof raw!=='string')continue;
    try {const parsed=JSON.parse(raw);if(Array.isArray(parsed)){items=parsed;break;}}catch{}
  }
  if (!items || !items.length || items[0]?.id!=='IRI' ||
      typeof items[0].value!=='string') return {issue:'Invalid stored ObjectList JSON row'};
  const resolve=name=>{
    if(typeof name!=='string' || !name)return null;
    if(name.startsWith('http://')||name.startsWith('https://')||name.startsWith('urn:'))return name;
    const idx=name.indexOf(':');
    if(idx<0)return (ontology.prefixes?.['']||ontology.prefixes?.[':']||'')+name;
    return (ontology.prefixes?.[name.slice(0,idx)]||'')+name.slice(idx+1);
  };
  const individualIri=resolve(items[0].value);
  if(!individualIri || items.some((item,i)=> i &&
    (typeof item?.name!=='string' || typeof item?.value!=='string' ||
     typeof item?.id!=='string' || !resolve(item.name) ||
     (item.id.endsWith('_out') && !resolve(item.value)))))
    return {issue:'Unsupported or unresolved ObjectList JSON cell'};
  return {individualIri,items};
}
function diffObjectListRows(ctx) {
  if(!objectListEnabled(ctx.importSettings)) return;
  const old=ctx.oldOntology,neu=ctx.newOntology;
  const byClass={};
  const unsupported={};
  for(const [iri,individual] of Object.entries(objectOrEmpty(neu.individuals))) {
    const types=uniqueSorted(arrayOrEmpty(individual.types));
    if(!types.length) continue;
    const record=objectListRecord({...individual,iri},neu,ctx.importSettings);
    for(const classIri of types) {
      if(typeof classIri!=='string'||!classIri||classIri.startsWith('_:')) continue;
      (byClass[classIri]||={})[iri]={individualIri:iri,...record};
    }
  }
  const oldByClass={};
  const oldCount={};
  for(const g of Object.values(objectOrEmpty(old._diagramElements))) {
    if(g?.elementTypeName!=='ObjectList')continue;
    let key;
    try {key=JSON.parse(g.semanticKey);}catch{}
    const classIri=Array.isArray(key)&&key[2]==='ObjectList'?key[3]:null;
    if(!classIri)continue;
    oldCount[classIri]=(oldCount[classIri]||0)+1;
    const index=old._compartmentIndex?.[g.elementId];
    for(const rowId of arrayOrEmpty(index?.byName?.Individuals)) {
      const row=index.byId?.[rowId];
      const parsed=objectListStoredRow(row,old);
      if(!parsed.individualIri) {
        (unsupported[classIri]||=[]).push(parsed.issue);continue;
      }
      const entries=oldByClass[classIri]||={};
      if(entries[parsed.individualIri]) (unsupported[classIri]||=[]).push('Duplicate individual JSON rows');
      entries[parsed.individualIri]=parsed;
    }
  }
  const classes=uniqueSorted([...Object.keys(byClass),...Object.keys(oldByClass)]);
  for(const classIri of classes) {
    const before=oldByClass[classIri]||{},after=byClass[classIri]||{};
    const classUnsafe=oldCount[classIri]>1 || !!unsupported[classIri]?.length;
    for(const iri of uniqueSorted([...Object.keys(before),...Object.keys(after)])) {
      const a=before[iri],b=after[iri];
      // Hidden property columns are an import-display choice, NOT approval
      // to erase existing JSON. Retain them verbatim when editing other cells.
      if(a && b && !b.issue) {
                const dataEnabled=(ctx.importSettings.showIndividualsDataPropertyAssertions??true)===true;
        const objectEnabled=(ctx.importSettings.showIndividualsObjectPropertyAssertions??true)===true;
        const hidden=arrayOrEmpty(a.items).slice(1).filter(item=>
          item.id?.endsWith('_out') ? !objectEnabled : !dataEnabled);
        b.items=[...b.items,...hidden];
      }
      if(a&&b && objectListRowSame(a,b,neu.prefixes))continue;
      const issue=classUnsafe?'ObjectList class has duplicate boxes or invalid JSON':
        b?.issue || (a && !b && neu.individuals?.[iri]
          ? 'Individual still exists in the uploaded ontology; deleting its ObjectList row could lose its declaration or property assertions. Migration needs an independently verified graphical owner.'
          : (!b && !old.individuals?.[iri] ? 'Unknown old individual ownership' : null));
      const operation=!a?'add':!b?'remove':'update';
      ctx.add({operation,category:'compartment',bucket:'classes',iri:classIri,
        field:'objectListRow',
        title:`${namedEntity(classIri,neu,old)} ObjectList: ${operation} ${namedEntity(iri,neu,old)}`,
        description:'ObjectList JSON individual table row',
        ...(a?{oldValue:{classIri,individualIri:iri,items:a.items}}:{}),
        ...(b?{newValue:{classIri,individualIri:iri,items:b.items}}:{}),
        uncertain:issue});
    }
  }
}

// ---------------------------------------------------------------------------
// Graphical Class Restriction lines. This is a REPRESENTATION projection, not
// a replacement for the semantic Class.restrictions diff. A line contains a
// property, inverse flag, named endpoints, Some, Only and a multiplicity.
// OWL files may encode its Some/Only/min/max as separate blank-node axioms.
// Only a single, unambiguous graphical outcome may be applied automatically.
// ---------------------------------------------------------------------------
const RESTRICTION_CARDINALITY_FIELDS = ['cardinality','qualifiedCardinality',
  'minCardinality','minQualifiedCardinality','maxCardinality','maxQualifiedCardinality'];

function restrictionGraphId(r) {
  return JSON.stringify([r.subjectIri,r.fillerIri,r.propertyIri,r.inverse===true]);
}
function restrictionHasCardinality(r) {
  return RESTRICTION_CARDINALITY_FIELDS.some(k=>Number.isSafeInteger(r?.[k]));
}
/** Select inverse subclass restrictions that a single line can encode. */
export function graphicalInverseRestrictions(ontology,settings={}) {
  const selected=new Set();
  if (settings.showClasses===false || settings.showPropertyRestrictions===false ||
      settings.showPropertyRestrictionsGraphically===false) return selected;
  for (const [subject,cls] of Object.entries(objectOrEmpty(ontology.classes))) {
    const groups=new Map();
    for (const raw of arrayOrEmpty(cls.restrictions)) {
      if (!raw?.inverseExpression || (!raw.someValuesFrom && !raw.allValuesFrom && !restrictionHasCardinality(raw))) continue;
      const filler=raw.someValuesFrom || raw.allValuesFrom || raw.onClass;
      if (!isAbsoluteIri(subject) || !isAbsoluteIri(filler) ||
          !ontology.classes?.[filler] || !ontology.objectProperties?.[raw.onProperty] ||
          ontology.dataProperties?.[raw.onProperty] ||
          (subject===filler && settings.showPropertyRestrictionsGraphicallyNoLineToSelf===true)) continue;
      const key=JSON.stringify([raw.onProperty,filler]);
      if (!groups.has(key)) groups.set(key,[]);
      groups.get(key).push(raw);
    }
    for (const rows of groups.values()) {
      // A single multiplicity cannot retain multiple distinct cardinality
      // axioms reliably (including contradictory or redundant bounds).
      const cards=new Set(rows.filter(restrictionHasCardinality).map(row=>row.inverseExpression));
      if (cards.size>1 || rows.some(row=>restrictionHasCardinality(row) &&
          formatAssociationCardinalityRange(row)==='0..*')) continue;
      for (const row of rows) selected.add(row);
    }
  }
  return selected;
}

function restrictionLineFromRecord(subjectIri,raw,ontology,settings,oldGraph=false) {
  if (!isRecord(raw) || raw.raw === true || raw.hasValue != null ||
      typeof raw.onProperty!=='string' || !raw.onProperty) return null;
  const prop=objectOrEmpty(ontology.objectProperties)[raw.onProperty];
  if (!oldGraph && !prop) return null;
  if (objectOrEmpty(ontology.dataProperties)[raw.onProperty]) return null;
  const some=typeof raw.someValuesFrom==='string' && !!raw.someValuesFrom;
  const only=typeof raw.allValuesFrom==='string' && !!raw.allValuesFrom;
  if (some && only && raw.someValuesFrom!==raw.allValuesFrom) return null;
  const isCard=restrictionHasCardinality(raw);
  const fillerIri=some ? raw.someValuesFrom : only ? raw.allValuesFrom : raw.onClass;
  if (!isAbsoluteIri(subjectIri) || !isAbsoluteIri(fillerIri) ||
      !objectOrEmpty(ontology.classes)[subjectIri] ||
      !objectOrEmpty(ontology.classes)[fillerIri]) return null;
  if (!oldGraph && !raw.inverseExpression) {
    if (subjectIri===fillerIri &&
        settings?.showPropertyRestrictionsGraphicallyNoLineToSelf===true &&
        (some || only)) return null;
    // Some/Only follow the full importer: only named object-property fillers
    // become graphical. Cardinality is instead projected onto Association
    // multiplicity when it matches the declared forward domain/range.
    if (!some && !only && isCard) {
      const domain=arrayOrEmpty(prop.domain)[0];
      const range=arrayOrEmpty(prop.range)[0];
      const inverse=raw.inverse===true;
      const forwardCard=subjectIri===domain && fillerIri===range;
      if (forwardCard && (settings?.showObjectCardinalityRestrictionsAsMultiplicity ?? true))
        return null;
      const otherForward=subjectIri===domain && fillerIri!==range;
      const inverseCard=inverse && subjectIri===range && fillerIri===domain;
      // If the approved graphical Association has a UNIQUE named inverse
      // partner, the existing association-multiplicity projection owns this
      // exact axiom. Do not also create a redundant Restriction line.
      if (inverseCard &&
          (settings?.showObjectCardinalityRestrictionsAsMultiplicity ?? true) &&
          settings?.showObjectPropertiesType_graph===true &&
          (settings?.showObjectProperties ?? true)===true) {
        const properties=objectOrEmpty(ontology.objectProperties);
        const inverseCandidates=new Set(arrayOrEmpty(prop.inverseOf));
        for (const [candidate,other] of Object.entries(properties)) {
          if (arrayOrEmpty(other?.inverseOf).includes(raw.onProperty))
            inverseCandidates.add(candidate);
        }
        const matched=[...inverseCandidates].filter(candidate=>{
          const partner=properties[candidate];
          return candidate!==raw.onProperty &&
            arrayOrEmpty(partner?.domain).length===1 &&
            arrayOrEmpty(partner?.range).length===1 &&
            partner.domain[0]===range && partner.range[0]===domain;
        });
        if (matched.length===1) return null;
      }
      if (!otherForward && !inverseCard) return null;
    }
  }
  if (!some && !only && !isCard) return null;
  const multiplicity=isCard ? formatAssociationCardinalityRange(raw) : null;
  return {subjectIri,fillerIri,propertyIri:raw.onProperty,inverse:raw.inverse===true,
    some,only,multiplicity, _cardinality:isCard ? Object.fromEntries(
      RESTRICTION_CARDINALITY_FIELDS.map(f=>[f,Number.isSafeInteger(raw[f]) ? raw[f] : null])) : null};
}
function classIriFromSemanticKey(key) {
  try {
    const k=JSON.parse(key);
    return Array.isArray(k) && k[0]==='OWLGrEd' && k[2]==='Class' &&
      typeof k[3]==='string' ? k[3] : null;
  } catch { return null; }
}
function restrictionLineIdentityFromKey(key) {
  try {
    const k=JSON.parse(key);
    if (!Array.isArray(k) || k[0]!=='OWLGrEd' || k[2]!=='Restriction') return null;
    const subjectIri=classIriFromSemanticKey(k[3]);
    const fillerIri=classIriFromSemanticKey(k[4]);
    return subjectIri && fillerIri && typeof k[5]==='string'
      ? {subjectIri,fillerIri,propertyIri:k[5],inverse:k[6]===true} : null;
  } catch { return null; }
}
function mergeRestrictionLineRecords(records) {
  const merged={...records[0]};
  const cardinalities=records.map(r=>r._cardinality).filter(Boolean);
  const exacts=cardinalities.map(c=>Number.isSafeInteger(c.qualifiedCardinality)
    ? {value:c.qualifiedCardinality,kind:'qualified'} :
    Number.isSafeInteger(c.cardinality) ? {value:c.cardinality,kind:'unqualified'} : null)
    .filter(Boolean);
  if (exacts.length>1 && exacts.some(e=>e.value!==exacts[0].value || e.kind!==exacts[0].kind))
    return null; // The normal importer cannot combine conflicting exacts.
  merged.some=records.some(r=>r.some);
  merged.only=records.some(r=>r.only);
  const mergedCard={};
  for (const field of RESTRICTION_CARDINALITY_FIELDS) {
    const values=cardinalities.map(c=>c[field]).filter(Number.isSafeInteger);
    mergedCard[field]=values.length ?
      (field.startsWith('min') ? Math.min(...values) :
       field.startsWith('max') ? Math.max(...values) : values[0]) : null;
  }
  if (exacts.length) {
    mergedCard.cardinality=null;
    mergedCard.qualifiedCardinality=null;
    mergedCard[exacts[0].kind==='qualified'?'qualifiedCardinality':'cardinality']=exacts[0].value;
  }
  merged.multiplicity=cardinalities.length ? formatAssociationCardinalityRange(mergedCard) : null;
  delete merged._cardinality;
  return merged;
}
function projectNewGraphicalRestrictionLines(ontology,settings,selectedInverse) {
  const result=new Map(),unresolved=new Set();
  const groups=new Map(),importerGroups=new Map(),reverseGroups=new Map();
  const covered=new Set();
  for (const [subjectIri,cls] of Object.entries(objectOrEmpty(ontology.classes))) {
    for (const raw of arrayOrEmpty(cls?.restrictions)) {
      if (raw?.inverseExpression && !selectedInverse.has(raw)) continue;
      const line=restrictionLineFromRecord(subjectIri,raw,ontology,settings);
      if (!line) continue;
      const key=restrictionGraphId(line);
      if (!groups.has(key)) groups.set(key,[]);
      groups.get(key).push({line,raw});
      // A checked inverse group combines quantifiers and multiplicity
      // on the same endpoint pair. Keep the legacy checks for other groups.
      const importerKey=raw.inverseExpression ? key :
        JSON.stringify([subjectIri,raw.onProperty,raw.onClass ?? null,raw.inverse===true]);
      if (!importerGroups.has(importerKey)) importerGroups.set(importerKey,new Set());
      importerGroups.get(importerKey).add(key);
      if (!reverseGroups.has(key)) reverseGroups.set(key,new Set());
      reverseGroups.get(key).add(importerKey);
    }
  }
  for (const keys of importerGroups.values()) if (keys.size>1)
    for (const key of keys) unresolved.add(key);
  for (const [key,keys] of reverseGroups) if (keys.size>1) unresolved.add(key);
  for (const [key,rows] of groups) {
    if (unresolved.has(key)) continue;
    const merged=mergeRestrictionLineRecords(rows.map(row=>row.line));
    if (!merged) {
      unresolved.add(key);
      continue;
    }
    result.set(key,merged);
    for (const {line,raw} of rows) {
      if (!line._cardinality || line.multiplicity===merged.multiplicity) covered.add(raw);
    }
  }
  return {result,unresolved,covered};
}
function restrictionAxiomStillPresent(ontology,line) {
  return arrayOrEmpty(ontology.classes?.[line.subjectIri]?.restrictions).some(raw=>
    isRecord(raw) && raw.onProperty===line.propertyIri &&
    (raw.inverse===true)===(line.inverse===true) &&
    [raw.someValuesFrom,raw.allValuesFrom,raw.onClass].includes(line.fillerIri));
}
function projectExistingGraphicalRestrictionLines(ontology) {
  const result=new Map(),unresolved=new Set(),owners=new Map();
  for (const graphic of Object.values(objectOrEmpty(ontology._diagramElements))) {
    if (graphic?.elementTypeName!=='Restriction') continue;
    const identity=restrictionLineIdentityFromKey(graphic.semanticKey ?? graphic.candidateSemanticKey);
    if (!identity) continue; // Unresolved graphical identity: never delete it.
    const key=restrictionGraphId(identity);
    if (result.has(key) || graphic.semanticKeyStatus!=='unique') {
      result.delete(key);owners.delete(key);unresolved.add(key);continue;
    }
    const matches=arrayOrEmpty(ontology.classes?.[identity.subjectIri]?.restrictions)
      .map(raw=>({raw,line:restrictionLineFromRecord(identity.subjectIri,raw,ontology,{},true)}))
      .filter(({line})=>line && restrictionGraphId(line)===key);
    if (matches.length!==1 || unresolved.has(key)) { unresolved.add(key); continue; }
    const row={...matches[0].line};delete row._cardinality;
    result.set(key,row);
    owners.set(key,matches[0].raw);
  }
  return {result,unresolved,covered:owners.values()};
}
export function verifiedInverseRestrictionRows(ontology) {
  const {result}=projectExistingGraphicalRestrictionLines(ontology);
  return (subjectIri,raw)=>{
    if (!raw?.inverse) return false;
    const fillerIri=raw.someValuesFrom || raw.allValuesFrom || raw.onClass;
    const line=result.get(restrictionGraphId({subjectIri,fillerIri,propertyIri:raw.onProperty,inverse:true}));
    return !!line && (!raw.someValuesFrom || line.some) && (!raw.allValuesFrom || line.only) &&
      (!restrictionHasCardinality(raw) || line.multiplicity===formatAssociationCardinalityRange(raw));
  };
}

function sameRestrictionLineState(a,b) {
  return a.some===b.some && a.only===b.only &&
    (a.multiplicity ?? null)===(b.multiplicity ?? null);
}
/** Emit ONLY graphical operations with a verifiable identity. Generic textual
 * restrictions remain unchanged and require review in the semantic diff.
 */
function diffGraphicalRestrictionLines(ctx) {
  const settings=ctx.importSettings;
  if ((settings?.showClasses ?? true)!==true ||
      (settings?.showPropertyRestrictions ?? true)!==true ||
      (settings?.showPropertyRestrictionsGraphically ?? true)!==true) return;
  const before=projectExistingGraphicalRestrictionLines(ctx.oldOntology);
  const after=projectNewGraphicalRestrictionLines(ctx.newOntology,settings,ctx.selectedInverseRestrictions);
  for (const row of before.covered) ctx.routedRestrictions.before.add(row);
  for (const row of after.covered) ctx.routedRestrictions.after.add(row);
  const unresolved=new Set([...before.unresolved,...after.unresolved]);
  for (const key of unresolved) ctx.note('RESTRICTION_LINE_AMBIGUOUS',
    'Restriction line has duplicate, conflicting or unresolved graphical ownership; no automatic edit',key);
  const all=uniqueSorted([...before.result.keys(),...after.result.keys()]);
  const flipKey = line=>restrictionGraphId({...line,inverse:!line.inverse});
  const directionChanges=new Set();
  for (const [key,newLine] of after.result) {
    if (before.result.has(key) || !before.result.has(flipKey(newLine)) || after.result.has(flipKey(newLine))) continue;
    directionChanges.add(key);
    directionChanges.add(flipKey(newLine));
  }
  for (const key of all) {
    const oldLine=before.result.get(key),newLine=after.result.get(key);
    if (unresolved.has(key)) {
      if (newLine?.inverse) ctx.add({operation:'add',category:'relationship',bucket:'classes',
        iri:newLine.subjectIri,field:'restrictionLine',title:'Review inverse Restriction ownership',
        uncertain:'The inverse Restriction has ambiguous graphical ownership',newValue:newLine});
      continue;
    }
    if (oldLine && newLine && sameRestrictionLineState(oldLine,newLine)) continue;
    const line=oldLine || newLine;
    // A removed Class/filler, an unread old line or unknown OWL axioms must
    // never trigger an independent destructive line operation.
    if (oldLine && !newLine &&
        (!ctx.newOntology.classes?.[line.subjectIri] ||
         !ctx.newOntology.classes?.[line.fillerIri] ||
         !ctx.newOntology.objectProperties?.[line.propertyIri] ||
         restrictionAxiomStillPresent(ctx.newOntology,line) ||
         (line.inverse && [...collectClassExpressionSet(ctx.newOntology.classes?.[line.subjectIri],
           'superClassExpressions',ctx.newOntology).accepted.values()].some(expression=>expression.inverseRoot &&
             !expression.inverseFillerIri && expression.restrictionPropertyIri===line.propertyIri)) ||
         arrayOrEmpty(ctx.newOntology.unprocessedAxioms).length ||
         arrayOrEmpty(ctx.oldOntology.diagnostics?.pending).some(x=>x?.type==='Restriction'))) {
      ctx.note('RESTRICTION_LINE_DELETION_DEFERRED',
        'Missing Class/property or unprocessed axioms prevent safe Restriction deletion',key);
      continue;
    }
    if (oldLine && !newLine && (!ctx.parameters.updateExistingElements ||
        ((settings?.showSubclasses ?? true)!==true && [...collectClassExpressionSet(
          ctx.newOntology.classes?.[line.subjectIri], 'superClassExpressions', ctx.newOntology
        ).accepted.values()].some(expr=>expr.restrictionPropertyIri===line.propertyIri)))) {
      ctx.note('RESTRICTION_LINE_DELETION_DEFERRED',
        'The Class is frozen or its replacement restriction would be hidden',key);
      continue;
    }
    const operation=!oldLine ? 'add' : !newLine ? 'remove' : 'update';
    // Updating a compound line with a removed Only/Some flag is destructive:
    // do not bypass the explicit missingCompartmentRows delete policy.
    const removesField=operation==='update' &&
      ((oldLine.some && !newLine.some) || (oldLine.only && !newLine.only) ||
       (line.inverse && oldLine.multiplicity && !newLine.multiplicity));
    const blockedRemoval=removesField && (ctx.parameters.missingCompartmentRows!=='delete' ||
      (line.inverse && ctx.parameters.missingRelationships!=='delete'));
    const uncertain=directionChanges.has(key) ? 'Changing the direction of an existing Restriction requires Review' :
      blockedRemoval ? 'Removing Restriction values requires the relevant Delete settings' : null;
    ctx.add({operation,category:'relationship',bucket:'classes',iri:line.subjectIri,
      field:'restrictionLine',uncertain,
      title:`Restriction line: ${operation} ${namedEntity(line.propertyIri,ctx.newOntology,ctx.oldOntology)} `+
        `${line.inverse?'(inverse) ':''}${namedEntity(line.subjectIri,ctx.newOntology,ctx.oldOntology)} → `+
        namedEntity(line.fillerIri,ctx.newOntology,ctx.oldOntology),
      ...(oldLine?{oldValue:oldLine}:{}),...(newLine?{newValue:newLine}:{})});
  }
}

function expressionIri(iri, prefixes, individual = false) {
  if (!iri) return null;
  let value;
  if (iri.IRItype==='fullIRI') {
    value = iri.value.slice(1,-1);
  } else if (iri.IRItype==='simpleIRI') {
    const name = iri.value;
    if (!individual && (name==='Thing' || name==='Nothing')) return OWL+name;
    if (prefixes['']) value = prefixes['']+name;
  } else {
    const {prefix,name} = iri.value;
    const base = Object.hasOwn(prefixes,prefix) ? prefixes[prefix]
      : /^(?:https?:\/\/|urn:)/i.test(prefix) ? prefix : null;
    if (base) value = base+name;
  }
  return isAbsoluteIri(value) ? value : null;
}

const DATATYPE_XSD = 'http://www.w3.org/2001/XMLSchema#';
const DATATYPE_RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const XSD_LOCAL_NAMES = new Set(('anyURI base64Binary boolean byte date dateTime dateTimeStamp decimal double duration '+
  'ENTITY ENTITIES float gDay gMonth gMonthDay gYear gYearMonth hexBinary ID IDREF IDREFS int integer language '+
  'long Name NCName negativeInteger NMTOKEN NMTOKENS nonNegativeInteger nonPositiveInteger normalizedString '+
  'NOTATION positiveInteger QName short string time token unsignedByte unsignedInt unsignedLong unsignedShort').split(' '));
const DATA_FACETS = Object.freeze({
  minInclusive:'>=',maxInclusive:'<=',minExclusive:'>',maxExclusive:'<',langRange:'langPattern'
});
const DATA_FACET_ORDER = ['>','>=','<','<=','length','minLength','maxLength','pattern','langPattern'];

function datatypeExpressionIri(iri,prefixes) {
  if (iri?.IRItype==='simpleIRI') {
    const name = iri.value;
    if (XSD_LOCAL_NAMES.has(name)) return DATATYPE_XSD+name;
    if (name==='Literal') return RDFS+name;
    if (['PlainLiteral','XMLLiteral','langString'].includes(name)) return DATATYPE_RDF+name;
    if (['real','rational'].includes(name)) return OWL+name;
  }
  return expressionIri(iri,prefixes);
}

function datatypeLiteral(node,prefixes) {
  const {type,value,language,datatype} = node;
  if (['integer','decimal','float'].includes(type))
    return ['literal',type==='float' ? value.slice(0,-1) : value,DATATYPE_XSD+type,null];
  if (typeof value!=='string' || !value.startsWith('"') || !value.endsWith('"')) return null;
  const lexical = value.slice(1,-1).replace(/\\([\\"])/g,'$1');
  const iri = type==='typed' ? datatypeExpressionIri(datatype?.value,prefixes) :
    type==='stringWithLang' ? DATATYPE_RDF+'langString' : DATATYPE_XSD+'string';
  return iri ? ['literal',lexical,iri,language?.toLowerCase() ?? null] : null;
}

function datatypeRangeTree(node,prefixes) {
  if (!node) return null;
  let tree;
  const kind = node.dataPrimaryType ?? node.unknownPrimaryType;
  if (node.items) {
    const and = ['dataConjunction','unknownConjunction'].includes(node.grammarProduction);
    tree = expressionCombination(and ? 'and' : 'or',node.items.map(n=>datatypeRangeTree(n,prefixes)));
  } else if (kind==='dataRange' || kind==='expression') {
    tree = datatypeRangeTree(node.dataRange ?? node.expression,prefixes);
  } else if (kind==='literalList') {
    const literals = (node.literalList ?? node.list).map(literal=>datatypeLiteral(literal,prefixes));
    if (!literals.length || literals.some(value=>!value)) return null;
    tree = ['datatypeEnumeration',...literals.sort(compareSerialized)];
  } else if (kind==='datatypeRestriction') {
    const iri = datatypeExpressionIri(node.restriction.datatype.value,prefixes);
    if (!iri) return null;
    const facets = node.restriction.restrictions.map(({facet,value})=>{
      const literal = datatypeLiteral(value,prefixes);
      return literal ? [facet,literal] : null;
    });
    if (facets.some(value=>!value)) return null;
    facets.sort((a,b)=>DATA_FACET_ORDER.indexOf(a[0])-DATA_FACET_ORDER.indexOf(b[0]) || compareSerialized(a,b));
    tree = ['datatypeFacets',iri,...facets];
  } else {
    const iri = datatypeExpressionIri(node.datatype?.value ?? node.IRI,prefixes);
    if (iri) tree = ['iri',iri];
  }
  return tree && (node.negation==='true' ? ['not',tree] : tree);
}

function expressionGrammarText(text) {
  return text.trim().replace(/"(?:\\.|[^"\\])*"|<[^<>]*>|(^|[\s({,]):(?=[A-Za-z_])/g,
    (token,boundary)=>boundary===undefined ? token : boundary);
}

function canonicalDataRange(text,prefixes) {
  if (typeof text!=='string' || !text.trim()) return null;
  const names = {...IMPLICIT_NAMESPACE_PREFIXES,...canonicalNamespaceMap(prefixes)};
  try {
    const tree = datatypeRangeTree(parseDataRange(expressionGrammarText(text)),names);
    if (!tree) return null;
    const canonical = writeClassExpression(tree);
    parseDataRange(canonical);
    return tree[0]==='iri' ? canonical : `(${canonical})`;
  } catch {
    return null;
  }
}

function datatypeDefinitionState(entity, prefixes) {
  const {base=null,definitionExpression=null,definitionRangeIssue=false} = entity ?? {};
  const restrictions = arrayOrEmpty(entity?.restrictions);
  const legacy = base && (restrictions.length
    ? `<${base}>[${restrictions.map(({facet,value})=>`${DATA_FACETS[facet] ?? facet} ${value}`).join(', ')}]` :
    `<${base}>`);
  const canonical = !definitionRangeIssue && canonicalDataRange(definitionExpression || legacy,prefixes);
  return {base,restrictions,definitionExpression,definitionRangeIssue,
    ...(canonical ? {canonicalDefinition:canonical} : {})};
}

function hasAnonymousDataRange(node) {
  if (!node) return false;
  return ['literalList','datatypeRestriction'].includes(node.unknownPrimaryType) ||
    (node.items?.some(hasAnonymousDataRange) || hasAnonymousDataRange(node.expression));
}

function expressionCombination(operator, items) {
  if (items.some(item=>!item) || !items.length) return null;
  if (items.length===1) return items[0];
  const operands = items.flatMap(item=>item[0]===operator ? item.slice(1) : [item]);
  return [operator,...operands.sort(compareSerialized)];
}

// The Manchester grammar also accepts numeric-looking names. In a value
// position on a data or undeclared property a bare number is a literal.
function restrictionValueLiteral(value,prefixes,canUseBareNumber) {
  if (value?.type) return datatypeLiteral(value,prefixes);
  if (!canUseBareNumber || value?.individual?.IRItype!=='simpleIRI') return null;
  const lexical = value.individual.value;
  if (/^\d+$/.test(lexical)) return datatypeLiteral({type:'integer',value:lexical},prefixes);
  if (/^\d+\.\d+$/.test(lexical)) return datatypeLiteral({type:'decimal',value:lexical},prefixes);
  if (/^(?:\d+\.)?\d+e[+-]?\d+f$/i.test(lexical)) return datatypeLiteral({type:'float',value:lexical},prefixes);
  return null;
}

function expressionRestriction(restriction,prefixes,ontology,includeObjectEnumerations,allowEnumerationFiller=false) {
  const {keyword,value,count,inverse} = restriction;
  const property = expressionIri(restriction.property,prefixes);
  if (!property) return null;
  if (keyword==='value' || keyword==='Self') {
    const objectProperty = ontology.objectProperties?.[property];
    const literal = keyword==='value' && restrictionValueLiteral(value,prefixes,!objectProperty && inverse!=='true');
    if (literal || value?.type) {
      if (!literal || inverse==='true' || objectProperty ||
          (literal[2]===DATATYPE_RDF+'langString' && !/^[a-z]+(?:-[a-z0-9]+)*$/.test(literal[3] ?? '')) ||
          literal[2]===DATATYPE_RDF+'dirLangString') return null;
      return ['restriction',property,false,keyword,null,literal,true];
    }
    if (ontology.dataProperties?.[property]) return null;
    const target = keyword==='value' && value?.individualType==='IRI' &&
      expressionIri(value.individual,prefixes,true);
    if (keyword==='value' && !target) return null;
    return ['restriction',property,inverse==='true',keyword,null,target ? ['iri',target] : null,false];
  }
  if (!['some','only','min','max','exactly'].includes(keyword) ||
      (inverse==='true' && ontology.dataProperties?.[property])) return null;
  const range = value && datatypeRangeTree(value,prefixes);
  const data = !!range && (hasAnonymousDataRange(value) || !!ontology.dataProperties?.[property] ||
    (!ontology.objectProperties?.[property] && range[0]==='iri' &&
     (ontology.dataTypes?.[range[1]] || range[1].startsWith(DATATYPE_XSD))));
  if (data && inverse==='true') return null;
  const filler = data ? range : value && expressionTree(value,prefixes,ontology,
    includeObjectEnumerations,false,allowEnumerationFiller);
  if (!data && filler && ontology.dataProperties?.[property] &&
      (classExpressionPattern(filler) || containsValueOrSelf(filler))) return null;
  if (value && !filler) return null;
  const cardinality = count==null ? null : String(count).replace(/^0+(?=[0-9])/,'');
  return ['restriction',property,inverse==='true',keyword,cardinality,filler??null,data];
}

function expressionTree(node, prefixes, ontology, includeObjectEnumerations, root = true, allowEnumerations = true) {
  if (!node) return null;
  if (node.grammarProduction==='conjunctionWithRestrictions') {
    const iri = expressionIri(node.class,prefixes);
    return iri ? expressionCombination('and',[
      ['iri',iri], ...node.restrictions.map(restriction=>expressionRestriction(restriction,prefixes,ontology,includeObjectEnumerations))
    ]) : null;
  }
  if (node.items) {
    const isConjunction = ['conjunctionNoRestrictions','unknownConjunction'].includes(node.grammarProduction);
    const direct = root && node.items.length===1;
    const operands = node.items.map(item=>expressionTree(item,prefixes,ontology,includeObjectEnumerations,direct,allowEnumerations));
    return expressionCombination(isConjunction ? 'and' : 'or',operands);
  }

  let result;
  if (node.primaryType==='restriction' || node.unknownPrimaryType==='restriction') {
    result = expressionRestriction(node.primaryType==='restriction' ? node.primary : node.restriction,
      prefixes,ontology,includeObjectEnumerations,root && node.negation!=='true');
  } else {
    const atom = node.primaryType==='atomic' ? node.primary : node;
    if (atom.atomType==='expression' || atom.unknownPrimaryType==='expression') {
      result = expressionTree(atom.expression,prefixes,ontology,includeObjectEnumerations,
        root && node.negation!=='true',allowEnumerations);
    } else if (atom.atomType==='individualList' || atom.unknownPrimaryType==='individualList') {
      if (!includeObjectEnumerations && !allowEnumerations) return null;
      const members = arrayOrEmpty(atom.list).map(item=>
        item.individualType==='IRI' ? expressionIri(item.individual,prefixes,true) : null);
      if (members.length && members.every(Boolean)) result = ['objectEnumeration',...uniqueSorted(members)];
    } else {
      const iri = expressionIri(atom.class ?? atom.IRI,prefixes);
      result = iri ? ['iri',iri] : null;
    }
  }
  return result && (node.negation==='true' ? ['not',result] : result);
}

function isValueOrSelf(tree) {
  return tree[0]==='restriction' && ['value','Self'].includes(tree[3]);
}

function containsValueOrSelf(tree, dataOnly=false) {
  if (!tree) return false;
  if (tree[0]==='restriction')
    return (isValueOrSelf(tree) && (!dataOnly || tree[6])) || containsValueOrSelf(tree[5],dataOnly);
  return ['and','or','not'].includes(tree[0]) && tree.slice(1).some(child=>containsValueOrSelf(child,dataOnly));
}

function containsInverseRestriction(tree) {
  if (!tree) return false;
  if (tree[0]==='restriction') return tree[2] || containsInverseRestriction(tree[5]);
  return ['and','or','not'].includes(tree[0]) && tree.slice(1).some(containsInverseRestriction);
}

function hasManagedClassExpression(tree) {
  if (['and','or','not','objectEnumeration'].includes(tree[0])) return true;
  return tree[0]==='restriction' &&
    (tree[6] || tree[2] || isValueOrSelf(tree) || (tree[5]!==null && hasManagedClassExpression(tree[5])));
}

function writeClassExpression(tree, primary=false) {
  const [kind,first,...rest] = tree;
  if (kind==='iri') return `<${first}>`;
  if (kind==='literal') {
    const [datatype,language] = rest;
    if (datatype===DATATYPE_XSD+'integer' && /^[+-]?\d+$/.test(first)) return first;
    if (datatype===DATATYPE_XSD+'decimal' && /^[+-]?\d+\.\d+$/.test(first)) return first;
    const quoted = `"${first.replace(/\\/g,'\\\\').replace(/"/g,'\\"')}"`;
    if (language) return `${quoted}@${language}`;
    return datatype===DATATYPE_XSD+'string' ? quoted : `${quoted}^^<${datatype}>`;
  }
  if (kind==='objectEnumeration') return `{ ${[first,...rest].map(iri=>'<'+iri+'>').join(', ')} }`;
  if (kind==='datatypeEnumeration')
    return `{ ${[first,...rest].map(literal=>writeClassExpression(literal)).join(', ')} }`;
  if (kind==='datatypeFacets')
    return `<${first}>[${rest.map(([facet,value])=>`${facet} ${writeClassExpression(value)}`).join(', ')}]`;
  let text;
  if (kind==='restriction') {
    const [inverse,keyword,count,filler] = rest;
    const property = inverse ? `inverse (<${first}>)` : `<${first}>`;
    text = [property,keyword,count,filler && writeClassExpression(filler,true)].filter(v=>v!=null).join(' ');
  } else if (kind==='not') {
    text = 'not '+writeClassExpression(first,true);
  } else {
    text = [first,...rest].map(operand=>writeClassExpression(operand,true)).join(` ${kind} `);
  }
  return primary ? `(${text})` : text;
}

function containsDataRangeRestriction(tree) {
  if (!tree) return false;
  if (tree[0]==='restriction') return tree[6] || containsDataRangeRestriction(tree[5]);
  return ['and','or','not'].includes(tree[0]) && tree.slice(1).some(containsDataRangeRestriction);
}

// Preserve the property, direction and Boolean structure when matching a
// member or value change to one saved row.
function classExpressionPattern(tree, matchValue = false) {
  const [kind,...operands] = tree;
  if (kind==='objectEnumeration') return [kind];
  if (kind==='restriction') {
    const filler = matchValue && tree[3]==='value'
      ? ['value'] : tree[5] && classExpressionPattern(tree[5],matchValue);
    return filler ? [...tree.slice(0,5),filler,tree[6]] : null;
  }
  if (!['and','or','not'].includes(kind)) return null;
  const patterns = operands.map(operand=>classExpressionPattern(operand,matchValue));
  if (!patterns.some(Boolean)) return null;
  return [kind,...operands.map((operand,index)=>patterns[index] ?? operand).sort(compareSerialized)];
}

function containsClassRestriction(tree) {
  return tree[0]==='restriction' ||
    (['and','or','not'].includes(tree[0]) && tree.slice(1).some(containsClassRestriction));
}

export function normalizeClassExpression(text, ontology, anonymousAssertion = false) {
  if (typeof text!=='string' || !text.trim()) return null;
  const names = {...IMPLICIT_NAMESPACE_PREFIXES,...canonicalNamespaceMap(ontology.prefixes)};
  try {
    const tree = expressionTree(parseManchester(expressionGrammarText(text)),names,ontology,anonymousAssertion);
    if (!tree || !(hasManagedClassExpression(tree) || (anonymousAssertion && tree[0] === 'restriction'))) return null;
    const canonical = writeClassExpression(tree);
    parseManchester(canonical);
    const pattern = classExpressionPattern(tree);
    const hasRestriction = containsClassRestriction(tree);
    const hasValueOrSelf = containsValueOrSelf(tree);
    const inverseRestriction = containsInverseRestriction(tree);
    const inverseCardinality = tree[0]==='restriction' && tree[2] && tree[4]!==null;
    const replacement = inverseCardinality ? [...tree.slice(0,4),null,...tree.slice(5)] :
      hasValueOrSelf && classExpressionPattern(tree,true);
    return {text:canonical,
      ...(hasValueOrSelf ? {hasValueOrSelf:true} : {}),
      ...(inverseRestriction ? {inverseRestriction:true} : {}),
      ...(tree[0]==='restriction' && tree[2] ? {inverseRoot:true,
        inverseFillerIri:tree[5]?.[0]==='iri' ? tree[5][1] : null} : {}),
      ...(containsValueOrSelf(tree,true) ? {hasDataValue:true} : {}),
      ...(replacement ? {replacementPattern:JSON.stringify(replacement)} : {}),
      ...(pattern ? {objectEnumeration:true,enumerationPattern:JSON.stringify(pattern)} : {}),
      ...(hasRestriction ? {hasClassRestriction:true} : {}),
      ...(pattern && hasRestriction ? {enumerationHasRestriction:true} : {}),
      restrictionPropertyIri:tree[0]==='restriction' ? tree[1] : null,
      ...(tree[0]==='restriction' && tree[6] ? {dataRangeRestriction:true} : {}),
      ...(containsDataRangeRestriction(tree) ? {useDatatypeNames:true} : {}),
      namedComplementIri:tree[0]==='not' && tree[1][0]==='iri' ? tree[1][1] : null};
  } catch {
    return null;
  }
}

// Keep the original assertion and project its two OWL consequences to
// existing named Class compartments and pairwise disjointness.
export function projectAnonymousDisjointUnions(ontology) {
  const axioms = arrayOrEmpty(ontology.anonymousDisjointUnions);
  if (!axioms.length || axioms.every(axiom=>Object.hasOwn(axiom,'projection'))) return ontology;
  const classes = {...ontology.classes};
  const touched = new Set();
  const editableClass = iri=>{
    if (!touched.has(iri)) {
      classes[iri] = {...classes[iri]};
      touched.add(iri);
    }
    return classes[iri];
  };
  const append = (cls,field,text)=>{
    const rows = arrayOrEmpty(cls[field]);
    if (!rows.includes(text)) cls[field] = [...rows,text];
  };
  const unprocessedAxioms = [...arrayOrEmpty(ontology.unprocessedAxioms)];
  const anonymousDisjointUnions = axioms.map(axiom=>{
    if (Object.hasOwn(axiom,'projection')) return axiom;
    const {owner,members} = axiom;
    const named = members.filter(member=>member.iri).map(member=>member.iri).sort();
    const operands = members.filter(member=>!member.iri);
    const expressions = operands.map(operand=>normalizeClassExpression(operand.text,ontology));
    const valid = isAbsoluteIri(owner) && classes[owner] && !ontology.dataTypes?.[owner] &&
      members.length>=2 && operands.length>0 && !named.includes(owner) &&
      named.every(iri=>isAbsoluteIri(iri) && classes[iri] && !ontology.dataTypes?.[iri]) &&
      new Set(named).size===named.length && expressions.every(expression=>expression) &&
      new Set(expressions.map(expression=>expression.text)).size===operands.length;
    const union = valid ? members.map(member=>member.iri ? member.text : `(${member.text})`).join(' or ') : null;
    const equivalent = normalizeClassExpression(union,ontology);
    if (!equivalent) {
      unprocessedAxioms.push({type:'UnresolvedAnonymousDisjointUnion',subject:owner,
        predicate:OWL+'disjointUnionOf',target:axiom.statement[2]});
      return {...axiom,projection:null};
    }
    const parent = editableClass(owner);
    append(parent,'equivalentClassExpressions',union);
    if (equivalent.hasClassRestriction) append(parent,'enumerationRestrictions',union);
    for (const [index,iri] of named.entries()) {
      const cls = editableClass(iri);
      for (const other of named.slice(index+1)) append(cls,'disjointWith',other);
      for (const [operandIndex,operand] of operands.entries()) {
        append(cls,'disjointClassExpressions',operand.text);
        if (expressions[operandIndex].hasClassRestriction) append(cls,'enumerationRestrictions',operand.text);
      }
    }
    return {...axiom,projection:{named,equivalent:equivalent.text,anonymous:expressions.map(expression=>expression.text),
      hasRestriction:!!equivalent.hasClassRestriction}};
  });
  return {...ontology,classes,unprocessedAxioms,anonymousDisjointUnions};
}

function collectClassExpressionSet(entity, field, ontology) {
  const accepted = new Map(), unresolved = new Set();
  for (const raw of arrayOrEmpty(entity?.[field])) {
    if (typeof raw!=='string' || !raw.trim()) continue;
    const expression = normalizeClassExpression(raw,ontology);
    if (expression) accepted.set(expression.text,expression);
    else unresolved.add(raw.trim());
  }
  return {accepted,unresolved};
}

function hasNamedComplement(ontology, left, right) {
  return arrayOrEmpty(ontology.classes?.[left]?.complementOf).includes(right) ||
    arrayOrEmpty(ontology.classes?.[right]?.complementOf).includes(left);
}

function unresolvedNamedRestrictionReplacement(iri, expression, oldOntology, newOntology) {
  const property = expression.restrictionPropertyIri;
  if (!property) return false;
  const named = ontology => arrayOrEmpty(ontology.classes?.[iri]?.restrictions)
    .filter(row=>row?.onProperty===property &&
      [row.someValuesFrom,row.allValuesFrom,row.onClass].some(isAbsoluteIri));
  const previous = named(oldOntology);
  return named(newOntology).some(row=>!previous.some(before=>same(row,before)));
}

function mixedDisjointAdditionsNeedingReview(ctx, oldExpressionContext, sourceIncomplete) {
  const {parameters,oldOntology,newOntology}=ctx;
  const withheld=new Map();
  const canReplace = parameters.updateExistingElements && parameters.missingRelationships==='delete' &&
    parameters.missingCompartmentRows==='delete';
  for (const {named,enumerations} of arrayOrEmpty(newOntology.mixedDisjointClassGroups)) {
    const incoming = enumerations.map(text=>normalizeClassExpression(text,newOntology))
      .filter(expression=>expression?.objectEnumeration);
    if (!incoming.length) continue;
    const patterns = new Set(incoming.map(expression=>expression.enumerationPattern));
    const replacementNeedsReview = named.some(iri=>{
      const before = collectClassExpressionSet(oldOntology.classes?.[iri],'disjointClassExpressions',oldExpressionContext);
      const after = collectClassExpressionSet(newOntology.classes?.[iri],'disjointClassExpressions',newOntology);
      return [...patterns].some(pattern=>{
        const removed = [...before.accepted.values()].filter(expression=>
          expression.enumerationPattern===pattern && !after.accepted.has(expression.text));
        if (!removed.length) return false;
        if (!canReplace || sourceIncomplete || after.unresolved.size) return true;
        const added = [...after.accepted.values()].filter(expression=>
          expression.enumerationPattern===pattern && !before.accepted.has(expression.text));
        return removed.length>1 || added.length>1;
      });
    });
    if (replacementNeedsReview) for (const iri of named) {
      if (!withheld.has(iri)) withheld.set(iri,new Map());
      const reason = canReplace ? 'A member Class has an unresolved or ambiguous enumeration replacement'
        : 'Replacing the enumeration across this disjoint class group requires updates and both Delete settings';
      for (const expression of incoming) withheld.get(iri).set(expression.text,reason);
    }
  }
  return withheld;
}

function anonymousUnionRowGuards(ctx, oldExpressionContext, sourceIncomplete) {
  const {oldOntology,newOntology,parameters} = ctx;
  const guards = new Map();
  const canReplace = parameters.updateExistingElements && parameters.missingRelationships==='delete' &&
    parameters.missingCompartmentRows==='delete';
  const forks = new Set(arrayOrEmpty(oldOntology._forkDefinitions)
    .filter(fork=>fork.complete || fork.disjoint).map(fork=>fork.superclassIri));
  for (const {owner,projection} of arrayOrEmpty(newOntology.anonymousDisjointUnions)) {
    if (!projection) continue;
    const rows = [[owner,'equivalentClassExpressions',[projection.equivalent]],
      ...projection.named.map(iri=>[iri,'disjointClassExpressions',projection.anonymous])];
    const replacing = rows.some(([iri,field,texts])=>{
      const before = collectClassExpressionSet(oldOntology.classes?.[iri],field,oldExpressionContext);
      const after = collectClassExpressionSet(newOntology.classes?.[iri],field,newOntology);
      return texts.some(text=>!before.accepted.has(text)) &&
        [...before.accepted.keys()].some(text=>!after.accepted.has(text));
    });
    const overlap = forks.has(owner);
    const reason = overlap ? 'An existing marked HorizontalFork needs Review before changing this DisjointUnion' :
      replacing && sourceIncomplete ? 'The incoming DisjointUnion cannot be checked against a complete upload' :
      replacing && !canReplace ? 'Replacing the DisjointUnion requires updates and both Delete settings' : null;
    for (const [iri,field,texts] of rows) for (const text of texts) {
      const key = JSON.stringify([iri,field,text]);
      const previous = guards.get(key);
      if (!previous || overlap || (reason && !previous.reason)) guards.set(key,{reason,overlap});
    }
  }
  return (iri,field,text)=>guards.get(JSON.stringify([iri,field,text]));
}

function projectInverseRestrictionRows(ctx) {
  const {oldOntology,newOntology,importSettings}=ctx;
  const selected=graphicalInverseRestrictions(newOntology,importSettings);
  const classes={...newOntology.classes};
  const existingLines=projectExistingGraphicalRestrictionLines(oldOntology);
  const existingKeys=[...existingLines.result.keys(),...existingLines.unresolved]
    .map(key=>JSON.parse(key)).filter(parts=>parts[3]);
  const unresolvedLine=arrayOrEmpty(oldOntology.diagnostics?.pending).some(item=>item?.type==='Restriction');
  const currentExpressions={...newOntology,prefixes:oldOntology.prefixes};
  for (const [iri,cls] of Object.entries(classes)) {
    const saved=collectClassExpressionSet(oldOntology.classes?.[iri],'superClassExpressions',currentExpressions);
    const added=[];
    for (const row of arrayOrEmpty(cls.restrictions)) {
      if (!row?.inverseExpression) continue;
      const filler=row.someValuesFrom || row.allValuesFrom || row.onClass;
      const savedRows=[...saved.accepted.values()].filter(expression=>expression.inverseRoot &&
        expression.restrictionPropertyIri===row.onProperty && expression.inverseFillerIri===filler);
      const ownsText=savedRows.length>0;
      const ownsLine=existingKeys.some(parts=>parts[0]===iri && parts[1]===filler && parts[2]===row.onProperty);
      const role=newOntology.objectProperties?.[row.onProperty];
      const associationOwner=row.onClass && Object.entries(objectOrEmpty(oldOntology.objectProperties)).some(([name,property])=>
        property.multiplicity && arrayOrEmpty(property.domain).includes(iri) && arrayOrEmpty(property.range).includes(filler) &&
        (arrayOrEmpty(role?.inverseOf).includes(name) ||
         arrayOrEmpty(newOntology.objectProperties?.[name]?.inverseOf).includes(row.onProperty)));
      if (selected.has(row) && !ownsText && !unresolvedLine && !associationOwner) continue;
      selected.delete(row);
      ctx.routedRestrictions.after.add(row);
      if (ownsLine || unresolvedLine || associationOwner) {
        ctx.add({operation:'add',category:'compartment',bucket:'classes',iri,field:'superClassExpressions',
          title:`Place inverse restriction: ${row.inverseExpression}`,
          uncertain:'Existing graphical ownership needs Review before writing a textual restriction'});
        // Keep a saved text copy too when both representations exist.
        added.push(...savedRows.map(expression=>expression.text));
        continue;
      }
      added.push(row.inverseExpression);
    }
    if (added.length) classes[iri]={...cls,superClassExpressions:[...new Set([
      ...arrayOrEmpty(cls.superClassExpressions),...added
    ])]};
  }
  ctx.newOntology={...newOntology,classes};
  ctx.selectedInverseRestrictions=selected;
  ctx.savedInverseRestrictionLines=existingKeys;
}

function diffClassExpressionRows(ctx, namespaceAdds) {
  const {oldOntology,newOntology} = ctx;
  const availableBases = [...new Set(Object.values({
    ...IMPLICIT_NAMESPACE_PREFIXES,...canonicalNamespaceMap(oldOntology.prefixes),...namespaceAdds
  }))].filter(isAbsoluteIri);
  const oldExpressionContext = {...oldOntology,
    dataProperties:{...objectOrEmpty(newOntology.dataProperties),...objectOrEmpty(oldOntology.dataProperties)},
    dataTypes:{...objectOrEmpty(newOntology.dataTypes),...objectOrEmpty(oldOntology.dataTypes)}};
  const source = arrayOrEmpty(newOntology.sourceRdfQuads);
  const incomplete = arrayOrEmpty(newOntology.unprocessedAxioms).length ||
    source.some(quad=>quad?.predicate?.value===OWL+'imports');
  const expressionSourceIncomplete = incomplete || !annotationDatasetIsSingleGraph(source);
  const withheldDisjoint = mixedDisjointAdditionsNeedingReview(ctx,oldExpressionContext,expressionSourceIncomplete);
  const unionGuard = anonymousUnionRowGuards(ctx,oldExpressionContext,expressionSourceIncomplete);
  const diagramElements = objectOrEmpty(oldOntology._diagramElements);
  const disjointToUnresolved = new Set();
  for (const line of Object.values(diagramElements)) {
    if (line.elementTypeName!=='Disjoint') continue;
    for (const [owner,other] of [[line.startElement,line.endElement],[line.endElement,line.startElement]]) {
      if (diagramElements[other]?.elementTypeName==='Class' && !associationClassIri(oldOntology,other))
        disjointToUnresolved.add(owner);
    }
  }
  for (const [iri,after] of Object.entries(objectOrEmpty(newOntology.classes))) {
    if (!isAbsoluteIri(iri)) continue;
    const before = oldOntology.classes?.[iri];
    for (const [field,[root,cell]] of Object.entries(CLASS_EXPRESSION_ROOTS)) {
      const old = collectClassExpressionSet(before,field,oldExpressionContext);
      const next = collectClassExpressionSet(after,field,newOntology);
      if (field==='disjointClassExpressions') {
        for (const text of ctx.anonymousDisjointGroups.rows.get(iri) ?? [])
          if (!old.accepted.has(text)) next.accepted.delete(text);
      }
      if (field==='equivalentClassExpressions') {
        for (const expression of ctx.managedForks?.get(iri)?.expressions ?? []) {
          old.accepted.delete(expression);
          next.accepted.delete(expression);
        }
      }
      if (field==='superClassExpressions') {
        for (const restriction of arrayOrEmpty(after.restrictions)) {
          const placement = ctx.attributeMultiplicities.get(restriction.onProperty);
          if (!placement?.restrictions.has(restriction)) continue;
          const text = (restriction.redundantDataRangeText || restriction.fallbackExpression)?.trim();
          if (!text) continue;
          const expression = normalizeClassExpression(text,newOntology);
          // The Attribute planner compares these bounds. The fallback text
          // can be valid Manchester even when this row planner cannot write it.
          if (expression) next.accepted.delete(expression.text);
          else next.unresolved.delete(text);
        }
      }
      const uncertainIncoming = [...next.unresolved].filter(text=>!old.unresolved.has(text));
      for (const text of uncertainIncoming) {
        ctx.note('CLASS_EXPRESSION_DEFERRED',
          'A Class expression is outside the currently supported Manchester forms or cannot be resolved',
          `${iri} · ${humanField(field)} · ${text}`);
      }
      const owner = before && graphicalReferences(oldOntology,'classes',iri);
      const rows = owner?.status==='candidate' && owner.elementIds.length===1 ?
        oldOntology._compartmentIndex?.[owner.elementIds[0]] : null;
      const findRow = expression => {
        const matches = arrayOrEmpty(rows?.byName?.[root]).map(id=>rows?.byId?.[id]).filter(row=>{
          const cellValue = row?.subCompartments?.[root]?.[root]?.[cell];
          return normalizeClassExpression(cellValue?.input ?? cellValue?.value,oldExpressionContext)?.text===expression.text;
        });
        return matches.length===1 ? matches[0] : null;
      };
      // Match member and value changes only within the same expression pattern.
      // A Class can have several Boolean expressions or restriction rows.
      const changesByPattern = new Map();
      for (const [from,to,side] of [[old.accepted,next.accepted,'old'],[next.accepted,old.accepted,'new']]) {
        for (const expression of from.values()) {
          const pattern = expression.replacementPattern ?? expression.enumerationPattern;
          if (!pattern || to.has(expression.text)) continue;
          if (!changesByPattern.has(pattern)) changesByPattern.set(pattern,{old:[],new:[]});
          changesByPattern.get(pattern)[side].push(expression);
        }
      }
      const replacedExpressions = new Set();
      for (const {old:removed,new:added} of changesByPattern.values()) {
        if (!removed.length || !added.length) continue;
        for (const expression of [...removed,...added]) replacedExpressions.add(expression.text);
        const [previous] = removed, [replacement] = added;
        const row = findRow(previous);
        const stored = row?.subCompartments?.[root]?.[root]?.[cell];
        const guard = unionGuard(iri,field,replacement.text);
        const uncertain = guard?.overlap ? guard.reason : next.unresolved.size || expressionSourceIncomplete
          ? 'The incoming Class expressions or import closure could not be fully resolved'
          : removed.length!==1 || added.length!==1 || !row?.compartmentId
            ? 'No unique stored Class expression row and replacement could be matched' : null;
        ctx.add({operation:'update',category:'compartment',bucket:'classes',iri,field,uncertain,
          title:`Replace ${humanField(field)}: ${previous.text} → ${replacement.text}`,
          oldValue:previous,newValue:{...replacement,replacesExpression:true,
            ...(guard && replacement.hasClassRestriction ? {disjointUnionRestriction:true} : {}),
            compartmentId:row?.compartmentId,storedText:stored?.input ?? stored?.value}});
      }
      for (const expression of next.accepted.values()) {
        if (replacedExpressions.has(expression.text) || old.accepted.has(expression.text) ||
            (field==='equivalentClassExpressions' && expression.namedComplementIri &&
             hasNamedComplement(oldOntology,iri,expression.namedComplementIri))) continue;
        const guard = unionGuard(iri,field,expression.text);
        let uncertain = guard?.reason;
        if (field==='superClassExpressions' && expression.inverseRoot && !expression.inverseFillerIri &&
            ctx.savedInverseRestrictionLines.some(parts=>parts[0]===iri && parts[2]===expression.restrictionPropertyIri))
          uncertain ||= 'The existing inverse line needs Review before changing its filler to an expression';
        if (!uncertain && field==='disjointClassExpressions' && (expression.objectEnumeration || expression.hasValueOrSelf || expression.inverseRestriction || guard)) {
          uncertain = withheldDisjoint.get(iri)?.get(expression.text);
          if (!uncertain && owner?.elementIds.some(id=>disjointToUnresolved.has(id)))
            uncertain = 'An existing Disjoint line has an unresolved Class endpoint that may represent this axiom';
        }
        ctx.add({operation:'add',category:'compartment',bucket:'classes',iri,field,uncertain,
          title:`Add ${humanField(field)}: ${expression.text}`,
          newValue:{...expression,newClass:!before,
            ...(guard && expression.hasClassRestriction ? {disjointUnionRestriction:true} : {})}});
      }
      for (const expression of old.accepted.values()) {
        const retained = next.accepted.has(expression.text) ||
          (field==='equivalentClassExpressions' && expression.namedComplementIri &&
           hasNamedComplement(newOntology,iri,expression.namedComplementIri));
        if ((expression.objectEnumeration || expression.hasValueOrSelf || expression.inverseRestriction) &&
            (retained || replacedExpressions.has(expression.text))) continue;
        const row = findRow(expression);
        const storedCell = row?.subCompartments?.[root]?.[root]?.[cell];
        const storedText = storedCell?.input ?? storedCell?.value;
        if (retained) {
          // Reuse the existing row ID and its original operand order when
          // shortening IRI spellings from an earlier sync.
          if (row?.compartmentId && typeof storedText==='string' && [...storedText.matchAll(/<([^<>]+)>/g)].some(
            ([,iri])=>availableBases.some(base=>iri.startsWith(base) && iri.length>base.length))) {
            ctx.add({operation:'update',category:'compartment',bucket:'classes',iri,field,
              title:`Shorten names in ${humanField(field)}: ${storedText}`,
              newValue:{...expression,compartmentId:row.compartmentId,storedText}});
          }
          continue;
        }
        const uncertain = uncertainIncoming.length || incomplete ||
            ((expression.objectEnumeration || expression.hasValueOrSelf || expression.inverseRestriction) && expressionSourceIncomplete)
          ? 'The incoming Class expressions or import closure could not be fully resolved'
          : !row?.compartmentId ? 'No unique stored Class expression row to remove'
          : unresolvedNamedRestrictionReplacement(iri,expression,oldOntology,newOntology)
            ? 'Verify the replacement named Restriction before deleting its predecessor text row' : null;
        ctx.add({operation:'remove',category:'compartment',bucket:'classes',iri,field,uncertain,
          title:`Remove ${humanField(field)}: ${expression.text}`,
          oldValue:{...expression,compartmentId:row?.compartmentId,storedText}});
      }
    }
  }
}

function diffClassKeys(ctx) {
  const {oldOntology,newOntology,importSettings,parameters,keyProjection} = ctx;
  if (importSettings.showClasses===false || importSettings.showKeys===false || !parameters.updateExistingElements) return;
  const ownersByClass = new Map();
  for (const owner of arrayOrEmpty(oldOntology._classKeyOwners)) {
    if (!ownersByClass.has(owner.iri)) ownersByClass.set(owner.iri,[]);
    ownersByClass.get(owner.iri).push(owner);
  }
  const missingClosure = arrayOrEmpty(newOntology.sourceRdfQuads).some(quad=>quad.predicate?.value===OWL+'imports');
  for (const [iri,cls] of Object.entries(objectOrEmpty(oldOntology.classes))) {
    if (!newOntology.classes?.[iri] || !isAbsoluteIri(iri) || cls.prefixed==='') continue;
    const owners = ownersByClass.get(iri) ?? [];
    const snapshots = owners.flatMap(owner=>owner.rows);
    const before = new Map(arrayOrEmpty(cls.keys).map(items=>[classKeyIdentity(items),items]));
    const after = keyProjection.byClass.get(iri) ?? new Map();
    const removed = [...before].filter(([identity])=>!after.has(identity));
    const added = [...after].filter(([identity])=>!before.has(identity));
    if (!removed.length && !added.length) continue;
    const [owner] = owners;
    const graphic = oldOntology._diagramElements?.[owner?.elementId];
    const uniqueRows = removed.every(([identity])=>identity && snapshots.filter(row=>
      classKeyIdentity(row.items)===identity).length===1);
    const uncertain = owners.length!==1 || owner?.ambiguous || graphic?.semanticKeyStatus!=='unique' || !uniqueRows
      ? 'The Class or a saved key row could not be matched uniquely'
      : keyProjection.invalid.has(iri) || missingClosure && removed.length
        ? 'The uploaded keys for this Class cannot be compared completely' : null;
    const keepReplacement = parameters.missingRelationships!=='delete' || parameters.missingCompartmentRows!=='delete';
    for (const [operation,rows] of [['remove',removed],['add',added]]) {
      for (const [,items] of rows) {
        ctx.add({operation,category:'compartment',bucket:'classes',iri,field:'keys',
          title:`${namedEntity(iri,newOntology,oldOntology)}: ${operation} key ${rowTitle('keys',items,newOntology)}`,
          uncertain:uncertain || (operation==='add' && removed.length && keepReplacement
            ? 'The existing key is kept by sync settings, so its replacement requires Review' : null),
          ...(operation==='add' ? {newValue:items} : {oldValue:items})});
      }
    }
  }
}

function dataRangeRemovalProtected(ctx) {
  return ctx.parameters.missingCompartmentRows!=='delete' ||
    ctx.parameters.missingRelationships!=='delete' ||
    arrayOrEmpty(ctx.newOntology.unprocessedAxioms).length>0 ||
    arrayOrEmpty(ctx.newOntology.sourceRdfQuads).some(quad=>quad?.predicate?.value===OWL+'imports');
}

function diffEntityDetails(ctx, bucket, iri, oldEntity, newEntity) {
  const schema = FIELD_SCHEMA[bucket];
  if (bucket==='dataTypes') {
    // Compare the meaning of the single DataTypeDefinition compartment,
    // independent of prefix spelling, facet order and literal-list order.
    const before = datatypeDefinitionState(oldEntity,ctx.oldOntology.prefixes);
    const after = datatypeDefinitionState(newEntity,ctx.newOntology.prefixes);
    const changed = before.canonicalDefinition && after.canonicalDefinition
      ? before.canonicalDefinition!==after.canonicalDefinition : !same(before,after);
    if (changed) {
      const clearing = !after.definitionExpression && !after.base && !after.restrictions.length;
      const uncertain = after.definitionRangeIssue || after.definitionExpression && !after.canonicalDefinition
        ? 'The incoming datatype definition could not be parsed completely'
        : before.definitionExpression && !before.canonicalDefinition
          ? 'The diagram datatype definition could not be parsed completely'
          : clearing && dataRangeRemovalProtected(ctx)
          ? 'Clearing a datatype definition requires both removal policies and a complete incoming definition' : null;
      ctx.add({operation:'update',category:'field',bucket,iri,field:'datatypeDefinition',
        oldValue:before,newValue:after,uncertain,
        title:`${namedEntity(iri,ctx.newOntology,ctx.oldOntology)}: changed datatype definition`});
    }
  }
  const subject = namedEntity(iri, ctx.newOntology, ctx.oldOntology);
  // Association roles require occurrence/end identity. A property represented
  // by an Association is planned below as Annotation or AnnotationInv tasks.
  // Keep the generic field for properties drawn as boxes (still deferred).
  if (!(bucket === 'objectProperties' && arrayOrEmpty(oldEntity?._graphics)
      .some(g => g?.elementTypeName === 'Association'))) {
    diffRows(ctx,bucket,iri,'annotations',textualAnnotations(ctx,bucket,iri,oldEntity),
      textualAnnotations(ctx,bucket,iri,newEntity));
  }

  for (const field of schema.sets || []) {
    if (field==='superProperties' && ['objectProperties','dataProperties'].includes(bucket)) continue;
    if (bucket==='individuals' && field==='types') {
      if (!planClassNameAssertion(ctx,iri,oldEntity,newEntity))
        diffStringSet(ctx,bucket,iri,field,arrayOrEmpty(oldEntity[field]).filter(isAbsoluteIri),
          arrayOrEmpty(newEntity[field]).filter(isAbsoluteIri));
    } else diffStringSet(ctx, bucket, iri, field, oldEntity[field], newEntity[field]);
  }
  for (const field of schema.scalar || []) {
    if (bucket==='dataTypes' && ['base','definitionExpression'].includes(field)) continue;
    if (bucket==='dataProperties' && field==='rangeExpression' &&
        arrayOrEmpty(newEntity.domain).some(cls=>arrayOrEmpty(ctx.newOntology.classes?.[cls]?.dataProperties).includes(iri)))
      continue;
    const oldValue = oldEntity[field] ?? null, newValue = newEntity[field] ?? null;
    // Multiplicity is a textual graphical value. Treat 0 and '0', or an
    // absent value and an empty display, as equal before reporting a change.
    if (field === 'multiplicity'
      ? String(oldValue ?? '') === String(newValue ?? '')
      : same(oldValue, newValue)) continue;
    // Expression arrays are compared as sets of strings, not whole-object JSON.
    if (Array.isArray(oldValue) || Array.isArray(newValue)) {
      const a = arrayOrEmpty(oldValue), b = arrayOrEmpty(newValue);
      if (a.every(v => typeof v === 'string') && b.every(v => typeof v === 'string')) {
        diffStringSet(ctx, bucket, iri, field, a, b); continue;
      }
    }
    ctx.add({ operation: 'update', category: 'field', bucket, iri, field,
      title: `${subject}: changed ${humanField(field)}`, oldValue, newValue });
  }
  // Association flags are compared once per drawable property/Class-pair
  // occurrence below. If neither side has a matched drawable Association,
  // retain the generic semantic change rather than silently dropping a flag
  // on an unpaired or standalone ObjectProperty representation.
  const matchedAssociation = bucket === 'objectProperties' && (() => {
    const before = collectAssociationAppearances(ctx.oldOntology,iri,{existing:true});
    const after = collectAssociationAppearances(ctx.newOntology,iri);
    if (before.issue || after.issue) return false;
    const incoming = new Set(after.appearances.map(associationAppearanceKey));
    return before.appearances.some(a=>incoming.has(associationAppearanceKey(a)));
  })();
  if (schema.characteristics && !matchedAssociation) {
    const a = objectOrEmpty(oldEntity.characteristics), b = objectOrEmpty(newEntity.characteristics);
    for (const characteristic of uniqueSorted([...Object.keys(a), ...Object.keys(b)])) {
      const oldValue = a[characteristic] === true, newValue = b[characteristic] === true;
      if (oldValue === newValue) continue;
      ctx.add({ operation: 'update', category: 'field', bucket, iri,
        field: `characteristics.${characteristic}`,
        title: `${subject}: ${newValue ? 'enabled' : 'disabled'} ${characteristic}`,
        oldValue, newValue });
    }
  }
  for (const field of schema.rows || []) {
    if (bucket==='dataTypes' && field==='restrictions') continue;
    if (bucket==='classes' && field==='restrictions') {
      // The exact line or textual planner already reports these axioms.
      // Keep generic Review for any source row it could not account for.
      diffRows(ctx,bucket,iri,field,
        arrayOrEmpty(oldEntity[field]).filter(row=>!ctx.routedRestrictions.before.has(row)),
        arrayOrEmpty(newEntity[field]).filter(row=>!ctx.routedRestrictions.after.has(row)),
        row=>matchesStoredMultiplicity(ctx,iri,newEntity,row));
      continue;
    }
    const oldRows = field === 'objFacts' ? arrayOrEmpty(oldEntity[field]).filter(f => !INDIVIDUAL_SYMMETRIC[f?.p]) : oldEntity[field];
    const newRows = field === 'objFacts' ? arrayOrEmpty(newEntity[field]).filter(f => !INDIVIDUAL_SYMMETRIC[f?.p]) : newEntity[field];
    diffRows(ctx, bucket, iri, field, oldRows, newRows);
  }
}

/**
 * Match the full importer's formatCardinalityRange() exactly. An exact
 * (qualified or unqualified) cardinality wins; otherwise use min/max.
 * Cardinality 0 is valid and must not be discarded as a falsey value.
 */
export function formatAttributeCardinalityRange({
  cardinality = null,
  minCardinality = null,
  maxCardinality = null,
  qualifiedCardinality = null,
  minQualifiedCardinality = null,
  maxQualifiedCardinality = null
} = {}) {
  const exact = qualifiedCardinality ?? cardinality;
  if (Number.isFinite(exact)) return `${exact}..${exact}`;
  const min = minQualifiedCardinality ?? minCardinality;
  const max = maxQualifiedCardinality ?? maxCardinality;
  if (Number.isFinite(min) && Number.isFinite(max)) return `${min}..${max}`;
  if (Number.isFinite(min)) return `${min}..*`;
  if (Number.isFinite(max)) return `0..${max}`;
  return null;
}

// A Class attribute counts values of its property on the attribute's owner.
// A qualified restriction fits when its filler covers the attribute's range.
export function projectAttributeMultiplicities(ontology, settings = {}) {
  const projection = new Map();
  if (!isRecord(ontology) || settings.showClasses === false || settings.showDataProperties === false ||
      settings.showPropertyRestrictions === false || settings.showDataCardinalityRestrictionsAsMultiplicity === false) {
    return projection;
  }
  for (const [classIri, cls] of Object.entries(objectOrEmpty(ontology.classes))) {
    for (const restriction of arrayOrEmpty(cls.restrictions)) {
      if (restriction.raw || restriction.inverse || restriction.onClass || restriction.hasSelf != null ||
          restriction.someValuesFrom != null || restriction.allValuesFrom != null || restriction.hasValue != null) continue;
      const property = ontology.dataProperties?.[restriction.onProperty];
      if (!property || property.domain?.length !== 1 || property.domain[0] !== classIri ||
          property.Qualifiers?.length) continue;

      const {
        cardinality, minCardinality, maxCardinality,
        qualifiedCardinality, minQualifiedCardinality, maxQualifiedCardinality
      } = restriction;
      const qualified = [qualifiedCardinality, minQualifiedCardinality, maxQualifiedCardinality].some(value => value != null);
      const unqualified = [cardinality, minCardinality, maxCardinality].some(value => value != null);
      if (qualified === unqualified) continue;
      if (qualified) {
        if (property.rangeExpressionIssue) continue;
        if (restriction.onDataRangeExpression) {
          if (!property.rangeExpression) continue;
          const filler = canonicalDataRange(restriction.onDataRangeExpression, ontology.prefixes);
          if (!filler || filler !== canonicalDataRange(property.rangeExpression, ontology.prefixes)) continue;
        } else if (property.range?.length !== 1 || property.range[0] !== restriction.onDataRange) continue;
      } else if (restriction.onDataRange || restriction.onDataRangeExpression) {
        continue;
      }

      const exact = qualified ? qualifiedCardinality : cardinality;
      const min = qualified ? minQualifiedCardinality : minCardinality;
      const max = qualified ? maxQualifiedCardinality : maxCardinality;
      const bounds = [exact, min, max].filter(value => value != null);
      // One OWL restriction carries one cardinality predicate.
      if (bounds.length !== 1 || !Number.isSafeInteger(bounds[0]) || bounds[0] < 0) continue;
      const entry = projection.get(restriction.onProperty) ??
        {classIri, min: 0, max: Infinity, restrictions: new Set()};
      entry.min = Math.max(entry.min, exact ?? min ?? 0);
      entry.max = Math.min(entry.max, exact ?? max ?? Infinity);
      entry.restrictions.add(restriction);
      projection.set(restriction.onProperty, entry);
    }
  }
  for (const [propertyIri, entry] of projection) {
    if (entry.min > entry.max || (entry.min === 0 && entry.max === Infinity)) {
      projection.delete(propertyIri);
    } else {
      entry.multiplicity = entry.min === entry.max ? String(entry.min) :
        formatAttributeCardinalityRange({minCardinality: entry.min, maxCardinality: entry.max});
    }
  }
  return projection;
}

export function withDerivedAttributeMultiplicities(ontology, importSettings = {},
    projection = projectAttributeMultiplicities(ontology, importSettings)) {
  if (!projection.size) return ontology;
  const dataProperties = {...ontology.dataProperties};
  for (const [iri, {multiplicity}] of projection) {
    dataProperties[iri] = {...dataProperties[iri], multiplicity};
  }
  return {...ontology, dataProperties};
}

/** Keep the Association cardinality display compatible with the full importer. */
export function formatAssociationCardinalityRange(restriction={}) {
  const exact=Number.isInteger(restriction.qualifiedCardinality) ?
    restriction.qualifiedCardinality :
    (Number.isInteger(restriction.cardinality) ? restriction.cardinality : null);
  if (exact!==null) return String(exact);
  const min=Number.isInteger(restriction.minQualifiedCardinality) ?
    restriction.minQualifiedCardinality :
    (Number.isInteger(restriction.minCardinality) ? restriction.minCardinality : 0);
  const max=Number.isInteger(restriction.maxQualifiedCardinality) ?
    restriction.maxQualifiedCardinality :
    (Number.isInteger(restriction.maxCardinality) ? restriction.maxCardinality : null);
  const hasBound=['minQualifiedCardinality','minCardinality',
    'maxQualifiedCardinality','maxCardinality'].some(key=>Number.isInteger(restriction[key]));
  return hasBound ? `${min}..${max===null ? '*' : max}` : null;
}

/**
 * Project Class subClassOf object-property cardinality restrictions onto the
 * Association end that actually displays them. This is the same projection
 * used by the full importer for ordinary forward restrictions, extended to an
 * explicit named inverse role for owl:onProperty [ owl:inverseOf :P ].
 *
 * Qualified restrictions must name the declared range (or inverse range).
 * Unqualified restrictions without owl:onClass are safe only for a single,
 * named, declared domain/range pair. Never use class membership alone as a
 * proxy for which end of an Association is constrained.
 *
 * The original importer overwrites an earlier applicable restriction with a
 * later one. Preserve that behavior without modifying the caller's ontology.
 */
export function withDerivedAssociationMultiplicities(ontology, importSettings = {}) {
  if (!isRecord(ontology) ||
      (importSettings?.showPropertyRestrictions ?? true) !== true ||
      (importSettings?.showObjectCardinalityRestrictionsAsMultiplicity ?? true) !== true) {
    return ontology;
  }
  const originals = objectOrEmpty(ontology.objectProperties);
  let modified = null;
  const properties = () => modified || originals;
  const candidatesForInverse = (propertyIri, property) => {
    const otherIris = new Set(arrayOrEmpty(property.inverseOf));
    for (const [iri, other] of Object.entries(originals)) {
      if (arrayOrEmpty(other?.inverseOf).includes(propertyIri)) otherIris.add(iri);
    }
    return [...otherIris].filter(iri => {
      const partner = originals[iri];
      return isRecord(partner) && iri!==propertyIri &&
        arrayOrEmpty(partner.domain).length===1 &&
        arrayOrEmpty(partner.range).length===1 &&
        partner.domain[0]===property.range[0] &&
        partner.range[0]===property.domain[0];
    });
  };
  for (const [classIri, cls] of Object.entries(objectOrEmpty(ontology.classes))) {
    for (const restriction of arrayOrEmpty(cls?.restrictions)) {
      if (!isRecord(restriction) || restriction.raw === true || restriction.inverseExpression ||
          typeof restriction.onProperty !== 'string' ||
          restriction.someValuesFrom != null || restriction.allValuesFrom != null ||
          restriction.hasValue != null) continue;
      const prop=properties()[restriction.onProperty];
      if (!isRecord(prop) || arrayOrEmpty(prop.domain).length!==1 ||
          arrayOrEmpty(prop.range).length!==1 ||
          !ontology.classes?.[prop.domain[0]] || !ontology.classes?.[prop.range[0]]) continue;
      const cardinality = formatAssociationCardinalityRange(restriction);
      if (cardinality == null) continue;
      const expectedSubject=restriction.inverse===true ? prop.range[0] : prop.domain[0];
      const expectedTarget=restriction.inverse===true ? prop.domain[0] : prop.range[0];
      if (classIri!==expectedSubject ||
          (restriction.onClass != null && restriction.onClass!==expectedTarget) ||
          (restriction.onClass == null &&
           ['qualifiedCardinality','minQualifiedCardinality','maxQualifiedCardinality']
             .some(key=>Number.isInteger(restriction[key])))) continue;
      let propertyToUpdate=restriction.onProperty;
      if (restriction.inverse===true) {
        const inverses=candidatesForInverse(restriction.onProperty,prop);
        // A named inverse Association end is required; don't invent NameInv.
        if (inverses.length!==1) continue;
        propertyToUpdate=inverses[0];
      }
      if (!modified) modified={...originals};
      modified[propertyToUpdate]={...properties()[propertyToUpdate],multiplicity:cardinality};
    }
  }
  return modified ? {...ontology,objectProperties:modified} : ontology;
}

// A multiplicity represents a qualified restriction only when one saved
// carrier supplies the same property, domain, range and bounds.
function matchesStoredMultiplicity(ctx,classIri,cls,row) {
  const {oldOntology:old,newOntology:upload,importSettings:settings} = ctx;
  if (settings.showPropertyRestrictions===false || row?.raw || row?.inverse || row?.inverseExpression ||
      [row?.someValuesFrom,row?.allValuesFrom,row?.hasValue,row?.hasSelf].some(value=>value!=null)) return false;
  const propertyIri = row?.onProperty;
  const cardinalityFields = RESTRICTION_CARDINALITY_FIELDS.filter(field=>row?.[field]!=null);
  if (!propertyIri || cardinalityFields.length!==1 ||
      !['qualifiedCardinality','minQualifiedCardinality','maxQualifiedCardinality'].includes(cardinalityFields[0]) ||
      !Number.isSafeInteger(row[cardinalityFields[0]]) || row[cardinalityFields[0]]<0 ||
      arrayOrEmpty(cls.restrictions).filter(other=>other?.onProperty===propertyIri &&
        !other.inverse && RESTRICTION_CARDINALITY_FIELDS.some(field=>other[field]!=null)).length!==1) return false;

  const data = isAbsoluteIri(row.onDataRange) && !row.onDataRangeExpression && row.onClass==null;
  const filler = data ? row.onDataRange : row.onClass;
  if (!isAbsoluteIri(filler) || !data && (row.onDataRange!=null || row.onDataRangeExpression)) return false;
  const bucket = data ? 'dataProperties' : 'objectProperties';
  const otherBucket = data ? 'objectProperties' : 'dataProperties';
  if (old[otherBucket]?.[propertyIri] || upload[otherBucket]?.[propertyIri]) return false;
  const before = old[bucket]?.[propertyIri], after = upload[bucket]?.[propertyIri];
  if (![before,after].every(prop=>same(prop?.domain,[classIri]) && same(prop?.range,[filler]) &&
      !prop.rangeExpression && !prop.rangeExpressionIssue && !arrayOrEmpty(prop.Qualifiers).length)) return false;
  const route = ownedPropertyRoute(ctx,bucket,propertyIri);
  if (!route || route.boxes.length) return false;

  if (data) {
    const placement = ctx.attributeMultiplicities.get(propertyIri);
    const [owner] = route.attrs;
    if (placement?.classIri!==classIri || placement.restrictions.size!==1 ||
        !placement.restrictions.has(row) || route.attrs.length!==1 || owner.classIri!==classIri) return false;
    const saved = old._compartmentIndex?.[owner.elementId]?.byId?.[owner.compartmentId];
    return String(storedClassCell(saved,'Attributes','Multiplicity') ?? '').trim()===placement.multiplicity;
  }

  if (settings.showObjectCardinalityRestrictionsAsMultiplicity===false ||
      route.attrs.length || route.associations.length!==1) return false;
  const [carrier] = route.associations;
  const graphic = old._diagramElements?.[carrier.elementId];
  if (graphic?.semanticKeyStatus!=='unique') return false;
  const {appearances,issue} = collectAssociationAppearances(old,propertyIri,{existing:true});
  if (issue || appearances.length!==1 || appearances[0].domainIri!==classIri ||
      appearances[0].rangeIri!==filler) return false;
  const inverse = associationNameIri(associationSnapshotName(old,graphic.elementId,'Name'),old.prefixes)!==propertyIri;
  const [multiplicity,...duplicates] = storedClassRows(old,graphic.elementId,inverse?'MultiplicityInv':'Multiplicity');
  if (!multiplicity || duplicates.length || populatedCells(multiplicity.subCompartments)) return false;
  const value = String(multiplicity.input ?? multiplicity.value ?? '').trim()
    .replace(/^\[\s*(.*?)\s*\]$/u,'$1');
  return value===formatAssociationCardinalityRange(row);
}

/**
 * Class.Attributes represents either a DataProperty OR an ObjectProperty.
 * The OWLGrEd reader classifies the stored row from its Type: a named Class
 * denotes object; an XSD or named datatype denotes data. Keep the kinds
 * separate (OWL allows property punning) and do not infer an Attribute row
 * merely from a semantic property already drawn as an Association.
 *
 * This is semantic planning only: import visibility is checked by renderer.
 */
function classAttributeRecords(ontology, classIri) {
  const cls = objectOrEmpty(ontology?.classes?.[classIri]);
  const result = {};
  for (const kind of ['data', 'object']) {
    const properties = objectOrEmpty(ontology?.[kind === 'data' ? 'dataProperties' : 'objectProperties']);
    for (const propertyIri of arrayOrEmpty(kind === 'data' ? cls.dataProperties : cls.objectProperties)) {
      if (typeof propertyIri !== 'string' || !propertyIri || !isRecord(properties[propertyIri])) continue;
      // Preserve historical data-property keys for backwards compatibility.
      const key = kind === 'data' ? propertyIri : `object:${propertyIri}`;
      const property = cloneSyncData(properties[propertyIri]);
      if (kind==='data' && property.rangeExpression) {
        property.canonicalRangeExpression = canonicalDataRange(property.rangeExpression,ontology.prefixes);
        if (!property.canonicalRangeExpression) property.rangeExpressionIssue = true;
      }
      result[key] = {iri:propertyIri,kind,property};
    }
  }
  return result;
}

/** Does the existing Class have a REAL textual ObjectProperty row? A
 * semantic Class.objectProperties reference alone is insufficient: the same
 * property could be represented exclusively by an Association line.
 * null means that no reliable graphical snapshot was supplied.
 */
function existingTextObjectAttribute(ontology, classIri, propertyIri) {
  const indexes = ontology?._compartmentIndex;
  const graphics = ontology?._diagramElements;
  if (!isRecord(indexes) || !isRecord(graphics)) return null;
  const ids = Object.entries(graphics).filter(([id,g]) =>
    g?.elementTypeName === 'Class' &&
    (g?.semanticKey === JSON.stringify(['OWLGrEd',1,'Class',classIri]) ||
     arrayOrEmpty(ontology?.classes?.[classIri]?._graphics).some(x=>x.elementId===id)))
    .map(([id])=>id);
  if (!ids.length) return null;
  const prefixes=objectOrEmpty(ontology.prefixes);
  const expand=name=>{
    if (typeof name !== 'string' || !name.trim()) return null;
    const raw=name.trim();
    if (/^<[^<>\s]+>$/.test(raw)) return raw.slice(1,-1);
    if (/^(?:https?:\/\/|urn:)/i.test(raw)) return raw;
    const i=raw.indexOf(':');
    const ns=i>=0 ? prefixes[raw.slice(0,i)] : (prefixes[''] ?? prefixes[':']);
    return typeof ns==='string' && ns ? ns+raw.slice(i+1) : null;
  };
  return ids.some(id=>{
    const rows=objectOrEmpty(indexes[id]);
    return arrayOrEmpty(rows?.byName?.Attributes).some(cid=>{
      const root=rows?.byId?.[cid];
      return expand(root?.subCompartments?.Attributes?.Attributes?.Name?.input ??
        root?.subCompartments?.Attributes?.Attributes?.Name?.value) === propertyIri;
    });
  });
}

/** Only fields the graphical Attributes row actually renders are compared. */
function attributeAppearance(record) {
  if (!record) return null;
  const p = record.property;
  const sortedNames = name => uniqueSorted(arrayOrEmpty(p[name]).filter(x => typeof x === 'string'));
  return {
    type: p.canonicalRangeExpression || p.rangeExpression || arrayOrEmpty(p.range)[0] || null,
    multiplicity: String(p.multiplicity ?? ''),
    functional: p.characteristics?.FunctionalProperty === true,
    annotations: effectiveAnnotations(p).map(a => rowFingerprint(a, 'annotations')).sort(),
    superProperties: sortedNames('superProperties'),
    equivalentProperties: sortedNames('equivalentProperties'),
    disjointProperties: sortedNames('disjointProperties')
  };
}

/**
 * A graphical Class Attribute is one root compartment, but its four embedded
 * JSON lists are independent collections. Diff those entries separately so
 * Review -> Keep can keep JUST a removed item without blocking additions.
 * Scalar fields still use the existing in-place Attribute `set` operation.
 */
function propertyAttributeAllowed(ctx, record, classIri, existing = false) {
  const bucket = record.kind==='object' ? 'objectProperties' : 'dataProperties';
  const owner = ownedPropertyRoute(ctx,bucket,record.iri);
  if (standaloneOwned(ctx,bucket,record.iri) || propertyMigrating(ctx,bucket,record.iri)) return false;
  if (existing && owner?.attrs.length) return owner.attrs.some(row=>row.classIri===classIri);
  if (arrayOrEmpty(record.property.domain).length && !record.property.domain.includes(classIri)) return false;
  if (!existing && record.kind==='object') {
    if (owner?.associations.length && !owner.attrs.length) return false;
    if (!owner && ctx.importSettings.showObjectPropertiesType_graph===true &&
        ctx.importSettings.showObjectPropertiesType_text===true &&
        collectAssociationAppearances(ctx.newOntology,record.iri).appearances.length) return false;
  }
  return true;
}

function propertyAttributeReviewVisible(ctx,kind) {
  const settings = ctx.importSettings;
  return settings.showClasses!==false && (kind==='data' ? settings.showDataProperties!==false :
    settings.showObjectProperties!==false && settings.showObjectPropertiesType_text===true);
}

function planAttributeDomainReviews(ctx) {
  if (!propertyReviewRequested(ctx.parameters)) return;
  const {oldOntology:diagram,newOntology:upload,parameters} = ctx;
  for (const [bucket,kind] of [['objectProperties','object'],['dataProperties','data']]) {
    if (!propertyAttributeReviewVisible(ctx,kind)) continue;
    for (const [iri,old] of Object.entries(objectOrEmpty(diagram[bucket]))) {
      if (propertyMigrating(ctx,bucket,iri)) continue;
      const route = ownedPropertyRoute(ctx,bucket,iri);
      const next = upload[bucket]?.[iri];
      if (!next || route?.attrs.length!==1 || route.associations.length || route.boxes.length) continue;
      const [source] = route.attrs;
      const domain = uniqueSorted(arrayOrEmpty(next.domain));
      if (domain.length!==1 || domain[0]===source.classIri) continue;
      const [destination] = domain;
      const before = standalonePropertyState(bucket,iri,old,diagram);
      const after = standalonePropertyState(bucket,iri,next,upload);
      const id = savedNamedBoxId(diagram,'Class','Class',destination);
      const exact = id && before.domain[0]===source.classIri && simpleSavedAttribute(diagram,source,iri) &&
        simplePropertyMigration(before) && simplePropertyMigration(after) &&
        same({...before,domain:after.domain},after) && !arrayOrEmpty(old.propertyChains).length &&
        !arrayOrEmpty(next.propertyChains).length && completeReviewSource(upload) &&
        arrayOrEmpty(upload.classes?.[destination]?.[bucket]).includes(iri) && parameters.addNewElements &&
        parameters.newElementPlacement!=='none';
      const entry = ctx.add({operation:'update',category:'compartment',bucket:'classes',iri:source.classIri,
        field:'attributeDomain',title:`Review Attribute domain of ${namedEntity(iri,upload,diagram)}`});
      markPropertyReview(entry,{iri,representation:'Class Attribute',field:'Domain',before:[source.classIri],after:[destination]},
        {kind:'attributeMove',action:'replace',bucket,iri,source,toId:id,destination,range:before.range[0]},
        exact?null:'The existing Attribute or its destination is ambiguous or has additional semantics');
      ctx.propertyMigrations.add(propertyRouteKey(bucket,iri));
    }
  }
}

function diffClassAttributes(ctx) {
  planAttributeDomainReviews(ctx);
  const oldClasses = objectOrEmpty(ctx.oldOntology.classes);
  const newClasses = objectOrEmpty(ctx.newOntology.classes);
  const nested = ['annotations'];
  for (const iri of uniqueSorted([...Object.keys(oldClasses), ...Object.keys(newClasses)])) {
    // Whole-Class additions/deletions already have entity operations.
    if (!oldClasses[iri] || !newClasses[iri]) continue;
    const before = classAttributeRecords(ctx.oldOntology, iri);
    const after = classAttributeRecords(ctx.newOntology, iri);
    const className = namedEntity(iri, ctx.newOntology, ctx.oldOntology);
    for (const propertyIri of uniqueSorted([...Object.keys(before), ...Object.keys(after)])) {
      const old = before[propertyIri], next = after[propertyIri];
      const a = old && propertyAttributeAllowed(ctx,old,iri,true) ? old : null;
      const b = next && propertyAttributeAllowed(ctx,next,iri) ? next : null;
      if (!a && !b) continue;
      // Never attempt to edit a non-existent text row just because an
      // Association contributed this property to Class.objectProperties.
      if (a?.kind === 'object' &&
          existingTextObjectAttribute(ctx.oldOntology,iri,a.iri) === false) continue;
      const propertyName = namedEntity((a || b).iri, ctx.newOntology, ctx.oldOntology);
      if (!a && b) {
        const bucket = b.kind==='object' ? 'objectProperties' : 'dataProperties';
        const oldOwners = ownedPropertyRoute(ctx,bucket,b.iri)?.attrs ?? [];
        if (oldOwners.some(row=>!arrayOrEmpty(b.property.domain).includes(row.classIri)) &&
            ctx.parameters.missingCompartmentRows!=='delete') {
          ctx.note('PROPERTY_DOMAIN_REVIEW','The existing Attribute is kept by the missing compartment policy.',b.iri);
          continue;
        }
        ctx.add({operation:'add',category:'compartment',bucket:'classes',iri,
          field:'attributes',title:`${className}: add attribute ${propertyName}`,
          uncertain:b.property.rangeExpressionIssue ? 'Unresolved data property range' : null,
          newValue:b});
        continue;
      }
      if (a && !b) {
        const protectedOwner = arrayOrEmpty(ctx.oldOntology._propertyRelationOwners).some(owner=>
          owner.representation==='attribute' && owner.classIri===iri && owner.propertyIri===a.iri &&
          (owner.ambiguous || owner.references.length));
        const entry = ctx.add({operation:'remove',category:'compartment',bucket:'classes',iri,
          field:'attributes',title:`${className}: remove attribute ${propertyName}`,
          uncertain:protectedOwner ? 'The Attribute has property relation rows whose ownership must be preserved during removal' : null,
          oldValue:a});
        if (ctx.parameters.missingCompartmentRows==='review' && ctx.parameters.updateExistingElements &&
            propertyAttributeReviewVisible(ctx,a.kind)) {
          const bucket = a.kind==='data'?'dataProperties':'objectProperties';
          const route = ownedPropertyRoute(ctx,bucket,a.iri);
          const source = route?.attrs[0], range = arrayOrEmpty(a.property.range);
          const exact = !protectedOwner && source?.classIri===iri && route.attrs.length===1 && !route.associations.length &&
            !route.boxes.length && simpleSavedAttribute(ctx.oldOntology,source,a.iri) && range.length===1 &&
            propertyReviewAbsent(ctx,a.iri,bucket) && completeReviewSource(ctx.newOntology);
          markPropertyReview(entry,{iri:a.iri,representation:'Class Attribute',field:'Attribute',owner:iri,
            before:[a.iri,...range],after:[]},exact ? {kind:'attributeRemove',action:'remove',iri:a.iri,bucket,
              source,range:range[0]} : null,exact?null:'The Attribute is referenced, shared, or has additional data');
        }
        continue;
      }
      const oldDisplay = attributeAppearance(a), newDisplay = attributeAppearance(b);
      const scalarChanged = ['type','multiplicity','functional'].filter(f =>
        !same(oldDisplay[f],newDisplay[f]));
      if (scalarChanged.includes('type') && oldDisplay.type && ctx.parameters.updateExistingElements &&
          [ctx.parameters.missingRelationships,ctx.parameters.missingCompartmentRows].includes('review') &&
          propertyAttributeReviewVisible(ctx,b.kind)) {
        const bucket = b.kind==='data'?'dataProperties':'objectProperties';
        const route = ownedPropertyRoute(ctx,bucket,b.iri);
        const source = route?.attrs.find(owner=>owner.classIri===iri);
        const oldRange = arrayOrEmpty(a.property.range), nextRange = arrayOrEmpty(b.property.range);
        const safe = propertyReviewRequested(ctx.parameters) && !!source && route.attrs.length===1 &&
          !route.associations.length && !route.boxes.length && oldRange.length===1 &&
          !a.property.rangeExpression && !b.property.rangeExpression && !b.property.rangeExpressionIssue &&
          (b.kind==='data'?nextRange.length<=1:nextRange.length===1 &&
            !!savedNamedBoxId(ctx.oldOntology,'Class','Class',nextRange[0])) && completeReviewSource(ctx.newOntology);
        const entry = ctx.add({operation:'update',category:'compartment',bucket:'classes',iri,field:'attributeRange',
          title:`Review Attribute range of ${propertyName}`,oldValue:a,newValue:b});
        markPropertyReview(entry,{iri:b.iri,representation:'Class Attribute',owner:iri,field:'Range',
          before:oldRange.length?oldRange:[oldDisplay.type],after:nextRange.length?nextRange:[newDisplay.type].filter(Boolean)},
          safe ? {kind:'attributeRange',action:'replace',bucket,iri:b.iri,source,value:{...b,changedFields:['type']}} : null,
          safe?null:'The saved range or its replacement cannot be verified under the current policies');
        scalarChanged.splice(scalarChanged.indexOf('type'),1);
      }
      if (b.kind==='data' && scalarChanged.includes('type') &&
          (b.property.rangeExpressionIssue || (!newDisplay.type && oldDisplay.type && dataRangeRemovalProtected(ctx)))) {
        scalarChanged.splice(scalarChanged.indexOf('type'),1);
        ctx.note('DATA_PROPERTY_RANGE_DEFERRED',
          'The range is unresolved or clearing the Attribute type requires both removal policies',propertyIri);
      }
      if (scalarChanged.length) {
        ctx.add({operation:'update',category:'compartment',bucket:'classes',iri,
          field:'attributes',title:`${className}: update attribute ${propertyName}`,
          description:`Changed ${scalarChanged.join(', ')}`,
          oldValue:a,newValue:{...b,changedFields:scalarChanged}});
      }
      for (const subfield of nested) {
        const oldItems = subfield === 'annotations'
          ? effectiveAnnotations(a.property) : arrayOrEmpty(a.property[subfield]);
        const newItems = subfield === 'annotations'
          ? effectiveAnnotations(b.property) : arrayOrEmpty(b.property[subfield]);
        const diff = multisetDelta(oldItems,newItems,subfield);
        for (const [operation,items] of [['add',diff.added],['remove',diff.removed]]) {
          for (const item of items) {
            const display = subfield === 'annotations'
              ? rowTitle('annotations',item,ctx.newOntology)
              : namedEntity(item,ctx.newOntology,ctx.oldOntology);
            const value = {attributeIri:b.iri,kind:b.kind,subfield,
              item:cloneSyncData(item)};
            ctx.add({operation,category:'compartment',bucket:'classes',iri,
              field:'attributeItems',
              title:`${className}: ${operation} ${subfield} ${display} in attribute ${propertyName}`,
              ...(operation === 'add' ? {newValue:value} : {oldValue:value})});
          }
        }
      }
    }
  }
}

const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const DECLARATION_KINDS = new Map([
  [OWL + 'Class', 'classes'], [RDFS + 'Class', 'classes'],
  [OWL + 'NamedIndividual', 'individuals'], [OWL + 'ObjectProperty', 'objectProperties'],
  [OWL + 'DatatypeProperty', 'dataProperties'], [OWL + 'AnnotationProperty', 'annotationProperties'],
  [RDFS + 'Datatype', 'dataTypes']
]);
const PROPERTY_KINDS = ['objectProperties', 'dataProperties', 'annotationProperties'];
const CLASS_PREDICATES = new Set([RDFS + 'subClassOf', OWL + 'disjointWith', OWL + 'complementOf']);
const INDIVIDUAL_PREDICATES = new Set([OWL + 'sameAs', OWL + 'differentFrom', OWL + 'sourceIndividual', OWL + 'targetIndividual']);
const OWL_REFERENCE_PREDICATES = new Set([
  'imports', 'versionIRI', 'priorVersion', 'versionInfo', 'backwardCompatibleWith',
  'incompatibleWith', 'deprecated', 'equivalentClass', 'disjointWith', 'disjointUnionOf',
  'sameAs', 'differentFrom', 'oneOf', 'intersectionOf', 'unionOf', 'complementOf',
  'datatypeComplementOf', 'onDatatype', 'withRestrictions', 'onProperty', 'onProperties',
  'someValuesFrom', 'allValuesFrom', 'hasValue', 'hasSelf', 'minCardinality', 'maxCardinality',
  'cardinality', 'minQualifiedCardinality', 'maxQualifiedCardinality', 'qualifiedCardinality',
  'onClass', 'onDataRange', 'onDataType', 'members', 'distinctMembers', 'hasKey',
  'propertyChainAxiom', 'inverseOf', 'equivalentProperty', 'propertyDisjointWith',
  'sourceIndividual', 'assertionProperty', 'targetIndividual', 'targetValue',
  'annotatedSource', 'annotatedTarget', 'annotatedProperty',
  'topObjectProperty', 'bottomObjectProperty', 'topDataProperty', 'bottomDataProperty'
]);
const isAbsoluteIri = value => typeof value === 'string' &&
  /^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/u.test(value);

/**
 * Index the lossless parser dataset, including each triple in anonymous
 * structures and the datatype of each literal. Ambiguous RDF positions
 * (annotation targets, RDF lists, undeclared predicates, etc.) protect all
 * possible roles. Literal lexical text and graph names do not assert entities.
 */
export function buildReferenceIndex(ontology) {
  const declarations = new Map();
  const references = new Map();
  const incomplete = new Set();
  const quads = ontology.sourceRdfQuads;
  if (!Array.isArray(quads)) incomplete.add('Complete parser RDF dataset is unavailable');
  if (arrayOrEmpty(ontology.unprocessedAxioms).length || arrayOrEmpty(ontology.diagnostics?.pending).length)
    incomplete.add('The parser reported unprocessed axioms');
  const add = (index, iri, kinds, evidence) => {
    if (!isAbsoluteIri(iri)) {
      incomplete.add('A named RDF term is unresolved');
      return;
    }
    if (!index.has(iri)) index.set(iri, []);
    index.get(iri).push({kinds, ...evidence});
  };
  for (const [bucket] of Object.entries(BUCKETS)) {
    for (const iri of Object.keys(objectOrEmpty(ontology[bucket])))
      add(declarations, iri, [bucket], {path: [bucket, iri], parsedEntity: true});
  }
  const rawQuads = arrayOrEmpty(quads);
  const propertyKinds = new Map();
  for (const {subject, predicate, object} of rawQuads.filter(isRecord)) {
    const kind = DECLARATION_KINDS.get(object?.value);
    if (subject?.termType !== 'NamedNode' || predicate?.value !== RDF + 'type' || !PROPERTY_KINDS.includes(kind))
      continue;
    if (!propertyKinds.has(subject.value)) propertyKinds.set(subject.value, new Set());
    propertyKinds.get(subject.value).add(kind);
  }
  for (const [index, quad] of rawQuads.entries()) {
    const {subject, predicate, object} = quad ?? {};
    if (!['NamedNode', 'BlankNode'].includes(subject?.termType) ||
        predicate?.termType !== 'NamedNode' ||
        !['NamedNode', 'BlankNode', 'Literal'].includes(object?.termType)) {
      incomplete.add('The parser dataset contains an unsupported RDF term');
      continue;
    }
    const p = predicate.value;
    const o = object.value;
    const visit = (term, position, kinds = null, target = references) => {
      if (term.termType === 'NamedNode') add(target, term.value, kinds, {index, position, predicate: p});
    };
    if (p === RDF + 'type' && DECLARATION_KINDS.has(o) && object.termType === 'NamedNode') {
      visit(subject, 'subject', [DECLARATION_KINDS.get(o)], declarations);
      continue;
    }
    if (p === OWL + 'imports') incomplete.add('The imported ontology closure is unavailable');
    if (typeof p === 'string' && p.startsWith(OWL) && !OWL_REFERENCE_PREDICATES.has(p.slice(OWL.length)))
      incomplete.add('The RDF dataset includes an unrecognized OWL predicate');
    const knownKinds = propertyKinds.get(p);
    visit(predicate, 'predicate', knownKinds ? [...knownKinds] : PROPERTY_KINDS);
    if (p === RDF + 'type' && ![OWL, RDF, RDFS].some(ns => String(o).startsWith(ns))) {
      visit(subject, 'subject', ['individuals']);
      visit(object, 'object', ['classes']);
    } else if (CLASS_PREDICATES.has(p)) {
      visit(subject, 'subject', ['classes']);
      visit(object, 'object', ['classes']);
    } else if (INDIVIDUAL_PREDICATES.has(p)) {
      const pair = p === OWL + 'sameAs' || p === OWL + 'differentFrom';
      if (pair) visit(subject, 'subject', ['individuals']);
      visit(object, 'object', ['individuals']);
    } else if (knownKinds?.size === 1 && !knownKinds.has('annotationProperties')) {
      visit(subject, 'subject', ['individuals']);
      if (knownKinds.has('objectProperties')) visit(object, 'object', ['individuals']);
      else if (object.termType !== 'Literal') {
        visit(object, 'object');
        incomplete.add('A declared data property has a nonliteral value');
      }
    } else {
      visit(subject, 'subject');
      visit(object, 'object');
    }
    if (object.termType === 'Literal')
      add(references, object.datatype, ['dataTypes'], {index, position: 'datatype', predicate: p});
  }
  return {
    incomplete: [...incomplete],
    lookup(bucket, iri) {
      const forKind = entry => !entry.kinds || entry.kinds.includes(bucket);
      return {
        declarations: (declarations.get(iri) || []).filter(forKind),
        references: (references.get(iri) || []).filter(forKind)
      };
    }
  };
}

const BOX_ROWS = {
  Class: {
    Label: 'row', Comment: 'row', Annotation: 'row', Annotations: 'row',
    SuperClasses: 'relationship', EquivalentClasses: 'relationship', DisjointClasses: 'relationship',
    ComplementClasses: 'relationship', Keys: 'relationship'
  },
  Object: {
    Label: 'row', Comment: 'row', Annotation: 'row', Annotations: 'row',
    ClassName: 'relationship', SameIndividuals: 'relationship', DifferentIndividuals: 'relationship'
  },
  AnnotationProperty: {
    Label: 'row', Comment: 'row', Annotation: 'row', Annotations: 'row',
    Domain: 'relationship', Range: 'relationship', SuperProperties: 'relationship'
  },
  DataType: {
    Label: 'row', Comment: 'row', Annotation: 'row', Annotations: 'row',
    DataTypeDefinition: 'relationship'
  },
  ObjectProperty: {
    Label: 'row', Comment: 'row', Annotation: 'row', Annotations: 'row',
    Domain: 'relationship', Range: 'relationship', SuperProperties: 'relationship',
    EquivalentProperties: 'relationship', DisjointProperties: 'relationship',
    InverseProperties: 'relationship', PropertyChains: 'relationship', Multiplicity:'relationship',
    Functional:'relationship', InverseFunctional:'relationship', Transitive:'relationship',
    Symmetric:'relationship', Asymmetric:'relationship', Reflexive:'relationship', Irreflexive:'relationship'
  },
  DataProperty: {
    Label: 'row', Comment: 'row', Annotation: 'row', Annotations: 'row',
    Domain: 'relationship', Range: 'relationship', SuperProperties: 'relationship',
    EquivalentProperties: 'relationship', DisjointProperties: 'relationship',
    IsFunctional:'relationship', Multiplicity:'relationship'
  }
};

const BOX_TEXT_DISPLAY_FLAGS = {
  SuperClasses:['showSubclasses','showSubclassesType_text'],
  EquivalentClasses:['showEquivalentClasses','showEquivalentClassesType_text'],
  DisjointClasses:['showDisjointClasses','showDisjointClassesType_text'],
  ComplementClasses:['showComplementOf'],
  SameIndividuals:['showSameIndividuals','showSameIndividualsType_text'],
  DifferentIndividuals:['showDifferentIndividuals','showDifferentIndividualsType_text']
};
const BOX_ANNOTATION_ROWS = ['Annotation','Annotations','Comment'];

function populatedCells(value) {
  if (value == null || value === '' || value === false) return false;
  if (typeof value !== 'object') return true;
  if (Array.isArray(value)) return value.some(populatedCells);
  return Object.entries(value).some(([key, cell]) =>
    !['_id', 'style', 'styleId'].includes(key) && populatedCells(cell));
}
const populatedRoot = row => [row.input, row.value, row.subCompartments].some(populatedCells);
const separatorRoot = row => /^HorizontalLine[0-9]+$/.test(row.name) &&
  row.input === ' ' && row.value === ' ' && !populatedCells(row.subCompartments);

export function boxDeletionVisible(bucket, settings = {}) {
  if (bucket === 'classes') return (settings.showClasses ?? true) === true;
  if (bucket === 'individuals') return (settings.showIndividuals ?? true) === true &&
    (settings.showIndividualsType_object ?? true) === true && !objectListEnabled(settings);
  if (bucket === 'annotationProperties') return (settings.showAnnotationPropertyDefs ?? true) === true;
  if (bucket === 'dataTypes') return (settings.showDataTypes ?? true) === true;
  if (bucket === 'objectProperties') return (settings.showObjectProperties ?? true) === true;
  return bucket === 'dataProperties' && (settings.showDataProperties ?? true) === true;
}

function boxDeletionSnapshot(graphic, ontology) {
  const rows = ontology._compartmentIndex?.[graphic?.elementId]?.all;
  if (!graphic || !Array.isArray(rows) || rows.some(row => !row.compartmentId || !row.name))
    return null;
  return {graphic, rows};
}

function verifiedBoxDeletionLine(line, boxId, ctx) {
  const elements = ctx.oldOntology._diagramElements;
  const settings = ctx.importSettings;
  const snapshot = boxDeletionSnapshot(line, ctx.oldOntology);
  const from = elements[line.startElement], to = elements[line.endElement];
  const type = line.elementTypeName;
  const propertyType = elements[boxId]?.elementTypeName;
  const reviewedAssociation = ctx.reviewBox && type==='Association' && propertyType==='Class';
  if (reviewedAssociation) {
    const iri = associationNameIri(associationSnapshotName(ctx.oldOntology,line.elementId,'Name'),ctx.oldOntology.prefixes);
    const fromIri = associationClassIri(ctx.oldOntology,line.startElement);
    const toIri = associationClassIri(ctx.oldOntology,line.endElement);
    const references = iri && ctx.boxReferenceIndex.lookup('objectProperties',iri);
    const route = iri && ownedPropertyRoute(ctx,'objectProperties',iri);
    const peer = boxDeletionSnapshot(line.startElement===boxId?to:from,ctx.oldOntology);
    if (!snapshot || !peer || !fromIri || !toIri || fromIri===toIri || !references ||
        references.declarations.length || references.references.length ||
        !route || route.associations.length!==1 || route.boxes.length || route.attrs.length ||
        settings.showClasses===false || settings.showObjectProperties===false ||
        settings.showObjectPropertiesType_graph!==true || !simpleSavedAssociation(ctx.oldOntology,line,iri) ||
        ![from,to].every(end=>end?.elementTypeName==='Class' && end.semanticKeyStatus==='unique' && !end.targetId) ||
        !Array.isArray(line.points) || line.points.length<4 || line.points.length%2 || !line.points.every(Number.isFinite))
      return null;
    const matches = boxDeletionTextMatcher(iri,ctx.oldOntology.prefixes,'ObjectProperty');
    if (Object.entries(ctx.oldOntology._compartmentIndex).some(([owner,index])=>owner!==line.elementId &&
        index.all.some(row=>matches(elements[owner],row)))) return null;
    return {...snapshot,peer,relationship:{bucket:'objectProperties',iri,field:'associationLinks',
      domainIri:fromIri,rangeIri:toIri}};
  }
  const propertyLink = ['ObjectProperty','DataProperty'].includes(propertyType) &&
    ['linePropertyClass','GeneralizationProperty'].includes(type);
  const ends = [from?.elementTypeName,to?.elementTypeName];
  const associationPeer = type==='GeneralizationProperty' && propertyType==='ObjectProperty' &&
    ends.includes('Association');
  const allowedPropertyLink = type==='GeneralizationProperty'
    ? ends.every(name=>name===propertyType) || associationPeer
    : ends[0]==='Class' && ends[1]===propertyType ||
      ends[0]===propertyType && ends[1]===(propertyType==='ObjectProperty'?'Class':'DataType');
  const kinds = propertyLink && allowedPropertyLink ? ends : {
    Generalization: ['Class', 'Class'],
    InstanceOf: ['Object', 'Class']
  }[type];
  const visible = propertyLink
    ? boxDeletionVisible(propertyType==='ObjectProperty'?'objectProperties':'dataProperties',settings)
    : type === 'Generalization'
      ? (settings.showSubclasses ?? true) === true && (settings.showSubclassesType_graph ?? true) === true
      : (settings.showClasses ?? true) === true && (settings.showIndividuals ?? true) === true &&
        (settings.showIndividualsType_object ?? true) === true &&
        (settings.showIndividualClassAssertions ?? true) === true && settings.showClassAssertionsType_graph === true;
  const annotated = snapshot?.rows.filter(row=>row.name==='Annotation') ?? [];
  const annotationOwner = Object.values(ctx.oldOntology._axiomAnnotationRows ?? {})
    .find(owner=>owner.elementId===line.elementId && !owner.ambiguous);
  const allowAnnotationRemoval = annotated.length>0 && annotated.length===annotationOwner?.annotations.length &&
    ctx.parameters.missingCompartmentRows==='delete' && ctx.parameters.missingRelationships==='delete' &&
    (type==='Generalization' ? settings.showClassAnnotations!==false :
      type==='InstanceOf' ? settings.showIndividualAnnotations!==false :
      type==='GeneralizationProperty' && settings.showObjectPropertyAnnotations!==false);
  const lineLabel = row=>ctx.reviewBox && type==='InstanceOf' && row.name==='Label' &&
    row.subCompartments==null && [row.input,row.value].every(value=>['','<<instanceOf>>'].includes(value ?? ''));
  if (!kinds || !visible || !snapshot || line.type !== 'Line' || line.semanticKeyStatus !== 'unique' ||
      !line.semanticKey || ctx.oldOntology._semanticIndex?.[line.semanticKey] !== line.elementId ||
      snapshot.rows.some(row=>populatedRoot(row) && !lineLabel(row) &&
        !(row.name==='Annotation' && allowAnnotationRemoval &&
          (!ctx.reviewBox || reviewAnnotationCells(row,ctx.oldOntology.prefixes)))) ||
      line.targetId || populatedCells(line.data) || !Array.isArray(line.points) ||
      line.points.length < 4 || line.points.length % 2 || !line.points.every(Number.isFinite) ||
      from?.elementTypeName !== kinds[0] || to?.elementTypeName !== kinds[1] ||
      [from, to].some(end => (end.type !== 'Box' &&
        !(associationPeer && end.elementTypeName==='Association' && end.type==='Line')) ||
        end.semanticKeyStatus !== 'unique') ||
      ctx.deletionAttachments.has(line.elementId)) return null;

  const [fromIri, toIri] = [from, to].map(end => {
    try { return JSON.parse(end.semanticKey)[3]; } catch { return null; }
  });
  if (!isAbsoluteIri(fromIri) || !isAbsoluteIri(toIri)) return null;
  if (propertyLink) {
    const peer = boxDeletionSnapshot(from.elementId === boxId ? to : from, ctx.oldOntology);
    if (associationPeer && (!peer || peer.rows.filter(row=>row.name==='Name').length!==1 ||
        peer.rows.some(row=>row.name==='NameInv' && populatedRoot(row)))) return null;
    // Property attachments are parts of the absent entity, not separate
    // generic relationship tasks. The server verifies their exact closure.
    return peer ? {...snapshot,peer,allowAnnotationRemoval,
      ...(type==='GeneralizationProperty' ? {relationship:{
        bucket:propertyType==='ObjectProperty'?'objectProperties':'dataProperties',
        field:'subPropertyPair',members:[fromIri,toIri]
      }} : {})} : null;
  }
  const generalization = line.elementTypeName === 'Generalization';
  const field = generalization ? 'superClasses' : 'types';
  const bucket = generalization ? 'classes' : 'individuals';
  const present = arrayOrEmpty(ctx.oldOntology[bucket]?.[fromIri]?.[field]).includes(toIri);
  if (!present) return null;
  const newOwner = ctx.newOntology[bucket]?.[fromIri];
  const ownerHasReplacement = arrayOrEmpty(newOwner?.[field]).some(iri =>
    !arrayOrEmpty(ctx.oldOntology[bucket]?.[fromIri]?.[field]).includes(iri));
  const superclassHasReplacement = generalization && boxId === from.elementId &&
    Object.entries(objectOrEmpty(ctx.newOntology.classes)).some(([iri, cls]) =>
      arrayOrEmpty(cls.superClasses).includes(toIri) &&
      !arrayOrEmpty(ctx.oldOntology.classes?.[iri]?.superClasses).includes(toIri));
  const other = from.elementId === boxId ? to : from;
  const peer = boxDeletionSnapshot(other, ctx.oldOntology);
  return peer
    ? {...snapshot, peer, allowAnnotationRemoval, needsReplacement: ownerHasReplacement || superclassHasReplacement,
      relationship: {bucket, iri: fromIri, field, value: toIri}}
    : null;
}

function isObsoleteOwnedDataAttribute(row, box, classIri, ctx, referenceIndex) {
  const {oldOntology, importSettings} = ctx;
  if ((importSettings.showDataProperties ?? true) !== true) return false;
  const cells = row.subCompartments?.Attributes?.Attributes;
  const nameIri = item => {
    const name = item?.subCompartments?.Attributes?.Attributes?.Name;
    return associationNameIri(name?.input ?? name?.value, oldOntology.prefixes);
  };
  const iri = nameIri(row);
  const property = oldOntology.dataProperties?.[iri];
  if (!iri || !property || oldOntology.objectProperties?.[iri] ||
      !arrayOrEmpty(oldOntology.classes?.[classIri]?.dataProperties).includes(iri) ||
      arrayOrEmpty(property.domain).length !== 1 || property.domain[0] !== classIri ||
      box.rows.filter(item => item.name === 'Attributes' && nameIri(item) === iri).length !== 1)
    return false;
  const references = referenceIndex.lookup('dataProperties', iri);
  if (references.declarations.length || references.references.length) return false;
  const range = arrayOrEmpty(property.range);
  const type = cells.Type?.input ?? cells.Type?.value;
  const xsd = 'http://www.w3.org/2001/XMLSchema#';
  if (range.length !== 1 || typeof type !== 'string' ||
      (associationNameIri(type, oldOntology.prefixes) !== range[0] && xsd + type !== range[0]))
    return false;

  // Complex payloads require their own review. The reader already checked
  // the row's datatype, and the server verifies the entire stored row again.
  const empty = value => value == null || value === false ||
    (typeof value === 'string' && ['', '[]'].includes(value.trim()));
  return Object.entries(cells).every(([key, cell]) => {
    if (Object.entries(objectOrEmpty(cell)).some(([field, value]) =>
      !['input', 'value', '_id', 'style', 'styleId'].includes(field) && populatedCells(value))) return false;
    if (key === 'Name' || key === 'Type') return true;
    if (key === 'IsFunctional' && cell?.input === 'false' && empty(cell?.value)) return true;
    if (['Annotation', 'SuperProperties', 'EquivalentProperties', 'DisjointProperties',
      'IsFunctional', 'Multiplicity'].includes(key))
      return empty(cell?.input) && empty(cell?.value);
    return !populatedCells(cell);
  });
}

function plannedAssociationRemoval(line, ctx, referenceIndex, changes) {
  const settings = ctx.importSettings;
  if (line.elementTypeName !== 'Association' || line.semanticKeyStatus !== 'unique' ||
      (settings.showObjectProperties ?? true) !== true || settings.showObjectPropertiesType_graph !== true)
    return false;
  const old = ctx.oldOntology;
  const snapshot = boxDeletionSnapshot(line, old);
  if (!snapshot || snapshot.rows.filter(row => row.name === 'Name').length !== 1 ||
      snapshot.rows.some(row => row.name !== 'Name' && !separatorRoot(row) && populatedRoot(row)))
    return false;
  const iri = associationNameIri(associationSnapshotName(old, line.elementId, 'Name'), old.prefixes);
  if (!iri) return false;
  const references = referenceIndex.lookup('objectProperties', iri);
  if (references.declarations.length || references.references.length) return false;
  const from = associationClassIri(old, line.startElement), to = associationClassIri(old, line.endElement);
  return changes.some(change => change.status === 'planned' && change.operation === 'remove' &&
    change.field === 'associationLinks' && change.oldValue?.propertyIri === iri &&
    change.oldValue.domainIri === from && change.oldValue.rangeIri === to);
}

function plannedClassNameReplacement(owner, index, row, classIri, ctx, changes) {
  const {oldOntology, importSettings, parameters} = ctx;
  const graphic = oldOntology._diagramElements[owner];
  if (row.name !== 'ClassName' || graphic?.elementTypeName !== 'Object' ||
      graphic.semanticKeyStatus !== 'unique' || index.byName?.ClassName?.length !== 1 ||
      populatedCells(row.subCompartments) || !boxDeletionVisible('individuals', importSettings) ||
      (importSettings.showIndividualClassAssertions ?? true) !== true ||
      ((importSettings.showClassAssertionsType_text ?? true) !== true &&
        importSettings.showClassAssertionsGraphicsKeepText !== true) ||
      parameters.missingRelationships !== 'delete' || parameters.missingCompartmentRows !== 'delete' ||
      associationNameIri(row.input, oldOntology.prefixes) !== classIri)
    return null;
  let individualIri;
  try { individualIri = JSON.parse(graphic.semanticKey)[3]; } catch { return null; }
  if (!isAbsoluteIri(individualIri)) return null;
  const tasks = changes.filter(change => change.status === 'planned' && change.bucket === 'individuals' &&
    change.iri === individualIri && change.field === 'types');
  const added = tasks.filter(change => change.operation === 'add');
  if (added.length !== 1 || !isAbsoluteIri(added[0].newValue) ||
      !tasks.some(change => change.operation === 'remove' && change.oldValue === classIri))
    return null;
  return {elementId: owner, compartmentId: row.compartmentId,
    compartmentTypeId: row.compartmentTypeId, replacementIri: added[0].newValue};
}

const DELETABLE_BOX_TYPES = Object.freeze({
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

function assessBoxDeletion(change, ctx, referenceIndex, changes) {
  const {bucket, iri} = change;
  const evidence = referenceIndex.lookup(bucket, iri);
  const decide = (status, reason, details = {}) => Object.assign(change, {
    status, reason, deletionEvidence: {...evidence, ...details}
  });
  if (evidence.declarations.length || evidence.references.length)
    return decide('kept', 'The uploaded ontology still declares or references this entity');
  if (ctx.parameters.missingElements === 'keep') return;
  if (ctx.parameters.missingElements === 'review')
    return decide('review', 'Whole-box removal requires review');
  if (!ctx.parameters.updateExistingElements)
    return decide('kept', 'updateExistingElements=false freezes existing boxes');
  if (referenceIndex.incomplete.length)
    return decide('review', referenceIndex.incomplete.join('. '));
  if (!boxDeletionVisible(bucket, ctx.importSettings))
    return decide('review', 'This box representation is hidden or requires shared-ownership review');

  const boxType = DELETABLE_BOX_TYPES[bucket];
  const {oldOntology} = ctx;
  const key = JSON.stringify(['OWLGrEd', 1, bucket === 'individuals' ? 'Individual' : boxType, iri]);
  const id = oldOntology._semanticIndex?.[key];
  const candidates = oldOntology._elementIdsBySemanticKey?.[key];
  const elements = objectOrEmpty(oldOntology._diagramElements);
  const box = boxDeletionSnapshot(elements[id], oldOntology);
  if (!box || candidates?.length !== 1 || candidates[0] !== id ||
      box.graphic.elementTypeName !== boxType || box.graphic.type !== 'Box' ||
      box.graphic.semanticKey !== key || box.graphic.semanticKeyStatus !== 'unique' ||
      !['x', 'y', 'width', 'height'].every(field => Number.isFinite(box.graphic.location?.[field])) ||
      box.graphic.location.width <= 0 || box.graphic.location.height <= 0 ||
      change.graphical.elementIds.some(otherId => otherId !== id) ||
      box.rows.filter(row => row.name === 'Name').length !== 1)
    return decide('review', 'A unique, complete named box snapshot is required');
  const [name] = box.rows.filter(row => row.name === 'Name');
  const oldPrefixes = objectOrEmpty(oldOntology.prefixes);
  const newPrefixes = objectOrEmpty(ctx.newOntology.prefixes);
  if (Object.entries(oldPrefixes).some(([prefix, base]) =>
      typeof base === 'string' && base && iri.startsWith(base) &&
      Object.hasOwn(newPrefixes, prefix) && newPrefixes[prefix] !== base))
    return decide('review', 'A prefix used by this box maps to a different namespace in the upload');
  if (associationNameIri(name.input ?? name.value, oldOntology.prefixes) !== iri ||
      populatedCells(name.subCompartments) || populatedCells(box.graphic.data) || box.graphic.targetId)
    return decide('review', 'The box Name or attached data requires ownership review');

  const context = oldOntology._deletionContext;
  if (!context?.diagramId || !context.projectId || !context.versionId || !context.diagramTypeId)
    return decide('review', 'The diagram/project/version snapshot is unavailable');

  const attachments = ctx.deletionAttachments.get(id) ?? [];
  const relatedIds = new Set([id, ...attachments.map(line => line.elementId)]);
  const propertyOwners = arrayOrEmpty(oldOntology._propertyRelationOwners);
  const relatedPropertyOwners = propertyOwners.filter(owner=>relatedIds.has(owner.elementId) &&
    (owner.ambiguous || owner.references.length));
  const ownedHierarchy = owner => owner.field==='superProperties' && owner.bucket===bucket &&
    owner.propertyIri===iri && !owner.ambiguous &&
    (owner.representation==='standalone' && owner.elementId===id ||
      owner.representation==='hierarchy' && owner.sourceId===id) &&
    owner.references.every(peer=>!propertyOwners.some(other=>other!==owner &&
      other.field===owner.field && other.bucket===bucket && other.propertyIri===iri &&
      other.references.includes(peer)));
  if (relatedPropertyOwners.some(owner=>!ownedHierarchy(owner)) ||
      relatedPropertyOwners.length && (ctx.hierarchyProjection.issues.length ||
        !propertyRelationVisible(ctx.importSettings,bucket,'superProperties')))
    return decide('review', 'A box or attachment owns property relation rows that need a verified replacement');
  if (!ctx.reviewBox && relatedPropertyOwners.some(owner=>owner.representation==='hierarchy') &&
      ctx.parameters.missingCompartmentRows!=='delete')
    return decide('kept', 'The property hierarchy is protected by missingCompartmentRows');
  const pending = arrayOrEmpty(oldOntology.unprocessedAxioms).concat(arrayOrEmpty(context.pending))
    .filter(item=>!item?.elementId || relatedIds.has(item.elementId));
  if (pending.length)
    return decide('review', 'The diagram reader reported incomplete semantics for this owner or its attachments', {
      attachmentIds:pending.filter(item=>item?.elementId && item.elementId!==id).map(item=>item.elementId),
      blockedCompartment:pending.find(item=>item?.elementId===id && item.compartment)?.compartment
    });
  if (attachments.length && ctx.parameters.missingRelationships !== 'delete')
    return decide('kept', 'An attached line is protected by missingRelationships');
  const independentLines = ctx.reviewBox ? [] : attachments.filter(line => plannedAssociationRemoval(line, ctx, referenceIndex, changes));
  const links = attachments.filter(line => !independentLines.includes(line))
    .map(line => verifiedBoxDeletionLine(line, id, ctx));
  const waitingForReplacement = links.filter(link => link?.needsReplacement);
  if (waitingForReplacement.length)
    return decide('review', 'An attached line must stay until its replacement is resolved',
      {elementId: id, pendingRelationships: waitingForReplacement.map(link => link.relationship)});
  if (links.some(link => !link))
    return decide('review', 'An attached line or its replacement requires review',
      {elementId:id,attachmentIds:attachments.filter(line=>!independentLines.includes(line))
        .filter((_line,index)=>!links[index]).map(line=>line.elementId)});

  const decorativeRoot = row => separatorRoot(row) || (boxType === 'DataType' && row.name === 'Label' &&
    row.input === '<<DataType>>' && row.value === '<<DataType>>' && !populatedCells(row.subCompartments));
  const populated = box.rows.filter(row => row.name !== 'Name' && !decorativeRoot(row) && populatedRoot(row));
  if (ctx.reviewBox) {
    const settings = ctx.importSettings;
    const annotations = populated.filter(row=>BOX_ANNOTATION_ROWS.includes(row.name));
    if (annotations.length && !reviewedAnnotationVisible({field:'annotations',bucket},settings))
      return decide('review', 'A saved annotation is hidden or its complete row could not be verified',
        {blocker:reviewImportSetting(`${boxType==='Object'?'Individuals':boxType==='Class'?'Classes':boxType+' boxes'} → Annotations`,
          'The box contains an annotation row hidden by the project import settings.')});
    const unresolvedAnnotation = annotations.find(row=>!savedReviewAnnotationRow(row,row.name,oldOntology.prefixes)?.length);
    if (unresolvedAnnotation)
      return decide('review', 'A saved annotation is hidden or its complete row could not be verified',
        {blockedCompartment:unresolvedAnnotation.name});
    const hiddenRow = populated.find(row=>BOX_TEXT_DISPLAY_FLAGS[row.name]?.some(flag=>settings[flag]===false) ||
      row.name==='ClassName' && (settings.showIndividualClassAssertions===false ||
        settings.showClassAssertionsType_text===false && settings.showClassAssertionsGraphicsKeepText!==true));
    if (hiddenRow)
      return decide('review', 'A saved relationship row is hidden by the import settings',
        {blocker:reviewImportSetting(hiddenRow.name==='ClassName'?'Individuals → Class assertions → As text':
          `Classes → ${humanField(hiddenRow.name)}`,`The saved ${hiddenRow.name} row is hidden by the project import settings.`)});
  }
  if (populated.length && ctx.parameters.missingCompartmentRows !== 'delete')
    return decide('kept', 'Owned compartment rows are protected by missingCompartmentRows');
  if (boxType==='Class' && populated.some(row=>row.name==='Keys') &&
      (ctx.importSettings.showKeys===false || arrayOrEmpty(oldOntology._classKeyOwners).some(
        owner=>owner.elementId===id && owner.ambiguous)))
    return decide('review', 'A saved key is hidden or its complete row could not be verified');
  const dataAttributes = boxType === 'Class' ? populated.filter(row => row.name === 'Attributes' &&
    isObsoleteOwnedDataAttribute(row, box, iri, ctx, referenceIndex)) : [];
  const individualDataFacts = populated.filter(row=>{
    if (!ctx.reviewBox || boxType!=='Object' || !['DataPropertyAssertion','NegativeDataPropertyAssertion'].includes(row.name) ||
        !plainIndividualFactCells(row,row.name,['Property','Value','Type'])) return false;
    const property = associationNameIri(storedClassCell(row,row.name,'Property'),oldOntology.prefixes);
    const value = storedClassCell(row,row.name,'Value');
    const datatype = factDatatypeIri(storedClassCell(row,row.name,'Type'),oldOntology.prefixes);
    const negative = row.name==='NegativeDataPropertyAssertion';
    return typeof value==='string' && individualFactReviewVisible('dataFacts',{negative},ctx.importSettings) &&
      arrayOrEmpty(oldOntology.individuals?.[iri]?.dataFacts).some(fact=>fact.p===property && fact.value===value &&
        fact.dt===datatype && (fact.negative===true)===negative);
  });
  const unsupportedRow = populated.find(row=>(!Object.hasOwn(BOX_ROWS[boxType],row.name) &&
    !dataAttributes.includes(row) && !individualDataFacts.includes(row)) ||
    /qualifiers|classifiervalues/i.test(JSON.stringify(row.subCompartments ?? {})));
  if (unsupportedRow)
    return decide('review', 'A populated compartment has unsupported or unclear ownership',
      {blockedCompartment:unsupportedRow.name});
  const hasCompartmentRelationships = populated.some(row=>BOX_ROWS[boxType][row.name]==='relationship') ||
    !!(ctx.reviewBox && (dataAttributes.length || individualDataFacts.length));
  if (hasCompartmentRelationships && ctx.parameters.missingRelationships !== 'delete')
    return decide('kept', 'A compartment relationship is protected by missingRelationships');

  const prefixes = oldPrefixes;
  const compartments = objectOrEmpty(oldOntology._compartmentIndex);
  const matchesReference = boxDeletionTextMatcher(iri, prefixes, boxType);
  const classNameReplacements = [];
  for (const [owner, index] of Object.entries(compartments)) {
    if (relatedIds.has(owner)) continue;
    for (const row of arrayOrEmpty(index.all)) {
      if (!matchesReference(elements[owner], row)) continue;
      const replacement = boxType === 'Class' &&
        plannedClassNameReplacement(owner, index, row, iri, ctx, changes);
      if (!replacement) return decide('review', 'Another diagram element contains a possible textual dependency',
        {elementId:id,dependencyElementId:owner,dependencyField:row.name});
      classNameReplacements.push(replacement);
    }
  }
  const namespaces = Object.values(elements).filter(graphic => graphic.elementTypeName === 'Namespaces')
    .map(graphic => boxDeletionSnapshot(graphic, oldOntology));
  if (namespaces.length > 1 || namespaces.includes(null))
    return decide('review', 'Namespace ownership is ambiguous');

  // Text representations elsewhere and mixed forks/groups are reviewed before
  // creating an executable unit. Exact approved incident lines are removed
  // immediately before this root box so ordinary diff operations do not race it.
  return decide('planned', 'The entity is absent and its graphical dependencies have policy approval', {
    deletion: {box, links, namespaces, prefixes, classNameReplacements,
      independentLineIds: independentLines.map(line => line.elementId),
      dataAttributeIds: dataAttributes.map(row => row.compartmentId), protectedRowIds: populated.map(row => row.compartmentId),
      hasLineRows:links.some(link=>link.rows.some(row=>
        row.name!=='Name' && !(link.graphic.elementTypeName==='InstanceOf' && row.name==='Label') &&
        (link.graphic.elementTypeName==='Association' ?
          ![row.input,row.value,row.subCompartments].every(inactivePropertyCells) : populatedRoot(row)))),
      hasCompartmentRelationships, context: {
      diagramId: context.diagramId, projectId: context.projectId,
      versionId: context.versionId, diagramTypeId: context.diagramTypeId
    }}
  });
}

function boxReviewDetails(change,ctx,unit) {
  const {bucket,iri} = change;
  const diagram = ctx.oldOntology;
  const type = DELETABLE_BOX_TYPES[bucket];
  const id = unit?.box.graphic.elementId ?? diagram._semanticIndex?.[
    JSON.stringify(['OWLGrEd',1,bucket==='individuals'?'Individual':type,iri])];
  const graphics = diagram._diagramElements ?? {};
  const graphicName = id=>{
    const graphic = graphics[id];
    if (!graphic) return null;
    const named = storedClassRows(diagram,id,'Name')[0];
    const raw = named?.input ?? named?.value;
    return associationNameIri(raw,diagram.prefixes) ?? raw ?? graphic.elementTypeName;
  };
  const displayRow = row=>{
    const notes = BOX_ANNOTATION_ROWS.includes(row.name) && savedReviewAnnotationRow(row,row.name,diagram.prefixes);
    if (notes?.length) return notes.map(annotation=>({field:row.name,annotation}));
    const attribute = row.name==='Attributes' && storedClassCell(row,'Attributes','Name');
    const value = typeof attribute==='string' && attribute ||
      (typeof row.value==='string' && row.value.trim() ? row.value : row.input);
    return {field:row.name,...(typeof value==='string' && value.trim()?{value}:{})};
  };
  const describeRows = rows=>arrayOrEmpty(rows).filter(row=>row.name!=='Name' &&
    !separatorRoot(row) && populatedRoot(row)).flatMap(displayRow);
  const links = id ? arrayOrEmpty(ctx.deletionAttachments.get(id)) : [];
  const ownRows = unit?.box.rows ?? diagram._compartmentIndex?.[id]?.all;
  const lines = links.map(line=>{
    const rows = diagram._compartmentIndex?.[line.elementId]?.all;
    const label = arrayOrEmpty(rows).find(row=>row.name==='Name');
    return {type:line.elementTypeName,from:graphicName(line.startElement),to:graphicName(line.endElement ?? line.targetId),
      label:label?.input ?? label?.value,rows:describeRows(rows)};
  });
  const evidence = change.deletionEvidence;
  const referenced = evidence?.references.length || evidence?.declarations.length;
  const candidateReason = referenced ? 'The upload still declares or references this entity.' :
    'The entity is missing from the uploaded ontology.';
  const dependency = evidence?.dependencyElementId && graphicName(evidence.dependencyElementId);
  return {iri,type,bucket,candidateReason,lines,rows:describeRows(ownRows),
    ...(dependency ? {dependency} : {})};
}

function planBoxDeletions(result, ctx) {
  const candidates = result.changes.filter(change => change.category === 'entity' && change.operation === 'remove');
  if (!candidates.length) return;
  const index = buildReferenceIndex(ctx.semanticOntology);
  const {parameters} = ctx;
  result.metadata.deletionReferenceCoverage = index.incomplete.length ? 'incomplete' : 'complete';
  if (index.incomplete.length && parameters.missingElements === 'delete')
    ctx.note('INCOMPLETE_DELETION_REFERENCE_INDEX', index.incomplete.join('. '));
  ctx.deletionAttachments = new Map();
  if (parameters.missingElements!=='keep') {
    for (const graphic of Object.values(objectOrEmpty(ctx.oldOntology._diagramElements))) {
      for (const id of new Set([graphic.startElement,graphic.endElement,graphic.targetId].filter(Boolean))) {
        if (!ctx.deletionAttachments.has(id)) ctx.deletionAttachments.set(id,[]);
        ctx.deletionAttachments.get(id).push(graphic);
      }
    }
  }
  const {missingElements,missingRelationships,missingCompartmentRows} = parameters;
  const considerReview = missingElements!=='keep' && parameters.updateExistingElements &&
    [missingElements,missingRelationships,missingCompartmentRows].includes('review');
  const reviewPolicy = {...parameters,missingElements:'delete',
    missingRelationships:missingRelationships==='review'?'delete':missingRelationships,
    missingCompartmentRows:missingCompartmentRows==='review'?'delete':missingCompartmentRows};
  for (const change of candidates) {
    if (!considerReview) {
      assessBoxDeletion(change,ctx,index,result.changes);
      continue;
    }
    const {bucket,iri} = change;
    if (propertyBuckets[bucket] && !standaloneOwned(ctx,bucket,iri)) {
      assessBoxDeletion(change,ctx,index,result.changes);
      continue;
    }
    assessBoxDeletion(change,{...ctx,parameters:reviewPolicy,reviewBox:true,boxReferenceIndex:index},index,result.changes);
    const evidence = change.deletionEvidence;
    const unit = evidence?.deletion;
    const boxReview = boxReviewDetails(change,ctx,unit);
    if (evidence?.declarations.length || evidence?.references.length) {
      change.boxReview = boxReview;
      continue;
    }
    const needsReview = missingElements==='review' ||
      missingRelationships==='review' && (boxReview.lines.length>0 ||
        (unit ? unit.hasCompartmentRelationships :
          boxReview.rows.some(row=>BOX_ROWS[boxReview.type]?.[row.field]==='relationship' ||
            ['Attributes','DataPropertyAssertion','NegativeDataPropertyAssertion'].includes(row.field)))) ||
      missingCompartmentRows==='review' && (unit ? unit.protectedRowIds.length>0 || unit.hasLineRows :
        boxReview.rows.length>0 || boxReview.lines.some(line=>line.rows.length));
    if (!needsReview) {
      // The Review settings do not govern any dependency of this candidate.
      assessBoxDeletion(change,ctx,index,result.changes);
      continue;
    }
    const safe = unit && !unit.independentLineIds.length && !unit.classNameReplacements.length &&
      (!unit.hasLineRows || missingCompartmentRows!=='keep');
    change.boxReview = boxReview;
    change.status = 'review';
    change.requestedPolicy = 'review';
    change.reason = safe ? 'Decide whether to remove the obsolete box and its listed dependencies' :
      unit ? 'The removal would change a dependency that requires a separate decision' : change.reason;
    if (safe) change.reviewDelete = {box:true};
    // Keep the property Review details for existing consumers.
    if (propertyBuckets[bucket]) {
      change.propertyReview = {iri,representation:propertyBuckets[bucket]+' box',field:'Property box',
        before:[iri,...boxReview.rows.filter(row=>['Domain','Range'].includes(row.field)).map(row=>row.value).filter(Boolean),
          ...boxReview.lines.map(line=>line.from===iri?line.to:line.from).filter(Boolean)],
        after:[],annotations:boxReview.rows.flatMap(row=>row.annotation?[row.annotation]:[])};
      if (safe) change.reviewDelete.propertyBox = true;
    }
  }
  const pending = candidates.flatMap(candidate => candidate.deletionEvidence?.pendingRelationships ?? []);
  for (const change of result.changes) {
    if (change.operation === 'remove' && change.status === 'planned' &&
        pending.some(relation => relation.bucket === change.bucket && relation.iri === change.iri &&
          relation.field === change.field && relation.value === change.oldValue)) {
      change.status = 'review';
      change.reason = 'This relationship is needed until the replacement for a box deletion is resolved';
    }
  }
}

function combineReviewedBoxDependencies(result) {
  const links = result.changes.filter(change=>change.reviewDelete?.box)
    .flatMap(change=>change.deletionEvidence.deletion.links);
  if (!links.length) return;
  const ids = new Set(links.map(link=>link.graphic.elementId));
  result.changes = result.changes.filter(change=>{
    if (change.operation!=='remove' || change.category==='entity') return true;
    const choice = change.reviewDelete;
    if (ids.has(choice?.lineId) || ids.has(choice?.property?.elementId)) return false;
    if (choice?.classAxiom?.lines?.length && !choice.classAxiom.rows.length &&
        choice.classAxiom.lines.every(id=>ids.has(id))) return false;
    if (change.field==='axiomAnnotation' && ids.has(change.oldValue?.target?.elementId)) return false;
    return !links.some(({relationship})=>{
      if (!relationship || relationship.bucket!==change.bucket || relationship.field!==change.field) return false;
      const value = change.oldValue;
      if (change.field==='subPropertyPair')
        return same(relationship.members,value?.subPropertyPair);
      if (change.field==='associationLinks') return value?.propertyIri===relationship.iri &&
        value.domainIri===relationship.domainIri && value.rangeIri===relationship.rangeIri;
      return change.iri===relationship.iri && value===relationship.value;
    });
  });
}

const propertyBuckets = {objectProperties:'ObjectProperty', dataProperties:'DataProperty'};
const propertyRouteKey = (bucket, iri) => JSON.stringify([bucket,iri]);


function physicalPropertyRoutes(ctx) {
  const old = ctx.oldOntology;
  const elements = Object.values(objectOrEmpty(old._diagramElements));
  const physicalAttributes = new Map();
  for (const g of elements) {
    if (g.elementTypeName !== 'Class' || g.semanticKeyStatus !== 'unique') continue;
    const classIri = associationClassIri(old,g.elementId);
    if (!classIri) continue;
    const rows = old._compartmentIndex?.[g.elementId];
    for (const id of arrayOrEmpty(rows?.byName?.Attributes)) {
      const row = rows.byId?.[id];
      const cells = row?.subCompartments?.Attributes?.Attributes;
      const iri = associationNameIri(cells?.Name?.input ?? cells?.Name?.value,old.prefixes);
      if (!iri) continue;
      if (!physicalAttributes.has(iri)) physicalAttributes.set(iri,[]);
      physicalAttributes.get(iri).push({classIri,elementId:g.elementId,compartmentId:id});
    }
  }
  const routes = new Map();
  for (const [bucket,type] of Object.entries(propertyBuckets)) {
    for (const [iri,entity] of Object.entries(objectOrEmpty(old[bucket]))) {
      const key = JSON.stringify(['OWLGrEd',1,type,iri]);
      const found = arrayOrEmpty(old._elementIdsBySemanticKey?.[key]);
      const graphics = arrayOrEmpty(entity._graphics);
      const boxes = uniqueSorted([...found,...graphics.filter(g=>g.elementTypeName===type).map(g=>g.elementId)]);
      const associations = bucket==='objectProperties' ? graphics.filter(g=>g.elementTypeName==='Association') : [];
      const attrs = physicalAttributes.get(iri) || [];
      if (boxes.length || associations.length || attrs.length)
        routes.set(propertyRouteKey(bucket,iri),{boxes,associations,attrs});
    }
  }
  return routes;
}
function ownedPropertyRoute(ctx,bucket,iri) {
  return ctx.propertyRoutes?.get(propertyRouteKey(bucket,iri));
}
function standaloneOwned(ctx,bucket,iri) {
  return !!ownedPropertyRoute(ctx,bucket,iri)?.boxes.length;
}
function propertyMigrating(ctx,bucket,iri) {
  return ctx.propertyMigrations?.has(propertyRouteKey(bucket,iri));
}

function indexPropertyRelationRows(ontology,field) {
  const owners = arrayOrEmpty(ontology._propertyRelationOwners).filter(owner=>owner.field===field);
  const byProperty = new Map(), before = new Map();
  const pairKey = field==='superProperties' ? subPropertyPairKey : propertyPairKey;
  for (const owner of owners) {
    const key = propertyRouteKey(owner.bucket,owner.propertyIri);
    if (!byProperty.has(key)) byProperty.set(key,[]);
    byProperty.get(key).push(owner);
    for (const peer of owner.references) {
      const pair = pairKey(owner.bucket,owner.propertyIri,peer);
      if (!before.has(pair)) before.set(pair,[]);
      before.get(pair).push(owner);
    }
  }
  // External callers may supply a semantic snapshot without physical rows.
  for (const bucket of Object.keys(propertyBuckets)) {
    const pairs = field==='superProperties'
      ? Object.entries(objectOrEmpty(ontology[bucket])).flatMap(([sub,prop])=>
        arrayOrEmpty(prop.superProperties).map(sup=>[sub,sup]))
      : collectSymmetric(ontology,bucket,field).values();
    for (const [a,b] of pairs) {
      if (a===b || ![a,b].every(isAbsoluteIri)) continue;
      const key = pairKey(bucket,a,b);
      if (!before.has(key)) before.set(key,[]);
    }
  }
  return {owners,byProperty,before};
}

function propertyRelationVisible(settings,bucket,field) {
  const family = bucket==='dataProperties' ? 'Data' : 'Object';
  const relationship = field==='superProperties' ? 'Sub' : field==='equivalentProperties' ? 'Equivalent' : 'Disjoint';
  return settings['show'+family+'Properties']!==false &&
    settings[`show${family}Properties${relationship}${family}Properties`]!==false;
}

function comparePropertyEquivalence(index,projection,source) {
  const keptBefore = new Set(), keptAfter = new Set(), blockedProperties = new Set();
  const reviews = [], removals = [];
  const annotations = annotatedNamedPairs(source,OWL+'equivalentProperty');
  const singleGraph = annotationDatasetIsSingleGraph(source);
  for (const bucket of Object.keys(propertyBuckets)) {
    const old = new Map(), incoming = new Map();
    for (const key of index.before.keys()) {
      const [kind,...pair] = JSON.parse(key);
      if (kind===bucket) old.set(key,pair);
    }
    for (const [key,pair] of projection.pairs) {
      if (pair.bucket===bucket) incoming.set(key,pair.members);
    }
    const before = connectedPairComponents(old), after = connectedPairComponents(incoming);
    const combined = connectedPairComponents(new Map([...old,...incoming]));
    const components = new Map(combined.components.map(members=>[members,{oldKeys:[],newKeys:[]}]));
    for (const [key,[a]] of old) components.get(combined.membership.get(a)).oldKeys.push(key);
    for (const [key,[a]] of incoming) components.get(combined.membership.get(a)).newKeys.push(key);
    const annotatedMembers = new Set(annotations.filter(([a,b])=>incoming.has(propertyPairKey(bucket,a,b)))
      .map(([a])=>combined.membership.get(a)));
    for (const [members,{oldKeys,newKeys}] of components) {
      if (!newKeys.length) {
        removals.push({bucket,members,oldKeys});
        continue;
      }
      const unchanged = before.membership.get(members[0])?.length===members.length &&
        after.membership.get(members[0])?.length===members.length;
      const hasAnnotation = annotatedMembers.has(members);
      const reason = oldKeys.length && !unchanged ? 'Changing an existing property equivalence component requires Review' :
        hasAnnotation ? 'The equivalent property axiom Annotation has no exact graphical owner' :
        !oldKeys.length && !singleGraph ? 'Property equivalence across multiple uploaded RDF graphs needs Review' : null;
      if (unchanged || reason) {
        oldKeys.forEach(key=>keptBefore.add(key));
        newKeys.forEach(key=>keptAfter.add(key));
        members.forEach(iri=>blockedProperties.add(propertyRouteKey(bucket,iri)));
      }
      if (reason) reviews.push({bucket,members,reason,
        withheldPairs:newKeys.map(key=>incoming.get(key)).filter(([a,b])=>
          !before.membership.has(a) || before.membership.get(a)!==before.membership.get(b))});
    }
  }
  return {keptBefore,keptAfter,blockedProperties,reviews,removals,singleGraph};
}

function reviewPropertyEquivalence(ctx,{bucket,members,reason,withheldPairs=[]}) {
  if (!propertyRelationVisible(ctx.importSettings,bucket,'equivalentProperties')) return;
  const entry = ctx.add({operation:'update',category:'group',bucket,field:'equivalentPropertyComponent',
    title:'Review property equivalence: '+members.map(iri=>namedEntity(iri,ctx.newOntology,ctx.oldOntology)).join(', '),
    newValue:{members,withheldPairs},uncertain:reason});
  if (members.length>=3) entry.groupReview = {members,annotations:[],representation:'Equivalent property rows'};
}

const reviewedPropertyRoots = {
  superProperties:['SuperProperties','SuperProperty'],
  equivalentProperties:['EquivalentProperties','EquivalentProperty'],
  disjointProperties:['DisjointProperties','DisjointProperty']
};

export function savedPropertyGroupRows(diagram,bucket,field,pairs,index = indexPropertyRelationRows(diagram,field)) {
  const names = reviewedPropertyRoots[field];
  if (!names) return null;
  const [base,cell] = names;
  const targets = new Map();
  for (const [a,b] of pairs) {
    const key = field==='superProperties' ? subPropertyPairKey(bucket,a,b) : propertyPairKey(bucket,a,b);
    const owners = index.before.get(key);
    if (!owners?.length || owners.some(owner=>owner.ambiguous || owner.fieldPresent===false)) return null;
    for (const owner of owners) {
      if (owner.representation==='hierarchy') return null;
      const peer = owner.propertyIri===a ? b : a;
      const isAttribute = owner.representation==='attribute';
      const root = isAttribute ? 'Attributes' : base+(owner.role==='NameInv'?'Inv':'');
      const graphic = diagram._diagramElements?.[owner.elementId];
      const index = diagram._compartmentIndex?.[owner.elementId];
      if (!graphic || graphic.semanticKeyStatus!=='unique' || graphic.targetId || !index) return null;
      const candidates = isAttribute ? [index.byId?.[owner.compartmentId]] :
        storedClassRows(diagram,owner.elementId,root).filter(row=>
          savedClassOperand(storedClassCell(row,root,cell),diagram)?.[1]===peer);
      const [row] = candidates;
      if (candidates.length!==1 || !row?.compartmentId || row.name!==root) return null;
      const wrapper = row.subCompartments?.[root];
      const cells = wrapper?.[root];
      const node = cells?.[isAttribute?base:cell];
      if (!isRecord(node) || Object.entries(node).some(([key,value])=>!['input','value'].includes(key) ||
          value!=null && typeof value!=='string' && !(isAttribute && Array.isArray(value)))) return null;
      if (isAttribute) {
        const items = [node.input,node.value].flatMap(value=>{
          try {
            const parsed = Array.isArray(value) ? value : JSON.parse(value);
            return Array.isArray(parsed)?[parsed]:[];
          } catch { return []; }
        });
        const selected = items[0]?.filter(item=>associationNameIri(
          typeof item==='string'?item:item?.value ?? item?.input,diagram.prefixes)===peer);
        if (selected?.length!==1 || (isRecord(selected[0]) &&
            Object.keys(selected[0]).some(key=>!['input','name','value'].includes(key)))) return null;
      } else if (Object.keys(row.subCompartments).length!==1 || Object.keys(wrapper).length!==1 ||
          Object.keys(cells).length!==1) return null;
      const previous = targets.get(row.compartmentId);
      if (previous && (!isAttribute || previous.peers.includes(peer))) return null;
      if (previous) previous.peers.push(peer);
      else targets.set(row.compartmentId,{id:row.compartmentId,elementId:owner.elementId,root,
        peers:[peer],type:graphic.elementTypeName,propertyIri:owner.propertyIri});
    }
  }
  return [...targets.values()].map(item=>({...item,peers:item.peers.sort()})).sort((a,b)=>a.id.localeCompare(b.id));
}

function planPropertyGroupReviews(ctx,field,index,projection,topology,eligible,uncertainSource) {
  const {parameters,oldOntology,newOntology,importSettings} = ctx;
  const claimed = new Set();
  if (!parameters.updateExistingElements || ![parameters.missingRelationships,parameters.missingCompartmentRows].includes('review') ||
      [parameters.missingRelationships,parameters.missingCompartmentRows].includes('keep')) return claimed;
  const equivalent = field==='equivalentProperties';
  const candidates = [];
  if (equivalent) {
    for (const {bucket,members,oldKeys} of topology.removals)
      if (members.length>=3) candidates.push({bucket,members,keys:oldKeys});
  } else for (const bucket of Object.keys(propertyBuckets)) {
    const pairs = [...index.before.keys()].map(key=>JSON.parse(key)).filter(([kind])=>kind===bucket)
      .map(([,a,b])=>JSON.stringify([a,b]));
    for (const members of maximalNamedPairCliques(pairs)) {
      if (members.length>=3) candidates.push({bucket,members,
        keys:disjointMemberPairs(members).map(key=>JSON.stringify([bucket,...JSON.parse(key)]))});
    }
  }
  const occurrences = new Map();
  for (const {keys} of candidates)
    for (const key of keys) occurrences.set(key,1+(occurrences.get(key) ?? 0));
  const source = arrayOrEmpty(newOntology.sourceRdfQuads);
  for (const {bucket,members,keys} of candidates) {
    if (!propertyRelationVisible(importSettings,bucket,field)) continue;
    const missing = keys.filter(key=>!projection.pairs.has(key));
    if (!missing.length) continue;
    missing.forEach(key=>claimed.add(key));
    const pairs = keys.map(key=>JSON.parse(key).slice(1));
    const unit = missing.length===keys.length && keys.every(eligible) ?
      savedPropertyGroupRows(oldOntology,bucket,field,pairs,index) : null;
    const overlaps = keys.some(key=>occurrences.get(key)>1);
    const safe = !!unit && !overlaps && !uncertainSource && !arrayOrEmpty(newOntology.unprocessedAxioms).length &&
      annotationDatasetIsSingleGraph(source) && members.every(iri=>newOntology[bucket]?.[iri]);
    const reason = missing.length!==keys.length ? 'Some property pairs remain in the upload' : overlaps ?
      'Another saved property group shares these pairs' : safe ?
      'Decide whether to remove all saved rows for this property group' :
      'The uploaded axioms or all saved property rows could not be verified';
    const representation = equivalent ? 'Equivalent property rows' : 'Disjoint property rows';
    const entry = ctx.add({operation:'remove',category:'group',bucket,field:'propertyGroup',
      title:`Remove ${equivalent?'equivalent':'disjoint'} property group: ${members.map(iri=>
        namedEntity(iri,newOntology,oldOntology)).join(', ')}`,oldValue:members,uncertain:reason});
    entry.groupReview = {members,annotations:[],representation};
    if (safe) entry.reviewDelete = {propertyGroup:{bucket,field,pairs,unit}};
  }
  return claimed;
}

function diffPropertyPairs(ctx,field,projection,index,topology) {
  const {oldOntology,newOntology,importSettings:settings,parameters} = ctx;
  const {owners,byProperty,before} = index;
  const hierarchy = field==='superProperties';
  const equivalent = field==='equivalentProperties';
  const marker = hierarchy ? 'subPropertyPair' : equivalent ? 'equivalentPair' : 'disjointPair';
  const reviewField = hierarchy ? 'subPropertyPair' : equivalent ? 'equivalentPropertyPair' : 'disjointPropertyPair';
  const relationship = hierarchy ? 'subproperty' : equivalent ? 'equivalent property pair' : 'disjoint property pair';
  const standalone = owner=>owner.representation==='standalone' || owner.representation==='hierarchy';
  const boxId = owner=>owner.sourceId ?? owner.elementId;
  const current = new Map();
  for (const owner of owners.filter(standalone)) {
    const id = boxId(owner);
    if (!current.has(id)) current.set(id,new Set());
    for (const peer of owner.references) current.get(id).add(peer);
  }
  const settingVisible = bucket=>propertyRelationVisible(settings,bucket,field);
  const visible = owner => settingVisible(owner.bucket) && (
    standalone(owner) || settings.showClasses!==false &&
    (owner.bucket==='dataProperties' ||
      (owner.representation==='association' ? settings.showObjectPropertiesType_graph===true :
        settings.showObjectPropertiesType_text===true)));
  const verified = new Map();
  const canWrite = owner => {
    if (verified.has(owner)) return verified.get(owner);
    const {bucket,propertyIri,representation,classIri,elementId} = owner;
    const graphic = oldOntology._diagramElements?.[elementId];
    const property = newOntology[bucket]?.[propertyIri];
    const candidates = byProperty.get(propertyRouteKey(bucket,propertyIri)) ?? [];
    const duplicates = candidates.filter(other=>other.representation===representation &&
      (representation==='association' ? other.domainIri===owner.domainIri && other.rangeIri===owner.rangeIri :
        representation==='hierarchy' ? other.targetId===owner.targetId : other.classIri===classIri));
    let exact = !owner.ambiguous && owner.fieldPresent!==false && graphic?.semanticKeyStatus==='unique' &&
      !!property && duplicates.length===1;
    if (exact && representation==='attribute') {
      exact = !!newOntology.classes?.[classIri]?.[bucket]?.includes(propertyIri) &&
        (!arrayOrEmpty(property.domain).length || property.domain.includes(classIri)) &&
        !standaloneOwned(ctx,bucket,propertyIri) &&
        !owners.some(other=>other.representation==='attribute' && other.propertyIri===propertyIri &&
          other.elementId===elementId && other.bucket!==bucket);
    } else if (exact && representation==='association') {
      const {appearances,issue} = collectAssociationAppearances(newOntology,propertyIri);
      exact = !issue && !standaloneOwned(ctx,bucket,propertyIri) &&
        appearances.some(item=>item.domainIri===owner.domainIri && item.rangeIri===owner.rangeIri);
    } else if (exact && representation==='hierarchy') {
      const route = ownedPropertyRoute(ctx,bucket,propertyIri);
      const peer = ownedPropertyRoute(ctx,bucket,owner.references[0]);
      exact = route?.boxes.length===1 && route.boxes[0]===owner.sourceId &&
        !route.attrs.length && !route.associations.length &&
        peer?.boxes.length===1 && peer.boxes[0]===owner.targetId &&
        graphic.startElement===owner.sourceId && graphic.endElement===owner.targetId;
    } else if (exact) {
      exact = candidates.filter(other=>other.representation!=='hierarchy').length===1;
    }
    verified.set(owner,exact);
    return exact;
  };
  const futureOwner = (bucket,iri) => {
    if (!parameters.addNewElements || parameters.newElementPlacement==='none' ||
        settings.showClasses===false || !settingVisible(bucket)) return false;
    const property = newOntology[bucket]?.[iri];
    if (!property || hierarchy && standaloneOwned(ctx,bucket,iri)) return false;
    if (bucket==='objectProperties' && settings.showObjectPropertiesType_graph===true &&
        !ownedPropertyRoute(ctx,bucket,iri)?.attrs.length &&
        collectAssociationAppearances(newOntology,iri).appearances.some(a=>
          !collectAssociationAppearances(oldOntology,iri,{existing:true}).appearances.some(b=>
            associationAppearanceKey(a)===associationAppearanceKey(b)))) return true;
    return (bucket==='dataProperties' || settings.showObjectPropertiesType_text===true) &&
      Object.entries(objectOrEmpty(newOntology.classes)).some(([classIri,cls])=>
        arrayOrEmpty(cls[bucket]).includes(iri) && !arrayOrEmpty(oldOntology.classes?.[classIri]?.[bucket]).includes(iri) &&
        (!arrayOrEmpty(property.domain).length || property.domain.includes(classIri)));
  };
  const title = (operation,members)=>`${operation==='add' ? 'Add' : 'Remove'} ${relationship}: `+
    members.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(hierarchy ? ' → ' : ' ↔ ');
  const review = (operation,bucket,members,reason)=>ctx.add({
    operation,category:'compartment',bucket,field:reviewField,title:title(operation,members),
    uncertain:reason,...(operation==='add' ? {newValue:{[marker]:members}} : {oldValue:{[marker]:members}})
  });
  const write = (operation,owner,members) => {
    if (hierarchy && operation==='remove' && propertyReviewRequested(parameters)) {
      const graph = owner.representation==='hierarchy';
      const root = owner.representation==='association' ? 'Association ('+owner.role+')' :
        owner.representation==='attribute'?'Class Attribute':graph?'GeneralizationProperty':propertyBuckets[owner.bucket]+' box';
      const diagram = ctx.oldOntology;
      const rows = diagram._compartmentIndex?.[owner.elementId]?.all?.map(row=>
        row.name==='Annotation'?reviewAnnotationCells(row,diagram.prefixes):null);
      const notes = graph && rows ? rows.flatMap(items=>items ?? []) : [];
      const unit = graph ? {kind:'hierarchyLink',elementId:owner.elementId,members} :
        {kind:'hierarchyRows',pairs:[members],unit:savedPropertyGroupRows(diagram,owner.bucket,field,[members],index),relationField:field};
      const eligible = graph ? !!rows && !rows.includes(null) && (!notes.length || owner.bucket==='objectProperties' &&
        settings.showObjectPropertyAnnotations!==false) && !Object.values(diagram._diagramElements ?? {}).some(item=>
          [item.startElement,item.endElement,item.targetId].includes(owner.elementId)) : !!unit.unit;
      const entry = ctx.add({operation:'remove',category:'compartment',bucket:owner.bucket,
        field:reviewField,title:title(operation,members),oldValue:{[marker]:members}});
      return markPropertyReview(entry,{iri:members[0],representation:root,field:'Superproperty',
        before:[members[1]],after:[],owner:owner.classIri,annotations:notes},
        eligible && completeReviewSource(newOntology) ?
          {...unit,action:'remove',iri:members[0],bucket:owner.bucket}:null,
        eligible && completeReviewSource(newOntology) ? null : 'The saved hierarchy link or relation row could not be verified');
    }
    const peer = hierarchy ? members[1] : members.find(iri=>iri!==owner.propertyIri);
    if (standalone(owner)) {
      const value = {[marker]:members};
      const policy = decidePolicy({operation,...(operation==='add' ? {newValue:value} : {oldValue:value})},parameters);
      if (policy.status==='planned') {
        if (operation==='add') current.get(boxId(owner)).add(peer);
        else current.get(boxId(owner)).delete(peer);
      } else {
        ctx.add({operation,category:'compartment',bucket:owner.bucket,field:reviewField,
          title:title(operation,members),...(operation==='add' ? {newValue:value} : {oldValue:value})});
      }
      return;
    }
    const attr = owner.representation==='attribute';
    const value = attr ? {attributeIri:owner.propertyIri,kind:owner.bucket==='dataProperties'?'data':'object',
      subfield:field,item:peer,ownerCompartmentId:owner.compartmentId} :
      {propertyIri:owner.propertyIri,domainIri:owner.domainIri,rangeIri:owner.rangeIri,
        relationField:field,referencedPropertyIri:peer,ownerRole:owner.role};
    Object.assign(value,{ownerElementId:owner.elementId,[marker]:members});
    ctx.add({operation,category:'compartment',bucket:attr?'classes':owner.bucket,
      iri:attr?owner.classIri:owner.propertyIri,field:attr?'attributeItems':'associationPropertyRelation',
      title:title(operation,members),...(operation==='add' ? {newValue:value} : {oldValue:value})});
  };
  const incoming = projection.pairs;
  const uncertainSource = projection.issues.length || arrayOrEmpty(newOntology.sourceRdfQuads)
    .some(q=>q.predicate?.value===OWL+'imports');
  const eligible = key=>{
    const stored = before.get(key);
    return stored?.length && stored.every(owner=>visible(owner) && canWrite(owner));
  };
  const reviewedGroups = hierarchy ? new Set() :
    planPropertyGroupReviews(ctx,field,index,projection,topology,eligible,uncertainSource);
  if (topology) {
    for (const change of topology.reviews) reviewPropertyEquivalence(ctx,change);
    for (const {bucket,members,oldKeys} of topology.removals) {
      if (!settingVisible(bucket) || oldKeys.some(key=>reviewedGroups.has(key))) continue;
      if (!oldKeys.every(eligible) || uncertainSource || !topology.singleGraph ||
          members.some(iri=>!newOntology[bucket]?.[iri])) {
        oldKeys.forEach(key=>topology.keptBefore.add(key));
        reviewPropertyEquivalence(ctx,{bucket,members,
          reason:uncertainSource || !topology.singleGraph ? 'The upload may omit a property equivalence axiom' :
            'Removing the component requires a verified visible row for every stored equivalent property pair'});
      }
    }
  }
  for (const [key,stored] of before) {
    if (incoming.has(key) || topology?.keptBefore.has(key) || reviewedGroups.has(key)) continue;
    const [bucket,...members] = JSON.parse(key);
    if (!settingVisible(bucket)) continue;
    // Obsolete standalone children are assessed with their owned hierarchy
    // by whole-box deletion. An independent row Review would conflict with it.
    if (hierarchy && parameters.missingElements==='delete' && !newOntology[bucket]?.[members[0]] &&
        stored.length===1 && standalone(stored[0]) &&
        ownedPropertyRoute(ctx,bucket,members[0])?.boxes.includes(boxId(stored[0]))) continue;
    if (uncertainSource || !stored.length || (hierarchy && stored.length!==1) || !stored.every(canWrite)) {
      review('remove',bucket,members,uncertainSource ? `The upload may omit a ${relationship} axiom` :
        `The existing ${relationship} has missing, changing, or ambiguous row ownership`);
    } else if (stored.every(visible)) stored.forEach(owner=>write('remove',owner,members));
  }
  for (const [key,{bucket,members}] of incoming) {
    if (before.has(key) || topology?.keptAfter.has(key) || !settingVisible(bucket)) continue;
    const subjects = hierarchy ? members.slice(0,1) : members;
    const options = subjects.map(iri=>(byProperty.get(propertyRouteKey(bucket,iri)) ?? [])
      .filter(owner=>owner.representation!=='hierarchy' && visible(owner)));
    const owner = options.find(choices=>choices.length===1 && canWrite(choices[0]))?.[0];
    if (owner) write('add',owner,members);
    else if ((hierarchy && options.some(choices=>choices.length)) || !subjects.some(iri=>futureOwner(bucket,iri)))
      review('add',bucket,members,`A unique visible Association end, Attribute, or property box is required for this ${relationship}`);
  }
  return current;
}

function standalonePropertyState(bucket,iri,entity,ontology) {
  const relation = field => bucket==='objectProperties'
    ? effectiveAssociationPropertyRelations(ontology,iri,field)
    : uniqueSorted([...arrayOrEmpty(entity[field]),...(
      field==='superProperties' ? [] : Object.entries(objectOrEmpty(ontology[bucket]))
        .filter(([,p])=>arrayOrEmpty(p[field]).includes(iri)).map(([other])=>other))]);
  const canonicalRangeExpression = entity.rangeExpression
    ? canonicalDataRange(entity.rangeExpression,ontology.prefixes) : null;
  return {
    domain:uniqueSorted(arrayOrEmpty(entity.domain)), range:uniqueSorted(arrayOrEmpty(entity.range)),
    domainExpressions:uniqueSorted(arrayOrEmpty(entity.domainExpressions)),
    rangeExpressions:uniqueSorted(arrayOrEmpty(entity.rangeExpressions)),
    rangeExpression:canonicalRangeExpression || entity.rangeExpression || '',
    canonicalRangeExpression,
    rangeExpressionIssue:entity.rangeExpressionIssue===true,
    superProperties:relation('superProperties'), equivalentProperties:relation('equivalentProperties'),
    disjointProperties:relation('disjointProperties'),
    inverseOf:uniqueSorted(arrayOrEmpty(entity.inverseOf)),
    annotations:effectiveAnnotations(entity).sort((a,b)=>
      rowFingerprint(a,'annotations').localeCompare(rowFingerprint(b,'annotations'))),
    multiplicity:String(entity.multiplicity ?? ''),
    characteristics:Object.fromEntries(Object.entries(objectOrEmpty(entity.characteristics)).filter(([,v])=>v===true)),
    qualifiers:arrayOrEmpty(entity.Qualifiers)
  };
}

function simplePropertyMigration(state) {
  return state.domain.length===1 && state.range.length===1 &&
    [...state.domain,...state.range].every(isAbsoluteIri) && !state.domainExpressions.length &&
    !state.rangeExpressions.length && !state.rangeExpression && !state.rangeExpressionIssue &&
    !state.superProperties.length && !state.equivalentProperties.length && !state.disjointProperties.length &&
    !state.inverseOf.length && !state.annotations.length &&
    !state.qualifiers.length && !state.multiplicity && !Object.keys(state.characteristics).length;
}

const propertyReviewRequested = parameters => parameters.updateExistingElements &&
  [parameters.missingRelationships,parameters.missingCompartmentRows].includes('review') &&
  ![parameters.missingRelationships,parameters.missingCompartmentRows].includes('keep');

function propertyReviewAbsent(ctx,iri,bucket) {
  const index = ctx.propertyReviewReferenceIndex ??= buildReferenceIndex(ctx.semanticOntology);
  const evidence = index.lookup(bucket,iri);
  return !index.incomplete.length && !evidence.declarations.length && !evidence.references.length;
}

const KEEP_REVIEW_CHECKS = {
  duplicate:'Compare the saved copies in the diagram and verify which ones represent this axiom.',
  text:'Compare the listed compartment with the graphical representation before editing either copy.',
  label:'Open the line’s Label compartment and verify the saved label.',
  attachment:'Open the listed line and inspect what the attached element represents.',
  source:'Check the original upload and any referenced ontology before trying the removal again.',
  owner:'Open the affected diagram element and compare its saved rows and connections with the axiom.',
  replacement:'Review the existing representation and its proposed replacement together.',
  unsupported:'Use the source axiom and saved diagram to decide whether a manual edit is appropriate.'
};

function keepReviewBlocker(kind,detail,check=KEEP_REVIEW_CHECKS[kind]) {
  return {kind,detail,check};
}

function reviewImportSetting(label,detail) {
  return keepReviewBlocker('importSetting',detail ?? `The import setting ${label} hides this representation.`,
    `Check ${label} in the project import settings.`);
}

function reviewSyncSetting(label) {
  return keepReviewBlocker('syncSetting',`The sync setting ${label} protects part of this change.`,
    `Check ${label} in the Synchronize ontology form.`);
}

function reviewSourceBlocker(ontology,{requireRdf=false}={}) {
  if (requireRdf && !Array.isArray(ontology.sourceRdfQuads))
    return keepReviewBlocker('source','The full RDF dataset is unavailable for checking the upload.');
  const quads = arrayOrEmpty(ontology.sourceRdfQuads);
  if (quads.some(quad=>quad.predicate?.value===OWL+'imports'))
    return keepReviewBlocker('source','The upload contains owl:imports. Referenced ontologies are unavailable to this comparison.',
      'Check whether the axiom is supplied by an imported ontology.');
  if (!annotationDatasetIsSingleGraph(quads))
    return keepReviewBlocker('source','The upload contains multiple RDF graphs, so sync cannot verify absence in a single ontology.');
  const unprocessed = arrayOrEmpty(ontology.unprocessedAxioms);
  if (unprocessed.length)
    return keepReviewBlocker('source',`The parser left ${unprocessed.length} ${unprocessed.length===1?'axiom':'axioms'} unprocessed.`);
  return null;
}

function savedLineBlocker(diagram,lines,type) {
  if (lines.length>1) return keepReviewBlocker('duplicate',`The same endpoints have ${lines.length} saved ${type} lines.`);
  const line = lines[0];
  if (!line) return null;
  const attachments = Object.values(diagram._diagramElements ?? {}).filter(item=>
    [item.startElement,item.endElement,item.targetId].includes(line.elementId));
  if (attachments.length || line.targetId) {
    const types = uniqueSorted(attachments.map(item=>item.elementTypeName ?? 'diagram element'));
    return keepReviewBlocker('attachment',types.length ?
      `The ${type} line has attached elements (${types.join(', ')}).` :
      `The ${type} line has a saved target link.`);
  }
  const defaultLabel = {InstanceOf:'<<instanceOf>>',ComplementOf:'<<complementOf>>'}[type];
  const labels = storedClassRows(diagram,line.elementId,'Label');
  const custom = labels.find(row=>row && [row.input,row.value].some(value=>
    typeof value==='string' && value!=='' && value!==defaultLabel));
  if (custom) {
    const label = [custom.input,custom.value].find(value=>typeof value==='string' && value && value!==defaultLabel);
    return keepReviewBlocker('label',`The ${type} line has the customized label ${JSON.stringify(label)}.`);
  }
  if (labels.length>1)
    return keepReviewBlocker('duplicate',`The ${type} line has ${labels.length} saved Label rows.`);
  return null;
}

function completeReviewSource(ontology) {
  const quads = arrayOrEmpty(ontology.sourceRdfQuads);
  return !arrayOrEmpty(ontology.unprocessedAxioms).length && annotationDatasetIsSingleGraph(quads) &&
    !quads.some(quad=>quad.predicate?.value===OWL+'imports');
}

function markPropertyReview(entry,review,unit,reason) {
  entry.propertyReview = review;
  entry.status = 'review';
  entry.requestedPolicy = 'review';
  entry.reason = reason ?? (unit?.action==='remove' ?
    'Decide whether to remove the verified property representation' : 'Decide whether to apply this property change');
  if (unit && !reason) {
    if (unit.action==='remove') entry.reviewDelete = {property:unit,annotations:review.annotations ?? []};
    else entry.reviewReplace = {property:unit};
  }
  return entry;
}

function propertyPlacementText(type) {
  return {association:'Association (Name)',attribute:'Class Attribute',box:'Property box'}[type];
}

function inactivePropertyCells(value) {
  if (value==null || value===false) return true;
  if (typeof value==='string') return ['', 'false', '[]', '{}'].includes(value.trim());
  return typeof value==='object' && Object.entries(value).every(([name,cell])=>
    ['_id','index','style','styleId'].includes(name) || inactivePropertyCells(cell));
}

function simpleSavedAssociation(diagram,graphic,iri) {
  const rows = graphic && diagram._compartmentIndex?.[graphic.elementId]?.all;
  if (!rows || graphic.type!=='Line' || graphic.elementTypeName!=='Association' ||
      graphic.semanticKeyStatus!=='unique' || graphic.targetId || populatedCells(graphic.data) ||
      rows.filter(row=>row.name==='Name').length!==1 ||
      associationNameIri(associationSnapshotName(diagram,graphic.elementId,'Name'),diagram.prefixes)!==iri) return false;
  return rows.every(row=>row.name==='Name' ? inactivePropertyCells(row.subCompartments) :
    [row.input,row.value,row.subCompartments].every(inactivePropertyCells)) &&
    !Object.values(diagram._diagramElements).some(item=>
      [item.startElement,item.endElement,item.targetId].includes(graphic.elementId));
}

function simpleSavedAttribute(diagram,owner,iri) {
  const row = diagram._compartmentIndex?.[owner?.elementId]?.byId?.[owner.compartmentId];
  const cells = row?.subCompartments?.Attributes?.Attributes;
  return !!cells && row.name==='Attributes' &&
    associationNameIri(cells.Name?.input ?? cells.Name?.value,diagram.prefixes)===iri &&
    Object.keys(row.subCompartments).length===1 && Object.keys(row.subCompartments.Attributes).length===1 &&
    Object.entries(cells).every(([name,cell])=>['Name','Type'].includes(name) ||
      inactivePropertyCells(cell));
}

function planStandaloneEndpointReview(ctx,bucket,iri,id,before,after,field) {
  const {parameters,oldOntology:diagram,newOntology:upload,importSettings:settings} = ctx;
  const visible = settings[bucket==='dataProperties'?'showDataProperties':'showObjectProperties']!==false;
  const expression = field+'Expressions';
  const differs = !same(before[field],after[field]) || !same(before[expression],after[expression]) ||
    field==='range' && !same(before.rangeExpression,after.rangeExpression);
  const old = before[field], next = after[field], root = field==='domain'?'Domain':'Range';
  const prior = old.length || before[expression].length || field==='range' && before.rangeExpression;
  const policies = [parameters.missingRelationships,parameters.missingCompartmentRows];
  if (!differs || !prior || !parameters.updateExistingElements || !visible || !policies.includes('review')) return;
  const rows = storedClassRows(diagram,id,root);
  const hasText = rows.some(row=>row && populatedRoot(row));
  const edges = Object.values(diagram._diagramElements ?? {}).filter(line=>line.elementTypeName==='linePropertyClass' &&
    (field==='domain'?line.endElement===id:line.startElement===id));
  const dataRange = bucket==='dataProperties' && field==='range';
  const text = dataRange || hasText;
  const rules = text ? policies : [parameters.missingRelationships];
  if (!rules.includes('review')) return;
  const type = propertyBuckets[bucket];
  const review = {iri,representation:type+' box',field:root,
    before:old.length?old:before[expression].length?before[expression]:[before.rangeExpression],
    after:next.length?next:after[expression].length?after[expression]:field==='range'&&after.rangeExpression?[after.rangeExpression]:[]};
  const reason = rules.includes('keep') ? 'The sync settings keep the existing property endpoint' :
    !completeReviewSource(upload) || !id || rows.length>1 || before[expression].length || after[expression].length ||
    field==='range' && (before.rangeExpression || after.rangeExpression || after.rangeExpressionIssue) ||
    old.length!==1 || next.length>1 || text && edges.length || !text && (edges.length!==1 ||
      edges.some(line=>line.semanticKeyStatus!=='unique' || diagram._compartmentIndex?.[line.elementId]?.all?.length!==0)) ||
    !dataRange && next.some(peer=>!savedNamedBoxId(diagram,'Class','Class',peer)) ||
    !text && next.length && (!parameters.addNewElements || parameters.newElementPlacement==='none')
    ? 'The property endpoint or its replacement cannot be verified' : null;
  const entry = ctx.add({operation:next.length?'update':'remove',category:'relationship',bucket,iri,
    field:'propertyEndpoint',title:`Review ${root.toLowerCase()} of ${namedEntity(iri,upload,diagram)}`,
    oldValue:old,newValue:next});
  const only = {...before,[field]:next,[expression]:after[expression]};
  if (field==='range') Object.assign(only,{rangeExpression:after.rangeExpression,
    canonicalRangeExpression:after.canonicalRangeExpression,rangeExpressionIssue:after.rangeExpressionIssue});
  markPropertyReview(entry,review,{kind:'standaloneEndpoint',action:next.length?'replace':'remove',bucket,iri,
    value:{...only,before,elementId:id}},reason);
  after[field] = before[field];
  after[expression] = before[expression];
  if (field==='range') {
    for (const key of ['rangeExpression','canonicalRangeExpression','rangeExpressionIssue']) after[key] = before[key];
  }
}


function planPropertyRepresentations(ctx) {
  ctx.propertyRoutes = physicalPropertyRoutes(ctx);
  ctx.propertyMigrations = new Set();
  const projections = [
    {field:'superProperties',projection:ctx.hierarchyProjection,index:indexPropertyRelationRows(ctx.oldOntology,'superProperties')},
    {field:'disjointProperties',projection:ctx.disjointProjection,index:indexPropertyRelationRows(ctx.oldOntology,'disjointProperties')},
    {field:'equivalentProperties',projection:ctx.equivalenceProjection,index:ctx.equivalenceIndex,topology:ctx.equivalenceTopology}
  ];
  for (const plan of projections)
    plan.targets = diffPropertyPairs(ctx,plan.field,plan.projection,plan.index,plan.topology);
  for (const [bucket,type] of Object.entries(propertyBuckets)) {
    const data = bucket === 'dataProperties';
    const enabled = (ctx.importSettings[data?'showDataProperties':'showObjectProperties'] ?? true)===true &&
      (ctx.importSettings.showClasses ?? true)===true;
    const graphical = !data && ctx.importSettings.showObjectPropertiesType_graph===true;
    const textual = data || ctx.importSettings.showObjectPropertiesType_text===true;
    for (const [iri,previous] of Object.entries(objectOrEmpty(ctx.oldOntology[bucket]))) {
      const incoming = ctx.newOntology[bucket]?.[iri];
      const route = ownedPropertyRoute(ctx,bucket,iri);
      if (!incoming || !route) continue;
      const before = standalonePropertyState(bucket,iri,previous,ctx.oldOntology);
      const after = standalonePropertyState(bucket,iri,incoming,ctx.newOntology);
      const singleBox = route.boxes.length===1 && !route.associations.length && !route.attrs.length;
      const singleAssociation = route.associations.length===1 && !route.boxes.length && !route.attrs.length;
      const singleAttribute = route.attrs.length===1 && !route.boxes.length && !route.associations.length;
      const target = enabled && graphical && !textual ? 'association' :
        enabled && textual && !graphical ? 'attribute' : null;
      const wantsReview = propertyReviewRequested(ctx.parameters) ||
        singleBox && ctx.parameters.missingElements==='review' &&
        ![ctx.parameters.missingRelationships,ctx.parameters.missingCompartmentRows].includes('keep');
      const needsTransition = target && ((singleBox && ctx.parameters.missingElements!=='keep') ||
        (singleAssociation && target==='attribute') || (singleAttribute && target==='association'));
      const permitted = ctx.parameters.addNewElements && ctx.parameters.updateExistingElements &&
        ctx.parameters.newElementPlacement!=='none' &&
        ctx.parameters.missingRelationships==='delete' && ctx.parameters.missingCompartmentRows==='delete';
      const source = singleBox ? {type:'box',elementId:route.boxes[0]} :
        singleAssociation ? {type:'association',elementId:route.associations[0].elementId} :
        singleAttribute ? {type:'attribute',...route.attrs[0]} : null;
      const reviewPermitted = wantsReview && ctx.parameters.addNewElements && ctx.parameters.updateExistingElements &&
        ctx.parameters.newElementPlacement!=='none' && completeReviewSource(ctx.newOntology);
      const migrationSafe = needsTransition && (permitted || reviewPermitted) &&
        !ctx.equivalenceTopology.blockedProperties.has(propertyRouteKey(bucket,iri)) &&
        !arrayOrEmpty(previous.propertyChains).length && !arrayOrEmpty(incoming.propertyChains).length &&
        !ctx.chainProjection.invalid.has(iri) && simplePropertyMigration(before) &&
        simplePropertyMigration(after) && same(before,after) &&
        (!singleAttribute || source.classIri===before.domain[0]) &&
        !ctx.oldOntology[data?'objectProperties':'dataProperties']?.[iri];
      if (migrationSafe) {
        const value = {source,target,state:after,property:cloneSyncData(incoming)};
        ctx.propertyMigrations.add(propertyRouteKey(bucket,iri));
        const entry = ctx.add({operation:'update',category:'field',bucket,iri,field:'propertyMigration',
          title:`Move ${namedEntity(iri,ctx.newOntology)} to ${target === 'association' ? 'an Association' : 'a Class Attribute'}`,
          newValue:value});
        if (wantsReview) {
          const diagram = ctx.oldOntology;
          const sourceGraphic = diagram._diagramElements?.[source.elementId];
          const namedEndpoints = savedNamedBoxId(diagram,'Class','Class',before.domain[0]) &&
            (data || savedNamedBoxId(diagram,'Class','Class',before.range[0]));
          const validSource = source.type==='association' ? simpleSavedAssociation(diagram,sourceGraphic,iri) :
            source.type==='attribute' ? simpleSavedAttribute(diagram,source,iri) : sourceGraphic?.semanticKeyStatus==='unique';
          markPropertyReview(entry,{iri,representation:propertyPlacementText(source.type),field:'Representation',
            before:[propertyPlacementText(source.type),...before.domain,...before.range],
            after:[propertyPlacementText(target),...after.domain,...after.range]},
            {kind:'migration',action:'replace',iri,bucket,value},!namedEndpoints || !validSource ?
              'The source representation or the replacement Class endpoints could not be verified' : null);
        }
        continue;
      }
      if (needsTransition && wantsReview) {
        const entry = ctx.add({operation:'update',category:'field',bucket,iri,field:'propertyMigration',
          title:`Review representation of ${namedEntity(iri,ctx.newOntology)}`});
        markPropertyReview(entry,{iri,representation:propertyPlacementText(source.type),field:'Representation',
          before:[propertyPlacementText(source.type)],after:[propertyPlacementText(target)]},null,
          'The property has additional semantics, missing endpoints, or placement is disabled');
        ctx.propertyMigrations.add(propertyRouteKey(bucket,iri));
        continue;
      }
      if (needsTransition && (singleAssociation || singleAttribute))
        ctx.note('PROPERTY_REPRESENTATION_REVIEW',
          `The existing representation of ${iri} is retained until a supported, approved replacement can be verified.`,iri);
      if (!route.boxes.length) continue;
      if (needsTransition && !migrationSafe)
        ctx.note('PROPERTY_REPRESENTATION_REVIEW',
          `The standalone property ${iri} is retained until its replacement and dependencies can be verified.`,iri);
      for (const {field,index,targets} of projections) {
        const id = route.boxes[0];
        const owners = index.owners.filter(row=>row.representation==='standalone' && row.elementId===id ||
          row.representation==='hierarchy' && row.sourceId===id);
        if (!owners.length) {
          if (field==='superProperties') after[field] = before[field];
          continue;
        }
        before[field] = uniqueSorted(owners.flatMap(owner=>owner.references));
        after[field] = uniqueSorted([...(targets.get(id) ?? [])]);
      }
      if (singleBox) for (const field of ['domain','range'])
        planStandaloneEndpointReview(ctx,bucket,iri,route.boxes[0],before,after,field);
      if (singleBox && ctx.parameters.missingCompartmentRows==='review' && ctx.parameters.updateExistingElements) {
        const {removed} = multisetDelta(before.annotations,after.annotations,'annotations');
        if (removed.length) {
          for (const oldValue of removed) ctx.add({operation:'remove',category:'annotation',bucket,iri,
            field:'annotations',oldValue,title:`Remove annotation from ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)}`});
          after.annotations = [...after.annotations,...removed].sort((a,b)=>
            rowFingerprint(a,'annotations').localeCompare(rowFingerprint(b,'annotations')));
        }
      }
      // A standalone box has no synced inverse role. Report the OWL pair once.
      after.inverseOf = before.inverseOf;
      if (!same(before,after)) {
        const snapshot = ctx.oldOntology._diagramElements?.[route.boxes[0]];
        ctx.add({operation:'update',category:'field',bucket,iri,field:'standaloneProperty',
          title:`Update existing ${type} box ${namedEntity(iri,ctx.newOntology)}`,
          oldValue:before,newValue:{...after,before,elementId:route.boxes[0]},
          uncertain:!singleBox || snapshot?.semanticKeyStatus!=='unique'
            ? 'The standalone property box has mixed or ambiguous graphical ownership' : null});
      }
    }
  }
}

// Source labels for blank nodes are local to the uploaded dataset. Match the
// complete operands and directed/symmetric axiom instead of those labels.
function anonymousClassRelationKey(kind, left, right) {
  const operands = [left,right].map(value=>JSON.stringify(value));
  if (operands[0]===operands[1]) return null;
  if (kind!=='SubClassOf') operands.sort();
  return JSON.stringify([kind,...operands]);
}

function storedClassRows(ontology, id, root) {
  const index = ontology._compartmentIndex?.[id];
  return arrayOrEmpty(index?.byName?.[root]).map(rowId=>index.byId?.[rowId]);
}

function storedClassCell(row, root, name) {
  const wrapper = row?.subCompartments?.[root];
  const cell = (wrapper?.[root] ?? wrapper)?.[name];
  return cell?.input ?? cell?.value;
}

function savedClassOperand(text, ontology) {
  if (typeof text!=='string' || !text.trim()) return null;
  const expression = normalizeClassExpression(text,ontology,true);
  if (expression) return ['expression',expression.text];
  try {
    const prefixes = {...IMPLICIT_NAMESPACE_PREFIXES,...canonicalNamespaceMap(ontology.prefixes)};
    const tree = expressionTree(parseManchester(expressionGrammarText(text)),prefixes,ontology,true);
    return tree?.[0]==='iri' ? ['class',tree[1]] : null;
  } catch {
    return null;
  }
}

/** Read-only evidence. An unnamed Class must have a single definition.
 * EquivalentClasses on that box defines its operand and is not an axiom
 * connecting two independently verified Class boxes.
 */
function savedAnonymousClassRelations(diagram) {
  const endpoints = new Map(), placements = new Map(), subclassLines = new Map();
  const graphics = objectOrEmpty(diagram?._diagramElements);
  const position = (kind,left,right,mode,lineId) => {
    if (!left || !right || (left[0]!=='expression' && right[0]!=='expression')) return;
    const key = anonymousClassRelationKey(kind,left,right);
    if (!key) return;
    if (!placements.has(key)) placements.set(key,{graph:0,text:0});
    placements.get(key)[mode]++;
    if (kind==='SubClassOf' && lineId) subclassLines.set(key,lineId);
  };
  for (const [id,graphic] of Object.entries(graphics)) {
    if (graphic?.elementTypeName!=='Class' || graphic.type!=='Box') continue;
    if (graphic.semanticKeyStatus==='unique') {
      const iri = classIriFromSemanticKey(graphic.semanticKey);
      if (iri && diagram.classes?.[iri]) endpoints.set(id,['class',iri]);
      continue;
    }
    const names = storedClassRows(diagram,id,'Name');
    if (!diagram._compartmentIndex?.[id] || graphic.candidateSemanticKey ||
        names.some(row=>!row || String(row.input ?? row.value ?? '').trim())) continue;
    const definitions = storedClassRows(diagram,id,'EquivalentClasses');
    if (definitions.length!==1) continue;
    const operand = savedClassOperand(storedClassCell(definitions[0],'EquivalentClasses','EquivalentClass'),diagram);
    if (operand?.[0]!=='expression') continue;
    endpoints.set(id,operand);
    for (const [root,cell,kind] of [
      ['SuperClasses','SuperClass','SubClassOf'],['DisjointClasses','DisjointClass','DisjointClasses']
    ]) {
      for (const row of storedClassRows(diagram,id,root))
        position(kind,operand,savedClassOperand(storedClassCell(row,root,cell),diagram),'text');
    }
  }
  const lineKinds = {Generalization:'SubClassOf',EquivalentClass:'EquivalentClasses',Disjoint:'DisjointClasses'};
  for (const [id,graphic] of Object.entries(graphics)) {
    const kind = lineKinds[graphic?.elementTypeName];
    if (graphic?.type==='Line' && kind && graphic.startElement!==graphic.endElement)
      position(kind,endpoints.get(graphic.startElement),endpoints.get(graphic.endElement),'graph',id);
  }
  return {endpoints,placements,subclassLines};
}

// The n-ary axiom is owned by a box whose Line connectors identify
// each operand once.
export function savedDisjointClassGroups(diagram) {
  const graphics = objectOrEmpty(diagram?._diagramElements);
  const boxes = Object.entries(graphics).filter(([,graphic])=>
    graphic.type==='Box' && graphic.elementTypeName==='DisjointClasses');
  if (!boxes.length) return [];
  const {endpoints} = savedAnonymousClassRelations(diagram);
  const links = new Map(), groups = [];
  for (const graphic of Object.values(graphics)) {
    for (const id of new Set([graphic.startElement,graphic.endElement,graphic.targetId].filter(Boolean))) {
      if (!links.has(id)) links.set(id,[]);
      links.get(id).push(graphic);
    }
  }
  for (const [id,graphic] of boxes) {
    const connectors = links.get(id) ?? [];
    const operands = new Set(), members = new Set();
    let complete = !graphic.targetId && connectors.length>=2;
    let unnamed = false;
    for (const connector of connectors) {
      const other = connector.startElement===id ? connector.endElement :
        connector.endElement===id ? connector.startElement : null;
      const operand = endpoints.get(other);
      const endpoint = graphics[other];
      if (endpoint?.elementTypeName==='Class' && (operand?.[0]==='expression' || !endpoint.candidateSemanticKey &&
          !endpoint.semanticKey)) unnamed = true;
      if (connector.type!=='Line' || connector.elementTypeName!=='Line' || connector.targetId ||
          links.get(connector.elementId)?.length || !other || !operand || members.has(other) ||
          operand[0]==='expression' && storedClassRows(diagram,other,'Name').length>1)
        complete = false;
      members.add(other);
      if (operand) operands.add(JSON.stringify(operand));
    }
    groups.push({id,operands,complete:complete && operands.size===connectors.length,unnamed});
  }
  return groups;
}

export function anonymousDisjointClassGroupEvidence(ontology, diagram) {
  const records = arrayOrEmpty(ontology.anonymousDisjointClassGroups);
  if (!records.length) return new Map();
  const groups = savedDisjointClassGroups(diagram);
  const uploaded = records.map(record=>{
    const normalized = record.operands.map(operand=>operand.iri
      ? isAbsoluteIri(operand.iri) && !ontology.dataTypes?.[operand.iri] &&
        {identity:['class',operand.iri]}
      : normalizeClassExpression(operand.text,ontology,true));
    const operands = new Set(normalized.filter(Boolean).map(value=>
      JSON.stringify(value.identity ?? ['expression',value.text])));
    const key = normalized.length>=2 && normalized.length===operands.size
      ? JSON.stringify([...operands].sort()) : null;
    return {record,key,operands,restriction:normalized.some(value=>value?.hasClassRestriction),
      dataValue:normalized.some(value=>value?.hasDataValue)};
  });
  const counts = new Map(), singleGraph = annotationDatasetIsSingleGraph(arrayOrEmpty(ontology.sourceRdfQuads));
  for (const {key} of uploaded) if (key) counts.set(key,(counts.get(key) ?? 0)+1);
  return new Map(uploaded.map(({record,key,operands,restriction,dataValue})=>{
    const candidates = key ? groups.filter(group=>group.operands.size===operands.size &&
      [...group.operands].every(operand=>operands.has(operand))) : [];
    const related = groups.some(group=>group.unnamed && [...group.operands].some(operand=>operands.has(operand)) &&
      (!key || !group.complete || [...group.operands].every(operand=>operands.has(operand))));
    const verified = candidates.length===1 && candidates[0].complete && singleGraph && counts.get(key)===1;
    const status = verified ? 'matched' : candidates.length || related || !key || !singleGraph || counts.get(key)>1
      ? 'ambiguous' : 'missing';
    return [JSON.stringify(record.statement),{status,groupId:verified ? candidates[0].id : null,
      // Existing ObjectOneOf projections remain available when there is no
      // candidate standalone group in the diagram.
      pairProjection:record.hasPairProjection && status==='missing',
      record,restriction,dataValue}];
  }));
}

export function anonymousDisjointClassGroupHidden(settings, evidence) {
  return ['showClasses','showDisjointClasses',
    ...(evidence?.restriction ? ['showPropertyRestrictions'] : []),
    ...(evidence?.dataValue ? ['showDataProperties'] : []),
    'showDisjointClassesType_graph','showDisjointClassesGraphicsGroupAsBoxes']
    .find(name=>settings[name]===false);
}

function planAnonymousDisjointClassGroups(ctx) {
  const {newOntology,oldOntology,importSettings} = ctx;
  const evidence = anonymousDisjointClassGroupEvidence(newOntology,oldOntology);
  const pairs = new Set(), rows = new Map();
  ctx.anonymousDisjointGroups = {evidence,pairs,rows};
  for (const match of evidence.values()) {
    if (match.pairProjection) continue;
    const {operands,hasPairProjection} = match.record;
    const named = uniqueSorted(operands.map(operand=>operand.iri).filter(isAbsoluteIri));
    disjointMemberPairs(named).forEach(pair=>pairs.add(pair));
    if (hasPairProjection) {
      const expressions = operands.filter(operand=>!operand.iri).map(operand=>normalizeClassExpression(operand.text,newOntology));
      for (const iri of named) {
        if (!rows.has(iri)) rows.set(iri,new Set());
        for (const expression of expressions) if (expression) rows.get(iri).add(expression.text);
      }
    }
    if (match.status==='matched' || anonymousDisjointClassGroupHidden(importSettings,match)) continue;
    ctx.add({operation:'add',category:'group',field:'allDisjointClasses',
      title:'Disjoint class group: '+operands.map(operand=>operand.iri ?? operand.text ?? 'Unresolved Class').join(', '),
      newValue:operands,uncertain:'The anonymous DisjointClasses group has no unique saved box with all of its operands'});
  }
  if (ctx.parameters.missingRelationships==='review' && ctx.parameters.updateExistingElements &&
      !anonymousDisjointClassGroupHidden(importSettings,{}) && Array.isArray(newOntology.sourceRdfQuads)) {
    const matched = new Set([...evidence.values()].map(item=>item.groupId).filter(Boolean));
    for (const group of savedDisjointClassGroups(oldOntology)) {
      if (!group.unnamed || group.operands.size<3 || matched.has(group.id)) continue;
      const members = [...group.operands].map(operand=>JSON.parse(operand)[1]).sort();
      const entry = ctx.add({operation:'remove',category:'group',field:'allDisjointClasses',
        title:'Review saved disjoint class group with anonymous members',oldValue:members,
        uncertain:'Removing a group with unnamed Class endpoints requires verified ownership of their definitions'});
      const rows = oldOntology._anonymousDisjointGroupAnnotationRows?.[group.id];
      entry.groupReview = {members,annotations:rows?.annotations ?? [],representation:'DisjointClasses'};
    }
  }
}

export function savedAnonymousSubclassLine(diagram, key, relations = savedAnonymousClassRelations(diagram)) {
  const [kind,subject,target] = JSON.parse(key);
  if (kind!=='SubClassOf' || JSON.parse(subject)[0]!=='expression' || JSON.parse(target)[0]!=='class') return null;
  const [expression,superclassIri] = [JSON.parse(subject)[1],JSON.parse(target)[1]];
  const byOperand = operand=>[...relations.endpoints].filter(([,value])=>JSON.stringify(value)===operand).map(([id])=>id);
  const subclasses = byOperand(subject), superclasses = byOperand(target);
  const [sourceId,targetId] = [subclasses.length===1 ? subclasses[0] : null,superclasses.length===1 ? superclasses[0] : null];
  const placements = relations.placements.get(key) ?? {graph:0,text:0};
  const lineId = placements.graph===1 ? relations.subclassLines.get(key) : null;
  const graphics = diagram._diagramElements;
  const line = lineId && graphics[lineId];
  const incident = (graphic,id)=>id && (graphic.startElement===id || graphic.endElement===id || graphic.targetId===id);
  const ambiguous = placements.graph>1 || subclasses.length>1 || superclasses.length>1;
  const fork = Object.values(graphics).some(graphic=>
    graphic.elementTypeName==='AssocToFork' && incident(graphic,sourceId) ||
    graphic.elementTypeName==='GeneralizationToFork' && targetId && graphic.endElement===targetId);
  const dependent = lineId && (line.targetId || Object.values(graphics).some(graphic=>incident(graphic,lineId)));
  const rows = diagram._compartmentIndex[lineId]?.all ?? [];
  const owner = diagram._anonymousSubclassAnnotationRows?.[lineId];
  return {key,expression,superclassIri,sourceId,targetId,lineId,placements,ambiguous,fork,dependent,
    unknownRows:rows.some(row=>row.name!=='Annotation') || rows.length>0 && (!owner || owner.ambiguous),
    annotated:!!owner?.annotations.length};
}

// Review only offers a named subclass deletion when a direct line is the
// sole representation. Text and forks have their own synchronization rules.
export function savedNamedSubclassLine(diagram, subclassIri, superclassIri) {
  const match = savedNamedRelationshipLine(diagram,subclassIri,superclassIri,'Generalization');
  return match && {...match,subclassIri,superclassIri};
}

export function savedNamedInstanceOfLine(diagram, individualIri, classIri, retainedClassName) {
  const match = savedNamedRelationshipLine(diagram,individualIri,classIri,'InstanceOf',null,retainedClassName);
  return match && {...match,individualIri,classIri,...(retainedClassName ? {retainedClassName} : {})};
}

export function savedMixedNamedClassAssertion(diagram, individualIri, classIri) {
  const text = savedNamedClassNameAssertion(diagram,individualIri,classIri,true);
  if (!text) return null;
  const line = savedNamedRelationshipLine(diagram,individualIri,classIri,'InstanceOf',text.compartmentId);
  return line && {...line,individualIri,classIri,classNameCompartmentId:text.compartmentId,
    ...(text.sharedClassName ? {sharedClassName:true,ordinal:text.ordinal} : {})};
}

function savedNamedRelationshipLine(diagram, sourceIri, targetIri, type, classNameCompartmentId, retainedClassName) {
  const graphics = objectOrEmpty(diagram._diagramElements);
  const items = Object.values(graphics);
  const instance = type==='InstanceOf';
  const endpointKeys = [JSON.stringify(['OWLGrEd',1,instance?'Individual':'Class',sourceIri]),
    JSON.stringify(['OWLGrEd',1,'Class',targetIri])];
  const ids = endpointKeys.map((key,index)=>{
    const id = diagram._semanticIndex?.[key], graphic = graphics[id];
    const names = storedClassRows(diagram,id,'Name');
    return graphic?.elementTypeName===(instance && index===0?'Object':'Class') && graphic.type==='Box' &&
      !graphic.targetId && graphic.semanticKeyStatus==='unique' && graphic.semanticKey===key && names.length===1 ? id : null;
  });
  const [sourceId,targetId] = ids;
  if (!sourceId || !targetId || sourceId===targetId) return null;
  const touches = (item,id)=>item.startElement===id || item.endElement===id || item.targetId===id;
  if (instance ? items.some(item=>item.elementTypeName==='ObjectList') :
      items.some(item=>item.elementTypeName==='AssocToFork' && touches(item,sourceId) ||
        item.elementTypeName==='GeneralizationToFork' && touches(item,targetId))) return null;
  const direct = items.filter(item=>item.elementTypeName===type && touches(item,sourceId) && touches(item,targetId));
  const [line] = direct;
  const expectedKey = JSON.stringify(['OWLGrEd',1,type,...endpointKeys]);
  if (direct.length!==1 || line.type!=='Line' || line.semanticKeyStatus!=='unique' || line.semanticKey!==expectedKey ||
      line.startElement!==sourceId || line.endElement!==targetId || line.targetId ||
      items.some(item=>touches(item,line.elementId))) return null;
  if (!diagram._compartmentIndex?.[sourceId]) return null;
  const textRows = storedClassRows(diagram,sourceId,instance?'ClassName':'SuperClasses');
  if (retainedClassName && (textRows.length!==1 || !textRows[0] ||
      storedClassRows(diagram,targetId,'Individuals').some(row=>!row || populatedRoot(row)) ||
      !independentClassNameExpression(textRows[0],diagram,retainedClassName,targetIri))) return null;
  if (instance && textRows.length>1 || textRows.some(row=>{
    if (!row) return true;
    if (retainedClassName || row.compartmentId===classNameCompartmentId && classNameCompartmentId) return false;
    const text = instance ? row.input ?? String(row.value ?? '').replace(/^:\s+/u,'') :
      storedClassCell(row,'SuperClasses','SuperClass');
    if (instance && (populatedCells(row.subCompartments) || typeof text!=='string')) return true;
    if (instance && !text.trim()) return false;
    if (instance) return namedClassNameTypes(text,diagram)?.includes(targetIri) ?? true;
    const operand = savedClassOperand(text,diagram);
    return !operand || (operand[0]!=='class' ? instance : operand[1]===targetIri);
  })) return null;
  const rows = diagram._compartmentIndex?.[line.elementId]?.all;
  if (!Array.isArray(rows) || rows.some(row=>row.name!=='Annotation' && !(instance && row.name==='Label'))) return null;
  const labels = rows.filter(row=>row.name==='Label');
  if (labels.length>1 || labels.some(row=>row.subCompartments!=null ||
      [row.input,row.value].some(value=>!['','<<instanceOf>>'].includes(value ?? '')))) return null;
  const owner = diagram._axiomAnnotationRows?.[JSON.stringify([instance?'ClassAssertion':'SubClassOf',sourceIri,targetIri])];
  const annotationRows = rows.filter(row=>row.name==='Annotation');
  if (annotationRows.length && (!owner || owner.ambiguous || owner.elementId!==line.elementId ||
      annotationRows.some(row=>{
        const wrapper = row.subCompartments?.Annotation;
        const cells = wrapper?.Annotation ?? wrapper;
        return !cells || Object.values(cells).some(cell=>!isRecord(cell) || Object.entries(cell)
          .some(([field,value])=>!['input','value'].includes(field) || value!=null && typeof value!=='string'));
      }))) return null;
  return {sourceId,targetId,lineId:line.elementId,annotated:!!owner?.annotations?.length,
    annotations:owner?.annotations ?? []};
}

function savedClassNameText(row) {
  return row?.input ?? String(row?.value ?? '').replace(/^:\s+/u,'');
}

function independentClassNameExpression(row,diagram,expected,targetIri) {
  if (populatedCells(row.subCompartments) || normalizeClassExpression(savedClassNameText(row),diagram,true)?.text!==expected ||
      row.value && normalizeClassExpression(savedClassNameText({value:row.value}),diagram,true)?.text!==expected) return false;
  // A named operand of a conjunction can be another display of the same membership.
  const tree = expressionTree(parseManchester(expected),IMPLICIT_NAMESPACE_PREFIXES,diagram,true);
  return !!tree && !(tree[0]==='and' && tree.slice(1).some(part=>part[0]==='iri' && part[1]===targetIri));
}

// The importer joins separate named types with " and " in ClassName.
export function namedClassNameTypes(text, diagram) {
  if (typeof text!=='string' || !text.trim()) return null;
  const operands = text.trim().split(/\s+and\s+/u).map(part=>savedClassOperand(part,diagram));
  if (!operands.every(operand=>operand?.[0]==='class')) return null;
  return operands.map(operand=>operand[1]);
}

function savedNamedBoxId(diagram, kind, type, iri) {
  const key = JSON.stringify(['OWLGrEd',1,kind,iri]);
  const id = diagram._semanticIndex?.[key], graphic = diagram._diagramElements?.[id];
  return graphic?.elementTypeName===type && graphic.type==='Box' && !graphic.targetId &&
    graphic.semanticKeyStatus==='unique' && graphic.semanticKey===key &&
    storedClassRows(diagram,id,'Name').length===1 ? id : null;
}

function savedReviewClassNameRow(diagram, individualIri, withInstanceOf = false) {
  const sourceId = savedNamedBoxId(diagram,'Individual','Object',individualIri);
  if (!sourceId) return null;
  const rows = storedClassRows(diagram,sourceId,'ClassName');
  const [row] = rows;
  if (rows.length!==1 || !row?.compartmentId || row.subCompartments!=null &&
      (!isRecord(row.subCompartments) || Object.keys(row.subCompartments).length) ||
      Object.values(diagram._diagramElements).some(graphic=>graphic.elementTypeName==='ObjectList' ||
        !withInstanceOf && graphic.elementTypeName==='InstanceOf' &&
          [graphic.startElement,graphic.endElement,graphic.targetId].includes(sourceId))) return null;
  return {sourceId,row};
}

export function savedNamedClassNameAssertion(diagram, individualIri, classIri, withInstanceOf = false) {
  const match = savedReviewClassNameRow(diagram,individualIri,withInstanceOf);
  const targetId = savedNamedBoxId(diagram,'Class','Class',classIri);
  if (!match || !targetId || match.sourceId===targetId ||
      storedClassRows(diagram,targetId,'Individuals').some(row=>!row || populatedRoot(row))) return null;
  const {sourceId,row} = match;
  const types = namedClassNameTypes(savedClassNameText(row),diagram);
  const ordinal = types?.indexOf(classIri) ?? -1;
  if (ordinal<0 || types.lastIndexOf(classIri)!==ordinal ||
      row.value && !same(namedClassNameTypes(savedClassNameText({value:row.value}),diagram),types)) return null;
  return {individualIri,classIri,sourceId,targetId,compartmentId:row.compartmentId,
    ...(types.length>1 ? {sharedClassName:true,ordinal} : {})};
}

export function savedAnonymousClassNameAssertion(diagram, individualIri, expression, settings, withNamedLines = false) {
  const named = uniqueSorted(arrayOrEmpty(diagram.individuals?.[individualIri]?.types));
  if (!expression || !anonymousAssertionTextVisible(settings) ||
      named.length && (!withNamedLines || settings.showClassAssertionsType_graph!==true)) return null;
  const match = savedReviewClassNameRow(diagram,individualIri,withNamedLines);
  if (!match || hasClassIndividualRows(diagram)) return null;
  const {sourceId,row} = match;
  const canonical = normalizeClassExpression(savedClassNameText(row),diagram,true);
  if (canonical?.text!==expression || valueRestrictionHidden(canonical,settings) ||
      row.value && normalizeClassExpression(savedClassNameText({value:row.value}),diagram,true)?.text!==expression)
    return null;
  const result = {individualIri,expression,sourceId,compartmentId:row.compartmentId};
  if (!withNamedLines) return result;
  const sourceKey = diagram._diagramElements[sourceId].semanticKey;
  const lines = Object.values(diagram._diagramElements).filter(graphic=>graphic.elementTypeName==='InstanceOf' &&
    [graphic.startElement,graphic.endElement,graphic.targetId].includes(sourceId));
  if (!named.length || lines.length!==named.length) return null;
  const retainedLines = [];
  for (const classIri of named) {
    const targetId = savedNamedBoxId(diagram,'Class','Class',classIri);
    const [line,...duplicates] = lines.filter(graphic=>graphic.startElement===sourceId && graphic.endElement===targetId);
    if (!targetId || !line || duplicates.length || line.type!=='Line' || line.targetId || line.semanticKeyStatus!=='unique' ||
        line.semanticKey!==JSON.stringify(['OWLGrEd',1,'InstanceOf',sourceKey,diagram._diagramElements[targetId].semanticKey])) return null;
    retainedLines.push({lineId:line.elementId,targetId});
  }
  return {...result,retainedLines};
}

function hasClassIndividualRows(diagram) {
  return Object.values(diagram._diagramElements).some(graphic=>graphic.elementTypeName==='Class' &&
    storedClassRows(diagram,graphic.elementId,'Individuals').some(row=>!row || populatedRoot(row)));
}

function savedAnonymousInstanceOfDefinition(diagram, targetId, owner, settings) {
  const target = diagram._diagramElements[targetId];
  if (target?.elementTypeName!=='Class' || target.type!=='Box' || target.targetId || target.semanticKey ||
      target.candidateSemanticKey || !diagram._compartmentIndex?.[targetId]) return null;
  const names = storedClassRows(diagram,targetId,'Name');
  if (names.length>1 || names.some(row=>!row || populatedRoot(row))) return null;
  const definitions = storedClassRows(diagram,targetId,'EquivalentClasses');
  const definition = storedClassCell(definitions[0],'EquivalentClasses','EquivalentClass');
  const expression = normalizeClassExpression(definition,diagram,true);
  if (definitions.length!==1 || !expression || valueRestrictionHidden(expression,settings) ||
      owner && (owner.targetId!==targetId || owner.text!==definition)) return null;
  return {definition,expression:expression.text};
}

export function savedAnonymousInstanceOfLine(diagram, individualIri, settings, lineId, newExpression) {
  const adding = !!newExpression;
  if (!['showClasses','showIndividuals','showIndividualsType_object','showIndividualClassAssertions']
      .every(name=>(settings[name]??true)===true) || settings.showClassAssertionsType_graph!==true) return null;
  const sourceId = savedNamedBoxId(diagram,'Individual','Object',individualIri);
  if (!sourceId) return null;
  const items = Object.values(diagram._diagramElements);
  const touches = (item,id)=>[item.startElement,item.endElement,item.targetId].includes(id);
  const candidates = items.filter(item=>item.elementTypeName==='InstanceOf' && touches(item,sourceId));
  const owners = arrayOrEmpty(diagram._anonymousInstanceOf).filter(record=>record.iri===individualIri);
  const ownersByLine = new Map(owners.map(owner=>[owner.elementId,owner]));
  const owner = ownersByLine.get(lineId);
  const line = owner && candidates.find(item=>item.elementId===lineId);
  if ((!adding && (!line || line.type!=='Line' || line.startElement!==sourceId || !line.endElement ||
      line.endElement===sourceId || line.targetId)) || items.some(item=>item.elementTypeName==='ObjectList' ||
        lineId && touches(item,lineId)) || hasClassIndividualRows(diagram) || ownersByLine.size!==owners.length) return null;
  const textRows = storedClassRows(diagram,sourceId,'ClassName');
  if (textRows.length>1 || textRows.some(row=>!row || populatedRoot(row))) return null;
  const targetIds = adding ? items.filter(item=>item.elementTypeName==='Class' &&
    item.type==='Box' && !item.semanticKey && !item.candidateSemanticKey &&
    storedClassRows(diagram,item.elementId,'EquivalentClasses').some(row=>
      normalizeClassExpression(storedClassCell(row,'EquivalentClasses','EquivalentClass'),diagram,true)?.text===newExpression))
    .map(item=>item.elementId) : [line.endElement];
  if (targetIds.length!==1) return null;
  const [targetId] = targetIds;
  const selected = savedAnonymousInstanceOfDefinition(diagram,targetId,owner,settings);
  if (!selected) return null;

  const sourceKey = diagram._diagramElements[sourceId].semanticKey;
  const retainedNamedLines = [], retainedClasses = new Set();
  const retainedAnonymousLines = [], expressions = new Set([selected.expression]);
  for (const other of candidates) {
    if (other.elementId===lineId) continue;
    if (other.type!=='Line' || other.startElement!==sourceId || other.targetId || !other.endElement) return null;
    const otherOwner = ownersByLine.get(other.elementId);
    if (otherOwner) {
      const saved = savedAnonymousInstanceOfDefinition(diagram,other.endElement,otherOwner,settings);
      if (!saved || expressions.has(saved.expression)) return null;
      retainedAnonymousLines.push({lineId:other.elementId,targetId:other.endElement,expression:saved.expression});
      expressions.add(saved.expression);
      continue;
    }
    const targetKey = diagram._diagramElements[other.endElement]?.semanticKey;
    const classIri = classIriFromSemanticKey(targetKey);
    if (!isAbsoluteIri(classIri) || retainedClasses.has(classIri) ||
        savedNamedBoxId(diagram,'Class','Class',classIri)!==other.endElement ||
        other.semanticKeyStatus!=='unique' || other.semanticKey!==JSON.stringify(['OWLGrEd',1,'InstanceOf',sourceKey,targetKey]))
      return null;
    retainedNamedLines.push({lineId:other.elementId,targetId:other.endElement,classIri});
    retainedClasses.add(classIri);
  }
  if (expressions.size!==owners.length+(adding?1:0) ||
      !same([...retainedClasses].sort(),uniqueSorted(arrayOrEmpty(diagram.individuals?.[individualIri]?.types)))) return null;
  const match = {individualIri,...selected,sourceId,targetId,
    retainedNamedLines:retainedNamedLines.sort(compareSerialized),
    retainedAnonymousLines:retainedAnonymousLines.sort(compareSerialized)};
  if (adding) return match;
  const rows = diagram._compartmentIndex?.[lineId]?.all;
  const annotationOwner = diagram._anonymousInstanceOfAnnotationRows?.[lineId];
  const labels = rows?.filter(row=>row.name==='Label') ?? [];
  if (!rows || rows.some(row=>row.name!=='Annotation' && row.name!=='Label') || labels.length>1 ||
      labels.some(row=>row.subCompartments!=null || [row.input,row.value].some(value=>!['','<<instanceOf>>'].includes(value ?? ''))) ||
      rows.some(row=>row.name==='Annotation') && (!annotationOwner || annotationOwner.ambiguous)) return null;
  const annotations = annotationOwner?.annotations ?? [];
  return {...match,lineId,annotated:!!annotations.length,annotations};
}

function relationshipReviewBlocker(entry,ctx) {
  const {oldOntology:diagram,newOntology:upload,parameters,importSettings:settings} = ctx;
  const instance = entry.bucket==='individuals';
  const type = instance ? 'InstanceOf' : 'Generalization';
  const anonymous = entry.field==='anonymousInstanceOfLine' || entry.field==='anonymousSubclassLine';
  const subject = entry.oldValue?.individualIri ?? entry.oldValue?.subclassIri ?? entry.iri;
  const object = entry.oldValue?.classIri ?? entry.oldValue?.superclassIri ?? entry.oldValue;
  const ids = (kind,iri)=>{
    const key = JSON.stringify(['OWLGrEd',1,kind,iri]);
    return arrayOrEmpty(diagram._elementIdsBySemanticKey?.[key]).concat(diagram._semanticIndex?.[key] ?? []);
  };
  const owners = new Set(ids(instance?'Individual':'Class',subject));
  const targets = new Set(ids('Class',object));
  const graphics = Object.values(diagram._diagramElements ?? {});
  const touches = (line,set)=>[line.startElement,line.endElement,line.targetId].some(id=>set.has(id));
  const lines = graphics.filter(line=>line.elementTypeName===type && touches(line,owners) && touches(line,targets));
  if (anonymous && entry.oldValue?.lineId) {
    const line = diagram._diagramElements?.[entry.oldValue.lineId];
    if (line) lines.push(line);
  }
  if (anonymous && instance && !lines.length) {
    for (const owner of arrayOrEmpty(diagram._anonymousInstanceOf)) {
      if (owner.iri===subject && owner.text===entry.description && diagram._diagramElements?.[owner.elementId])
        lines.push(diagram._diagramElements[owner.elementId]);
    }
  }
  const lineBlocker = savedLineBlocker(diagram,lines,type);
  if (lineBlocker) return lineBlocker;

  const root = instance ? 'ClassName' : 'SuperClasses';
  const textOwners = [...owners].flatMap(id=>storedClassRows(diagram,id,root)).filter(row=>{
    if (!row || !populatedRoot(row)) return false;
    if (anonymous) return true;
    if (instance) return namedClassNameTypes(savedClassNameText(row),diagram)?.includes(object) ?? false;
    return savedClassOperand(storedClassCell(row,root,'SuperClass'),diagram)?.[1]===object;
  });
  if (lines.length && textOwners.length)
    return keepReviewBlocker('text',`The ${type} line also has a textual copy in ${root}.`);
  const sourceBlocker = entry.operation==='remove' && reviewSourceBlocker(upload,{requireRdf:anonymous});
  if (sourceBlocker) return sourceBlocker;
  if (instance && graphics.some(g=>g.elementTypeName==='ObjectList'))
    return keepReviewBlocker('owner','An ObjectList is present. The assertion may also be stored in its membership or assertion rows.',
      'Check the ObjectList and the Individual’s ClassName compartment for a second representation.');
  if (!instance && graphics.some(g=>g.elementTypeName==='AssocToFork' && touches(g,owners) ||
      g.elementTypeName==='GeneralizationToFork' && touches(g,targets)))
    return keepReviewBlocker('attachment','A Class endpoint also participates in a HorizontalFork.',
      'Compare the fork’s branches with the saved subclass axiom.');

  const annotated = lines.some(line=>storedClassRows(diagram,line.elementId,'Annotation').length);
  if (annotated && parameters.missingCompartmentRows==='keep')
    return reviewSyncSetting('Compartments / rows - Keep existing');
  if (annotated && settings[instance?'showIndividualAnnotations':'showClassAnnotations']===false)
    return reviewImportSetting(instance?'Individuals → Annotations':'Classes → Annotations',
      `The ${type} line has saved annotations hidden by the project import settings.`);
  if (settings.showClasses===false) return reviewImportSetting('Show classes');
  if (instance && settings.showIndividualClassAssertions===false)
    return reviewImportSetting('Individuals → Class assertions');
  if (lines.length && instance && settings.showClassAssertionsType_graph!==true)
    return reviewImportSetting('Individuals → Class assertions → Graphically');
  if (lines.length && !instance && (settings.showSubclasses===false || settings.showSubclassesType_graph===false))
    return reviewImportSetting(settings.showSubclasses===false?'Classes → Subclasses':'Classes → Subclasses → Graphically');
  if (textOwners.length && instance && settings.showClassAssertionsType_text===false &&
      settings.showClassAssertionsGraphicsKeepText!==true)
    return reviewImportSetting('Individuals → Class assertions → As text');
  if (instance && arrayOrEmpty(upload.individuals?.[subject]?.types).some(iri=>
      !arrayOrEmpty(diagram.individuals?.[subject]?.types).includes(iri)))
    return keepReviewBlocker('replacement','The upload also changes the Individual’s named class assertions.');
  if (lines.length && lines[0].startElement && !owners.has(lines[0].startElement))
    return keepReviewBlocker('owner',`The saved ${type} line runs in the opposite direction.`,
      'Check the direction and the two endpoints of the saved line.');
  return null;
}

function boxKeepReviewBlocker(entry,ctx,referenceCoverage) {
  const {boxReview:box,deletionEvidence:evidence} = entry;
  if (!box || !evidence) return null;
  if (evidence.blocker) return evidence.blocker;
  if (referenceCoverage==='incomplete')
    return reviewSourceBlocker(ctx.semanticOntology,{requireRdf:true}) ||
      keepReviewBlocker('source',entry.reason);
  if (evidence.dependencyElementId)
    return keepReviewBlocker('text',
      `${box.dependency ?? 'Another diagram element'} has a possible reference in ${evidence.dependencyField ?? 'a compartment'}.`,
      evidence.dependencyField==='ClassName' ?
        'Remove the class membership if appropriate, then sync again to review this Class box.' : undefined);
  if (evidence.blockedCompartment)
    return keepReviewBlocker('owner',`The box has content in ${evidence.blockedCompartment} whose ownership could not be verified.`);
  if (box.lines.length && ctx.parameters.missingRelationships==='keep')
    return reviewSyncSetting('Relationships - Keep existing');
  if ((box.rows.length || box.lines.some(line=>line.rows.some(row=>row.field!=='Label'))) &&
      ctx.parameters.missingCompartmentRows==='keep')
    return reviewSyncSetting('Compartments / rows - Keep existing');
  const attachments = arrayOrEmpty(evidence.attachmentIds).map(id=>ctx.oldOntology._diagramElements?.[id]?.elementTypeName);
  if (attachments.length) {
    const found = uniqueSorted(attachments.filter(Boolean));
    return keepReviewBlocker('attachment',`The box has ${found.join(', ') || 'attached graphical'} dependencies whose removal could not be verified.`,
      'Inspect the listed attachments and their endpoints on the diagram.');
  }
  if (evidence.pendingRelationships?.length)
    return keepReviewBlocker('replacement','An attached line has a pending replacement in this sync.');
  return null;
}

function explainKeepOnlyReviews(ctx,result) {
  for (const entry of result.changes) {
    if (entry.status!=='review' || entry.reviewDelete || entry.reviewReplace || entry.reviewAdd) continue;
    if (entry.reviewBlocker) continue;
    const {operation,field,bucket} = entry;
    let blocker = boxKeepReviewBlocker(entry,ctx,result.metadata.deletionReferenceCoverage);
    if (!blocker && (field==='anonymousInstanceOfLine' || field==='anonymousSubclassLine' ||
        operation==='remove' && (bucket==='classes' && field==='superClasses' || bucket==='individuals' && field==='types')))
      blocker = relationshipReviewBlocker(entry,ctx);
    if (!blocker && entry.identityReview)
      blocker = keepReviewBlocker('identity',entry.reason,
        'Compare the declared ontology IRI in the source with the identity shown for the saved diagram.');
    if (!blocker && entry.namespaceReview)
      blocker = keepReviewBlocker('namespace',entry.reason,
        'Compare the saved namespace binding and its listed uses with the upload’s prefix declarations.');
    if (!blocker && entry.propertyReview)
      blocker = keepReviewBlocker('owner',entry.reason,
        `Check ${entry.propertyReview.field} on the listed ${entry.propertyReview.representation} and look for another saved representation of the property.`);
    entry.reviewBlocker = blocker ?? keepReviewBlocker(entry.reason?'owner':'unsupported',
      entry.reason || 'Sync has no verified action for this change.',
      entry.annotationReview ? 'Check the listed annotation value, language, and its saved owner.' :
        entry.groupReview || entry.forkReview ? 'Compare the listed members, connectors, and annotations with the saved diagram.' : undefined);
  }
}

function markNamedRelationshipReviews(ctx, result) {
  const {oldOntology, newOntology, parameters, importSettings} = ctx;
  if (!parameters.updateExistingElements || importSettings.showClasses===false) return;
  const sourceBlocker = reviewSourceBlocker(newOntology);
  const individualVisible = ['showIndividuals','showIndividualsType_object','showIndividualClassAssertions']
    .every(name=>(importSettings[name]??true)===true);
  const instanceVisible = individualVisible && importSettings.showClassAssertionsType_graph===true;
  const classNameVisible = individualVisible && ((importSettings.showClassAssertionsType_text??true)===true ||
    instanceVisible && importSettings.showClassAssertionsGraphicsKeepText===true);
  const subclassVisible = ['showSubclasses','showSubclassesType_graph'].every(name=>importSettings[name]!==false);
  const wantsReview = [parameters.missingRelationships,parameters.missingCompartmentRows].includes('review');
  const replacements = new Set(result.changes.filter(change=>change.bucket==='individuals' &&
    (change.field==='types' && change.operation==='add' || change.field==='classNameExpression'))
    .map(change=>change.iri));
  for (const change of result.changes) {
    if (change.classAxiomReview || change.operation!=='remove' || !isAbsoluteIri(change.oldValue)) continue;
    const assertion = change.field==='types' && change.bucket==='individuals' && newOntology.individuals?.[change.iri];
    if (assertion) {
      const ownerId = oldOntology._semanticIndex?.[JSON.stringify(['OWLGrEd',1,'Individual',change.iri])];
      const textRows = storedClassRows(oldOntology,ownerId,'ClassName');
      const namedRows = textRows.map(row=>namedClassNameTypes(savedClassNameText(row),oldOntology) ?? []);
      const shared = namedRows.some(types=>types.length>1 && types.includes(change.oldValue));
      const hasClassName = namedRows.some(types=>types.includes(change.oldValue));
      if (sourceBlocker && shared && change.status!=='kept') {
        change.status = 'review';
        change.requestedPolicy = 'review';
        change.reason = sourceBlocker.detail;
        change.reviewBlocker = sourceBlocker;
        continue;
      }
      if (sourceBlocker) continue;
      if (hasClassName && (wantsReview || shared)) {
        const keepLines = parameters.missingRelationships==='keep';
        const rowsKept = parameters.missingCompartmentRows==='keep';
        const keep = keepLines || rowsKept;
        const canRemoveText = !keep && classNameVisible && !replacements.has(change.iri);
        const match = canRemoveText && savedNamedClassNameAssertion(oldOntology,change.iri,change.oldValue);
        const mixed = canRemoveText && instanceVisible &&
          savedMixedNamedClassAssertion(oldOntology,change.iri,change.oldValue);
        change.status = keep ? 'kept' : 'review';
        change.requestedPolicy = keep ? 'keep' : 'review';
        change.reason = keepLines ? 'The sync settings keep missing relationships' :
          rowsKept ? 'The sync settings keep missing compartment rows' : match ?
          'Decide whether to remove this type from ClassName' :
          'The ClassName assertion is hidden, has a replacement, or has no unique textual owner';
        if (match) change.reviewDelete = {className:match,annotations:[],representation:'ClassName'};
        if (mixed && (!mixed.annotated || importSettings.showIndividualAnnotations!==false)) {
          const {annotations,...relationship} = mixed;
          change.reason = 'Decide whether to remove the assertion from both ClassName and InstanceOf';
          change.reviewDelete = {lineId:mixed.lineId,annotations:cloneSyncData(annotations),relationship,
            representation:'InstanceOf',representations:['ClassName','InstanceOf']};
        }
        if (shared && !wantsReview && change.reviewDelete) {
          change.status = 'planned';
          change.requestedPolicy = 'delete';
          change.verifiedTypeRemoval = true;
        }
        continue;
      }
    }
    const retainedClassName = assertion && ctx.retainedClassNames.get(change.iri);
    if (sourceBlocker || !wantsReview && !retainedClassName || parameters.missingRelationships==='keep' ||
        !newOntology.classes?.[change.oldValue]) continue;
    const instance = assertion && instanceVisible && !replacements.has(change.iri);
    const subclass = change.field==='superClasses' && change.bucket==='classes' && subclassVisible &&
      newOntology.classes?.[change.iri];
    if (!instance && !subclass) continue;
    const type = instance ? 'InstanceOf' : 'Generalization';
    const match = instance ? savedNamedInstanceOfLine(oldOntology,change.iri,change.oldValue,retainedClassName) :
      savedNamedSubclassLine(oldOntology,change.iri,change.oldValue);
    if (!match || match.annotated && (parameters.missingCompartmentRows==='keep' ||
        importSettings[instance?'showIndividualAnnotations':'showClassAnnotations']===false)) {
      if (retainedClassName && change.status==='planned') {
        change.status = 'review';
        change.requestedPolicy = 'review';
      }
      if (change.status==='review' && !change.reason) change.reason = match
        ? `The import or sync settings keep the ${type} annotations`
        : `No unique direct ${type} line with an independently verified representation was found`;
      continue;
    }
    const automatic = retainedClassName && change.status==='planned' && parameters.missingRelationships==='delete' &&
      (!match.annotated || parameters.missingCompartmentRows==='delete');
    const needsChoice = change.status==='review' && parameters.missingRelationships==='review' ||
      change.status==='planned' && match.annotated && parameters.missingCompartmentRows==='review';
    if (!needsChoice && !automatic) continue;
    const {annotations,...relationship} = match;
    if (automatic) change.verifiedTypeRemoval = true;
    else {
      change.status = 'review';
      change.requestedPolicy = 'review';
      change.reason = retainedClassName ? 'Remove only the named InstanceOf line and preserve ClassName' :
        `Decide whether to remove the saved ${type} line`;
    }
    change.reviewDelete = {lineId:match.lineId,annotations:cloneSyncData(annotations),relationship,representation:type};
  }
}

const REVIEW_CLASS_AXIOMS = {
  superClasses: ['SubClassOf','SuperClasses','SuperClass','Generalization','showSubclasses'],
  equivalentClasses: ['EquivalentClasses','EquivalentClasses','EquivalentClass','EquivalentClass','showEquivalentClasses'],
  disjointWith: ['DisjointClasses','DisjointClasses','DisjointClass','Disjoint','showDisjointClasses']
};
const reviewExpressionFields = {
  superClassExpressions:'superClasses',equivalentClassExpressions:'equivalentClasses',
  disjointClassExpressions:'disjointWith'
};

function reviewClassAxiomKey(kind, left, right) {
  if (!left || !right || same(left,right)) return null;
  if (kind==='EquivalentClasses') {
    // OWL complement is symmetric, including when saved as a Class row.
    const complement = (a,b)=>a[0]==='class' && b[0]==='expression' &&
      /^not <([^<>]+)>$/u.exec(b[1])?.[1];
    const other = complement(left,right) || complement(right,left);
    if (other) return reviewClassAxiomKey('ComplementOf',left[0]==='class'?left:right,['class',other]);
  }
  const operands = [JSON.stringify(left),JSON.stringify(right)];
  if (kind!=='SubClassOf') operands.sort();
  return JSON.stringify([kind,...operands]);
}

function reviewRestrictionOperands(raw,ontology) {
  if (!isAbsoluteIri(raw?.onProperty) || raw.raw) return [];
  const property = raw.inverse===true ? `inverse (<${raw.onProperty}>)` : `<${raw.onProperty}>`;
  const expressions = [];
  if (isAbsoluteIri(raw.someValuesFrom)) expressions.push(`some <${raw.someValuesFrom}>`);
  if (isAbsoluteIri(raw.allValuesFrom)) expressions.push(`only <${raw.allValuesFrom}>`);
  if (isAbsoluteIri(raw.onClass)) {
    for (const [field,operator] of [['qualifiedCardinality','exactly'],['minQualifiedCardinality','min'],
        ['maxQualifiedCardinality','max']]) {
      if (Number.isSafeInteger(raw[field])) expressions.push(`${operator} ${raw[field]} <${raw.onClass}>`);
    }
  }
  return expressions.map(text=>savedClassOperand(property+' '+text,ontology)).filter(Boolean);
}

function reviewAnnotationCells(row,prefixes) {
  const subs = row.subCompartments;
  const wrapper = subs?.Annotation;
  const cells = wrapper?.Annotation ?? wrapper;
  const plain = cell=>isRecord(cell) && Object.entries(cell).every(([key,value])=>
    ['input','value'].includes(key) && (value==null || typeof value==='string'));
  if (!isRecord(cells) || Object.keys(subs).length!==1 ||
      Object.hasOwn(wrapper,'Annotation') && Object.keys(wrapper).length!==1 ||
      Object.entries(cells).some(([field,cell])=>!['AnnotationType','Value','Language'].includes(field) || !plain(cell)))
    return null;
  const input = name=>cells[name]?.input ?? cells[name]?.value;
  if (!populatedRoot(row)) return [];
  const property = input('AnnotationType');
  const p = standardAnnotationIri(property) ?? associationNameIri(property,{...IMPLICIT_NAMESPACE_PREFIXES,...prefixes});
  const v = input('Value'), lang = input('Language');
  return isAbsoluteIri(p) && typeof v==='string' && v ? [{p,v,lang:lang?.replace(/^@/u,'') || null}] : null;
}

function reviewedClassTextRow(row,root,cell,diagram,operand) {
  const wrapper = row?.subCompartments?.[root];
  const cells = wrapper?.[root];
  const field = cells?.[cell];
  if (!isRecord(field) || !row.compartmentId || Object.keys(row.subCompartments).length!==1 ||
      Object.keys(wrapper).length!==1 ||
      Object.entries(field).some(([key,value])=>!['input','value'].includes(key) || value!=null && typeof value!=='string') ||
      Object.entries(cells).some(([name,value])=>name!==cell && name!=='Annotation' && populatedCells(value)) ||
      [field.input,field.value].some(text=>text && !same(savedClassOperand(text,diagram),operand))) return null;
  if (!populatedCells(cells.Annotation)) return [];
  return reviewAnnotationCells({subCompartments:{Annotation:cells.Annotation}},diagram.prefixes);
}

function reviewedClassLineRows(rows,line,diagram) {
  if (!Array.isArray(rows) || line.targetId || populatedCells(line.data)) return null;
  const restriction = line.elementTypeName==='Restriction';
  const fields = restriction ? ['Role','IsInverse','Some','Only','Multiplicity'] :
    line.elementTypeName==='ComplementOf' ? ['Label'] : [];
  const roots = new Set(), annotations = [];
  for (const row of rows) {
    if (row.name==='Annotation') {
      const decoded = reviewAnnotationCells(row,diagram.prefixes);
      if (!decoded) return null;
      annotations.push(...decoded);
    } else {
      if (!fields.includes(row.name) || roots.has(row.name) || populatedCells(row.subCompartments) ||
          [row.input,row.value].some(value=>value!=null && !['string','boolean','number'].includes(typeof value))) return null;
      if (row.name==='Label' && (row.subCompartments!=null ||
          [row.input,row.value].some(value=>!['','<<complementOf>>'].includes(value ?? '')))) return null;
      roots.add(row.name);
    }
  }
  return restriction && !roots.has('Role') ? null : annotations;
}

function reviewedClassAxiomRepresentations(diagram) {
  const graphics = objectOrEmpty(diagram._diagramElements);
  const items = Object.values(graphics);
  const {endpoints} = savedAnonymousClassRelations(diagram);
  // A duplicated named Class can still identify a competing placement, but
  // never authorizes removing it or another copy of its axiom.
  for (const graphic of items) {
    if (graphic.type!=='Box' || graphic.elementTypeName!=='Class' || endpoints.has(graphic.elementId)) continue;
    const candidate = classIriFromSemanticKey(graphic.candidateSemanticKey);
    if (candidate) endpoints.set(graphic.elementId,['class',candidate]);
  }
  const occurrences = new Map(), neighbors = new Map(), blocked = new Map();
  const unresolvedLines = new Map(), unresolvedRows = new Set();
  const restrictionKeys = new Map(), operandIds = new Map();
  const uniqueEndpoint = (id,operand)=>operand[0]!=='class' ||
    savedNamedBoxId(diagram,'Class','Class',operand[1])===id;
  const add = (key,placement)=>{
    if (!key) return;
    if (!occurrences.has(key)) occurrences.set(key,[]);
    occurrences.get(key).push(placement);
  };
  for (const [id,operand] of endpoints) {
    const key = JSON.stringify(operand);
    if (!operandIds.has(key)) operandIds.set(key,[]);
    operandIds.get(key).push(id);
    const named = operand[0]==='class';
    for (const [family,[kind,root,cell]] of Object.entries(REVIEW_CLASS_AXIOMS)) {
      if (!named && family==='equivalentClasses') continue; // This is the box definition.
      for (const row of storedClassRows(diagram,id,root)) {
        const text = storedClassCell(row,root,cell);
        const other = savedClassOperand(text,diagram);
        if (!other && populatedRoot(row)) unresolvedRows.add(JSON.stringify([id,family]));
        const key = reviewClassAxiomKey(kind,operand,other);
        if (!key) continue;
        const annotations = reviewedClassTextRow(row,root,cell,diagram,other);
        add(key,{mode:'row',id,root,compartmentId:row.compartmentId,text,annotations,
          family,operand:other,valid:named && uniqueEndpoint(id,operand) && annotations!==null});
      }
    }
  }
  for (const item of items) {
    for (const id of new Set([item.startElement,item.endElement,item.targetId].filter(Boolean))) {
      if (!neighbors.has(id)) neighbors.set(id,[]);
      neighbors.get(id).push(item);
    }
  }
  const restrictionOwners = projectExistingGraphicalRestrictionLines(diagram);
  for (const line of items) {
    const {elementId:id,elementTypeName:type,startElement:source,endElement:target} = line;
    if (line.type!=='Line') continue;
    const left = endpoints.get(source), right = endpoints.get(target);
    if (!left || !right) {
      for (const endpoint of new Set([source,target].filter(Boolean))) {
        if (!unresolvedLines.has(endpoint)) unresolvedLines.set(endpoint,[]);
        unresolvedLines.get(endpoint).push({type,source});
      }
      continue;
    }
    const rows = diagram._compartmentIndex?.[id]?.all;
    const annotations = reviewedClassLineRows(rows,line,diagram);
    const valid = annotations!==null && !neighbors.get(id)?.length &&
      uniqueEndpoint(source,left) && uniqueEndpoint(target,right) &&
      [source,target].every(endpoint=>!graphics[endpoint].targetId && storedClassRows(diagram,endpoint,'Name').length<=1);
    const placement = {mode:'line',id,type,source,target,annotations,valid};
    if (type==='Restriction') {
      const identity = restrictionLineIdentityFromKey(line.semanticKey ?? line.candidateSemanticKey);
      if (!identity) continue;
      const records = arrayOrEmpty(diagram.classes?.[identity.subjectIri]?.restrictions).filter(raw=>{
        const item = restrictionLineFromRecord(identity.subjectIri,raw,diagram,{},true);
        return item && restrictionGraphId(item)===restrictionGraphId(identity);
      });
      const parts = records.flatMap(raw=>reviewRestrictionOperands(raw,diagram));
      const compound = records.some(raw=>RESTRICTION_CARDINALITY_FIELDS.filter(field=>Number.isSafeInteger(raw[field]))
        .length + Number(!!raw.someValuesFrom) + Number(!!raw.allValuesFrom)!==1);
      const exact = parts.length===1 && !compound && restrictionOwners.result.has(restrictionGraphId(identity));
      const identityKey = restrictionGraphId(identity);
      if (!restrictionKeys.has(identityKey)) restrictionKeys.set(identityKey,new Set());
      for (const part of parts) {
        const key = reviewClassAxiomKey('SubClassOf',left,part);
        if (!key) continue;
        restrictionKeys.get(identityKey).add(key);
        add(key,{...placement,family:'superClasses',operand:part,restriction:identity,valid:valid && exact});
      }
    } else {
      const family = Object.keys(REVIEW_CLASS_AXIOMS).find(field=>REVIEW_CLASS_AXIOMS[field][3]===type);
      const kind = type==='ComplementOf' ? type : REVIEW_CLASS_AXIOMS[family]?.[0];
      if (!kind || type==='ComplementOf' && [left,right].some(value=>value[0]!=='class')) continue;
      add(reviewClassAxiomKey(kind,left,right),{...placement,family:family ?? 'equivalentClasses',
        valid:valid && (line.semanticKeyStatus==='unique' ||
          type!=='ComplementOf' && [left,right].some(value=>value[0]==='expression'))});
    }
  }
  const disjointGroups = savedDisjointClassGroups(diagram);
  const reviewLineTypes = {
    SubClassOf:['Generalization','Restriction'], EquivalentClasses:['EquivalentClass'],
    DisjointClasses:['Disjoint'], ComplementOf:['ComplementOf','EquivalentClass']
  };
  for (const [key,placements] of occurrences) {
    const [kind,a,b] = JSON.parse(key);
    const operands = [a,b].map(JSON.parse);
    const [left,right] = operands.map(operand=>operand[1]);
    const diagramGroups = kind==='EquivalentClasses' ? diagram.allEquivalentClasses :
      kind==='DisjointClasses' ? [...arrayOrEmpty(diagram.allDisjointClasses),...arrayOrEmpty(diagram._disjointForkGroups)] : [];
    const throughGroup = arrayOrEmpty(diagramGroups).some(group=>group.includes(left) && group.includes(right)) ||
      kind==='DisjointClasses' && disjointGroups.some(group=>group.operands.has(a) && group.operands.has(b));
    const hasFork = kind==='SubClassOf' && placements.some(p=>p.type!=='Restriction' &&
      (neighbors.get(p.source ?? p.id)?.some(line=>line.elementTypeName==='AssocToFork') ||
       neighbors.get(p.target)?.some(line=>line.elementTypeName==='GeneralizationToFork')));
    const matchingIds = [...(operandIds.get(a) ?? []),...(operandIds.get(b) ?? [])];
    const unclear = matchingIds.some(id=>unresolvedLines.get(id)?.some(line=>
      reviewLineTypes[kind].includes(line.type) && (kind!=='SubClassOf' || line.source===id))) ||
      placements.some(p=>[p.id,p.source,p.target].some(id=>unresolvedRows.has(JSON.stringify([id,p.family]))));
    if (operandIds.get(a)?.length>1 || operandIds.get(b)?.length>1)
      blocked.set(key,keepReviewBlocker('duplicate','More than one saved Class box matches an operand of this axiom.'));
    else if (throughGroup || hasFork)
      blocked.set(key,keepReviewBlocker('attachment',hasFork ?
        'A Class endpoint also participates in a HorizontalFork.' : 'The same axiom is also represented by a graphical group.',
        'Open the group or fork and compare its members with this axiom.'));
    else if (unclear)
      blocked.set(key,keepReviewBlocker('owner','A nearby line or compartment cannot be resolved as a Class axiom.'));
  }
  return {occurrences,blocked,restrictionKeys,operandIds};
}

function classAxiomReviewUnit(diagram,key,settings,policy,index) {
  const [kind,a,b] = JSON.parse(key);
  const operands = [a,b].map(JSON.parse);
  const {occurrences,blocked} = index ?? reviewedClassAxiomRepresentations(diagram);
  const placements = occurrences.get(key) ?? [];
  const lines = placements.filter(p=>p.mode==='line'), rows = placements.filter(p=>p.mode==='row');
  if (!placements.length) return null;
  const annotations = placements.flatMap(p=>p.annotations ?? []);
  const policies = [...(lines.length?[policy.missingRelationships]:[]),
    ...(rows.length || annotations.length?[policy.missingCompartmentRows]:[])];
  const representations = [...new Set(placements.map(p=>p.root ?? p.type))];
  const description = placements.map(p=>p.mode==='row'
    ? `${p.root} on ${storedClassRows(diagram,p.id,'Name')[0]?.input ?? p.id} - ${p.text}`
    : `${p.type} line`).join(' · ');
  const protectedBy = !policy.updateExistingElements ? 'Update existing elements' :
    lines.length && policy.missingRelationships==='keep' ? 'Relationships - Keep existing' :
      (rows.length || annotations.length) && policy.missingCompartmentRows==='keep' ? 'Compartments / rows - Keep existing' : null;
  const unsafeDiagram = blocked.has(key) || lines.length>1 ||
    new Set(rows.map(row=>row.id)).size!==rows.length || placements.some(p=>!p.valid);
  const hiddenSetting = !protectedBy && !unsafeDiagram && (
    settings.showClasses===false ? 'Show classes' :
    annotations.length && settings.showClassAnnotations===false ? 'Classes → Annotations' :
    placements.map(p=>{
      const show = REVIEW_CLASS_AXIOMS[p.family][4];
      const label = `Classes → ${humanField(p.family)}`;
      const expression = p.operand?.[0]==='expression' && normalizeClassExpression(p.operand[1],diagram,true);
      if (p.type!=='ComplementOf' && settings[show]===false) return label;
      if (p.type==='Restriction' && settings.showPropertyRestrictionsGraphically===false)
        return 'Show object property restrictions graphically';
      if ((p.type==='Restriction' || expression?.hasClassRestriction) && settings.showPropertyRestrictions===false)
        return 'Show property restrictions';
      if (p.mode==='line' && !['Restriction','ComplementOf'].includes(p.type) && settings[show+'Type_graph']===false)
        return label+' → Graphically';
      if (p.mode==='row' && p.operand?.[0]==='class' && settings[show+'Type_text']===false)
        return label+' → As text';
      if ((expression?.hasDataValue || expression?.useDatatypeNames) && settings.showDataProperties===false)
        return 'Show data properties';
      return null;
    }).find(Boolean));
  const reason = protectedBy ? 'The sync settings keep a saved representation or its annotations' :
    unsafeDiagram ? 'A saved representation, annotation, group, or attachment could not be verified' :
      hiddenSetting ? 'The import settings hide a saved representation or its annotations' : null;
  const policyBlocker = protectedBy ? reviewSyncSetting(protectedBy) : hiddenSetting ? reviewImportSetting(hiddenSetting) : null;
  return {kind,operands,lines,rows,annotations,representations,description,reason,policyBlocker,
    editable:policies.includes('review') && !reason};
}

// Reused immediately before sending the deletion unit to the server.
export function matchReviewedClassAxiom(diagram,key,settings,policy) {
  const index = reviewedClassAxiomRepresentations(diagram);
  const match = classAxiomReviewUnit(diagram,key,settings,policy,index);
  if (!match?.editable) return null;
  const endpoints = new Set([...match.rows.map(row=>row.id),...match.lines.flatMap(line=>[line.source,line.target]),
    ...match.operands.flatMap(operand=>index.operandIds.get(JSON.stringify(operand)) ?? [])]);
  return {...match,endpoints:[...endpoints]};
}

function uploadedClassAxiomKeys(ontology) {
  const keys = new Set();
  const add = (kind,a,b)=>keys.add(reviewClassAxiomKey(kind,a,b));
  for (const [iri,cls] of Object.entries(objectOrEmpty(ontology.classes))) {
    if (!isAbsoluteIri(iri)) continue;
    const left = ['class',iri];
    for (const [family,[kind]] of Object.entries(REVIEW_CLASS_AXIOMS)) {
      for (const target of arrayOrEmpty(cls[family]).filter(isAbsoluteIri)) add(kind,left,['class',target]);
      const field = Object.keys(reviewExpressionFields).find(field=>reviewExpressionFields[field]===family);
      for (const text of arrayOrEmpty(cls[field])) add(kind,left,savedClassOperand(text,ontology));
    }
    for (const iri of arrayOrEmpty(cls.complementOf).filter(isAbsoluteIri)) add('ComplementOf',left,['class',iri]);
    for (const raw of arrayOrEmpty(cls.restrictions)) {
      for (const operand of reviewRestrictionOperands(raw,ontology)) add('SubClassOf',left,operand);
      const fallback = raw?.fallbackExpression ?? raw?.text;
      if (fallback) add('SubClassOf',left,savedClassOperand(fallback,ontology));
    }
  }
  for (const record of arrayOrEmpty(ontology.anonymousClassAxioms)) {
    const kind = {[RDFS+'subClassOf']:'SubClassOf',[OWL+'equivalentClass']:'EquivalentClasses',
      [OWL+'disjointWith']:'DisjointClasses'}[record.statement?.[1]];
    if (kind && record.operands?.length===2)
      add(kind,...record.operands.map(value=>value.iri?['class',value.iri]:savedClassOperand(value.text,ontology)));
  }
  for (const [field,kind] of [['allEquivalentClasses','EquivalentClasses'],['allDisjointClasses','DisjointClasses']]) {
    const groups = arrayOrEmpty(ontology[field]);
    for (const group of groups) {
      for (const pair of disjointMemberPairs(arrayOrEmpty(group).filter(isAbsoluteIri)))
        add(kind,...JSON.parse(pair).map(iri=>['class',iri]));
    }
  }
  return keys;
}

function markClassAxiomReviews(ctx,result) {
  const {oldOntology:diagram,newOntology:upload,parameters,importSettings:settings} = ctx;
  if (![parameters.missingRelationships,parameters.missingCompartmentRows].includes('review') ||
      !diagram._diagramElements || !diagram._compartmentIndex) return;
  const index = reviewedClassAxiomRepresentations(diagram);
  const quadSource = Array.isArray(upload.sourceRdfQuads);
  const incomplete = arrayOrEmpty(upload.unprocessedAxioms).length ||
    !annotationDatasetIsSingleGraph(arrayOrEmpty(upload.sourceRdfQuads)) ||
    arrayOrEmpty(upload.sourceRdfQuads).some(q=>q.predicate?.value===OWL+'imports');
  const incoming = uploadedClassAxiomKeys(upload);
  const related = new Map(), annotationRemovals = new Map(), editedRows = new Set();
  for (const change of result.changes) {
    if (change.operation==='update' && change.newValue?.compartmentId) editedRows.add(change.newValue.compartmentId);
    if (change.operation==='remove' && change.field==='axiomAnnotation' && change.oldValue?.target?.elementId) {
      const id = change.oldValue.target.elementId;
      if (!annotationRemovals.has(id)) annotationRemovals.set(id,[]);
      annotationRemovals.get(id).push(change);
    }
    if (change.operation!=='remove' || change.bucket!=='classes') continue;
    const {field,iri,oldValue:value} = change;
    const family = reviewExpressionFields[field] ?? field;
    const kind = REVIEW_CLASS_AXIOMS[family]?.[0] ?? (field==='complementOf'?'ComplementOf':null);
    const left = iri && ['class',iri];
    const keys = field==='restrictionLine' ? [...(index.restrictionKeys.get(restrictionGraphId(value)) ?? [])] :
      kind ? [Array.isArray(value)?reviewClassAxiomKey(kind,...value.map(iri=>['class',iri])) :
        reviewClassAxiomKey(kind,left,savedClassOperand(value?.text ?? (isAbsoluteIri(value)?'<'+value+'>':null),diagram))] : [];
    for (const key of keys.filter(Boolean)) {
      if (!related.has(key)) related.set(key,[]);
      related.get(key).push(change);
    }
  }

  const covered = new Set(), handled = new Set();
  for (const [key,placements] of index.occurrences) {
    const changes = related.get(key) ?? [];
    const unit = classAxiomReviewUnit(diagram,key,settings,parameters,index);
    // Standalone named Generalization already has its own verified Review path.
    if (placements.length===1 && placements[0].type==='Generalization') continue;
    const named = unit.operands.filter(operand=>operand[0]==='class').map(operand=>operand[1]);
    const retained = incoming.has(key);
    const synthetic = !changes.length;
    const pureAnonymousLine = unit.lines.length && unit.operands.some(operand=>operand[0]==='expression') &&
      unit.lines.every(line=>['EquivalentClass','Disjoint'].includes(line.type));
    const differenceKnown = !synthetic || (quadSource && (pureAnonymousLine || unit.rows.length && !unit.lines.length &&
      unit.rows.every(row=>row.root==='SuperClasses' && row.operand?.[0]==='expression' &&
        normalizeClassExpression(row.text,diagram,true)?.restrictionPropertyIri &&
        !normalizeClassExpression(row.text,diagram))));
    if (!differenceKnown || changes.some(change=>handled.has(change)) ||
        (retained && synthetic)) continue;
    if (retained) {
      changes.forEach(change=>covered.add(change));
      continue;
    }
    // A group owns its complete axiom. Incoming group projections and changes
    // of an entire Class are handled by their existing rules.
    const endpointsRetained = named.every(iri=>upload.classes?.[iri]);
    if (!endpointsRetained && synthetic) continue;
    const changedRestriction = unit.lines.some(line=>line.restriction && (!upload.objectProperties?.[line.restriction.propertyIri] ||
      restrictionAxiomStillPresent(upload,line.restriction)));
    const competingChange = unit.rows.some(row=>editedRows.has(row.compartmentId));
    const unsafe = incomplete || !endpointsRetained || changedRestriction || competingChange ||
      changes.some(change=>change.reason && ![
        'Replacing or removing a textual Class axiom needs both missing Relationships and missing Compartment rows set to Delete'
      ].includes(change.reason) && !change.reviewDelete);
    const needsChoice = unit.editable || unit.reason || unsafe;
    if (!needsChoice) continue;
    const annotations = unit.annotations;
    const label = {SubClassOf:'subclass axiom',EquivalentClasses:'equivalent classes',
      DisjointClasses:'disjoint classes',ComplementOf:'complement'}[unit.kind];
    const title = 'Remove '+label+': '+
      unit.operands.map(operand=>operand[1]).join(unit.kind==='SubClassOf'?' → ':' ↔ ');
    const entry = changes[0] ?? ctx.add({operation:'remove',category:'relationship',bucket:'classes',
      iri:named[0],field:'classAxiom',title});
    entry.classAxiomReview = {kind:unit.kind,operands:unit.operands};
    entry.status = 'review';
    entry.requestedPolicy = 'review';
    entry.title = title;
    entry.description = unit.description;
    entry.reason = unsafe ? 'The uploaded axiom, its endpoints, or a competing edit could not be verified' :
      unit.reason ?? 'Decide whether to remove all saved representations of this axiom';
    delete entry.reviewDelete;
    if (!unsafe && unit.editable) entry.reviewDelete = {
      classAxiom:{key,rows:unit.rows.map(row=>row.compartmentId),lines:unit.lines.map(line=>line.id)},
      annotations,representations:unit.representations
    };
    if (!entry.reviewDelete) {
      const byType = new Map();
      for (const line of unit.lines) {
        if (!byType.has(line.type)) byType.set(line.type,[]);
        byType.get(line.type).push(diagram._diagramElements[line.id]);
      }
      entry.reviewBlocker = (incomplete && reviewSourceBlocker(upload)) ||
        [...byType].map(([type,lines])=>savedLineBlocker(diagram,lines,type)).find(Boolean) ||
        index.blocked.get(key) ||
        (competingChange && keepReviewBlocker('replacement','A second planned edit changes the same saved compartment.')) ||
        (unit.rows.length && unit.lines.length && parameters.missingCompartmentRows==='keep' &&
          keepReviewBlocker('text','The line also has a textual copy protected by Compartments / rows - Keep existing.')) ||
        unit.policyBlocker ||
        (!endpointsRetained && keepReviewBlocker('owner','An endpoint of this saved Class axiom is missing from the upload.')) ||
        (changedRestriction && keepReviewBlocker('replacement','The restriction’s property or another form of the axiom still needs verification.'));
    }
    handled.add(entry);
    for (const change of changes.slice(1)) covered.add(change);
    for (const line of unit.lines)
      for (const change of annotationRemovals.get(line.id) ?? []) covered.add(change);
  }
  result.changes = result.changes.filter(change=>!covered.has(change));
}

function anonymousSubclassLineHidden(settings, expression) {
  return ['showClasses','showSubclasses','showSubclassesType_graph',
    ...(expression?.restriction ? ['showPropertyRestrictions'] : []),
    ...(expression?.dataValue ? ['showDataProperties'] : [])].find(name=>settings[name]===false);
}

function diffAnonymousSubclassLines(ctx) {
  const {oldOntology:diagram,newOntology:upload,importSettings:settings} = ctx;
  if (!Array.isArray(upload.sourceRdfQuads) || !diagram._diagramElements || !diagram._compartmentIndex) return;
  const relations = savedAnonymousClassRelations(diagram);
  const evidence = anonymousClassAxiomEvidence(upload,diagram,relations);
  const sameGraph = annotationDatasetIsSingleGraph(upload.sourceRdfQuads);
  const desired = new Map(), uncertainSuperclasses = new Set(), uncertainExpressions = new Set();
  const report = (operation,value,uncertain,keep) => ctx.add({
    category:'relationship',bucket:'classes',field:'anonymousSubclassLine',iri:value.superclassIri,
    operation,uncertain,keep,title:`${value.expression ?? 'Unnamed Class'} SubClassOf ${value.superclassIri}`,
    ...(operation==='add' ? {newValue:value} : {oldValue:value})
  });
  for (const record of arrayOrEmpty(upload.anonymousClassAxioms)) {
    if (record.statement?.[1]!==RDFS+'subClassOf' || record.operands?.[0]?.iri) continue;
    const [source,target] = record.operands ?? [];
    const match = evidence('SubClassOf',record);
    const state = match?.key && target?.iri && savedAnonymousSubclassLine(diagram,match.key,relations);
    if (!state?.sourceId || !state.targetId) {
      if (target?.iri) uncertainSuperclasses.add(target.iri);
      else {
        const expression = normalizeClassExpression(source?.text,upload,true);
        if (expression) uncertainExpressions.add(expression.text);
      }
    }
    if (!target?.iri) continue;
    if (!state) {
      report('add',{expression:source?.text,superclassIri:target.iri},
        'The uploaded unnamed Class definition cannot be verified in the saved diagram',
        anonymousSubclassLineHidden(settings) && 'Graphical subclasses are hidden by import settings');
      continue;
    }
    if (!desired.has(state.key)) desired.set(state.key,{state,match,count:0});
    desired.get(state.key).count++;
  }
  for (const {state,match,count} of desired.values()) {
    if (state.placements.graph===1 || state.placements.text===1) continue;
    const uncertainty = count!==1 || state.ambiguous || state.placements.text>1
      ? 'The unnamed Class, superclass, or subclass representation is ambiguous'
      : !state.sourceId || !state.targetId ? 'The uploaded axiom needs a new or changed Class definition or an unavailable superclass'
        : state.fork ? 'The Class endpoints participate in a HorizontalFork' : null;
    report('add',{...state,restriction:match.restriction,dataValue:match.dataValue},uncertainty,
      anonymousSubclassLineHidden(settings,match) && 'Graphical subclasses are hidden by import settings');
  }
  const obsolete = [...relations.subclassLines.keys()].filter(key=>!desired.has(key))
    .map(key=>savedAnonymousSubclassLine(diagram,key,relations)).filter(Boolean);
  const uncertainDefinitions = new Set(obsolete.filter(state=>uncertainSuperclasses.has(state.superclassIri))
    .map(state=>state.expression));
  for (const state of obsolete) {
    const expression = normalizeClassExpression(state.expression,diagram,true);
    const display = {restriction:expression?.hasClassRestriction,dataValue:expression?.hasDataValue};
    const uncertainty = !sameGraph || uncertainDefinitions.has(state.expression) ||
        uncertainExpressions.has(state.expression)
      ? 'The upload may change the unnamed Class definition or its representation'
      : state.ambiguous || !state.sourceId || !state.targetId || !state.lineId || state.placements.text
        ? 'The exact subclass Generalization has competing graphical or textual owners'
        : state.fork || state.dependent || state.unknownRows
          ? 'The Generalization has a fork, an attachment, or unrecognized compartment data' : null;
    const hidden = anonymousSubclassLineHidden(settings,display) ||
      (state.annotated && settings.showClassAnnotations===false);
    report('remove',{...state,...display},uncertainty,hidden && 'Import settings preserve the line or its annotations');
  }
}

export function savedAnonymousSubclassAnnotationOwner(diagram, relationKey, relations = savedAnonymousClassRelations(diagram)) {
  if (relations.placements.get(relationKey)?.graph!==1) return null;
  const owner = diagram?._anonymousSubclassAnnotationRows?.[relations.subclassLines.get(relationKey)];
  return owner && !owner.ambiguous ? owner : null;
}

export function anonymousClassAxiomEvidence(ontology, diagram, relations = savedAnonymousClassRelations(diagram)) {
  const singleGraph = annotationDatasetIsSingleGraph(arrayOrEmpty(ontology.sourceRdfQuads));
  return (kind,record) => {
    if (!singleGraph || record?.operands?.length!==2) return null;
    const operands = record.operands.map(value=>value.iri
      ? isAbsoluteIri(value.iri) && !ontology.dataTypes?.[value.iri] && {identity:['class',value.iri]}
      : normalizeClassExpression(value.text,ontology,true));
    if (operands.some(value=>!value)) return null;
    const key = anonymousClassRelationKey(kind,...operands.map(value=>value.identity ?? ['expression',value.text]));
    return {key,placements:relations.placements.get(key),restriction:operands.some(value=>value.hasClassRestriction),
      dataValue:operands.some(value=>value.hasDataValue)};
  };
}

// Source blank node labels associate a reification with an asserted triple
// in the upload only. Both saved operands identify the graphical line.
export function anonymousSubclassAnnotationClaims(ontology, diagram) {
  if (!ontology.anonymousClassAxioms?.length) return new Map();
  const relations = savedAnonymousClassRelations(diagram);
  const evidence = anonymousClassAxiomEvidence(ontology,diagram,relations);
  const claims = [];
  const count = new Map();
  for (const record of arrayOrEmpty(ontology.anonymousClassAxioms)) {
    if (record.statement?.[1]!==RDFS+'subClassOf') continue;
    const match = evidence('SubClassOf',record);
    const owner = match && savedAnonymousSubclassAnnotationOwner(diagram,match.key,relations);
    if (!owner) continue;
    claims.push([JSON.stringify(record.statement),{...match,owner}]);
    count.set(match.key,(count.get(match.key) ?? 0)+1);
  }
  return new Map(claims.filter(([,claim])=>count.get(claim.key)===1));
}

/** Index asserted anonymous class expressions by their exact source
 * statement. Blank-node identifiers are only used inside this upload. */
export function anonymousClassAssertionIndex(ontology) {
  const byIndividual = new Map(), statements = new Map();
  const key = (iri,node,graph)=>JSON.stringify([iri,node,graph ?? '']);
  const parsed = new Map(arrayOrEmpty(ontology.anonymousClassAssertions).map(item=>
    [key(item.iri,item.node,item.graph),item]));
  const singleGraph = annotationDatasetIsSingleGraph(arrayOrEmpty(ontology.sourceRdfQuads));
  const add = (iri,node,graph,targetIri,text) => {
    const normalized = singleGraph && normalizeClassExpression(text,ontology,true);
    const record = {targetIri,text,canonical:normalized?.text ?? null,useDatatypeNames:normalized?.useDatatypeNames,
      hasValueOrSelf:normalized?.hasValueOrSelf,hasDataValue:normalized?.hasDataValue,
      inverseRestriction:normalized?.inverseRestriction};
    if (!byIndividual.has(iri)) byIndividual.set(iri,[]);
    byIndividual.get(iri).push(record);
    statements.set(key(iri,node,graph),record);
  };
  if (Array.isArray(ontology.sourceRdfQuads)) {
    for (const {subject,predicate,object,graph} of ontology.sourceRdfQuads) {
      if (predicate?.value!==RDF+'type' || object?.termType!=='BlankNode' ||
          !['NamedNode','BlankNode'].includes(subject?.termType)) continue;
      const iri = subject.termType==='BlankNode' ? '_:'+subject.value : subject.value;
      if (subject.termType==='BlankNode' && !ontology.individuals?.[iri]) continue;
      const explicit = parsed.get(key(iri,object.value,graph?.value));
      const target = explicit?.targetIri ?? '_:'+object.value;
      const cls = ontology.classes?.[target];
      add(iri,object.value,graph?.value,cls && target,explicit ? explicit.text :
        cls?.prefixed==='' ? cls.equivalentClassExpressions?.[0] : null);
    }
  } else {
    for (const [iri,individual] of Object.entries(objectOrEmpty(ontology.individuals))) {
      for (const target of arrayOrEmpty(individual.types).filter(type=>typeof type==='string' && type.startsWith('_:'))) {
        const cls = ontology.classes?.[target];
        add(iri,target.slice(2),'',target,cls?.prefixed==='' ? cls.equivalentClassExpressions?.[0] : null);
      }
    }
  }
  return {byIndividual,statement:(iri,node,graph)=>statements.get(key(iri,node,graph))};
}

function anonymousAssertionTextVisible(settings) {
  const graph = settings.showClasses!==false && settings.showClassAssertionsType_graph===true;
  return settings.showIndividuals!==false && settings.showIndividualsType_object!==false &&
    settings.showIndividualClassAssertions!==false &&
    (settings.showClassAssertionsType_text!==false || graph && settings.showClassAssertionsGraphicsKeepText===true);
}

function anonymousAssertionState(records) {
  const resolved = new Map(records.filter(item=>item.canonical).map(item=>[item.canonical,item]));
  return {record:resolved.size===1 ? resolved.values().next().value : null,
    incomplete:resolved.size>1 || records.some(item=>!item.canonical)};
}

function valueRestrictionHidden(expression,settings) {
  return ((expression?.hasValueOrSelf || expression?.inverseRestriction) && settings.showPropertyRestrictions===false) ||
    (expression?.hasDataValue && settings.showDataProperties===false);
}

function verifiedUploadedClassAssertions(ontology, iri, incompleteSource, namedTypes = [], anonymousTypes = []) {
  if (!Array.isArray(ontology.sourceRdfQuads) || incompleteSource || arrayOrEmpty(ontology.unprocessedAxioms).length)
    return false;
  const asserted = ontology.sourceRdfQuads.filter(quad=>quad.subject?.termType==='NamedNode' && quad.subject.value===iri &&
    quad.predicate?.value===RDF+'type' && !(quad.object?.termType==='NamedNode' && quad.object.value===OWL+'NamedIndividual'));
  const named = asserted.filter(quad=>quad.object?.termType==='NamedNode' && isAbsoluteIri(quad.object.value));
  const anonymousCount = asserted.filter(quad=>quad.object?.termType==='BlankNode').length;
  return asserted.length===named.length+anonymousCount && anonymousCount===anonymousTypes.length &&
    anonymousTypes.every(Boolean) && new Set(anonymousTypes).size===anonymousCount &&
    same(uniqueSorted(named.map(quad=>quad.object.value)),namedTypes);
}

function planClassNameAssertion(ctx,iri,before,after) {
  const {oldOntology,newOntology,importSettings,parameters} = ctx;
  const incoming = ctx.anonymousAssertions.byIndividual.get(iri) ?? [];
  const graphical = arrayOrEmpty(oldOntology._anonymousInstanceOf).filter(owner=>owner.iri===iri);
  if (!incoming.length && !before.classNameExpression && !graphical.length) return false;
  if (objectListEnabled(importSettings) || !isAbsoluteIri(iri)) return false;
  const oldNamed = uniqueSorted(arrayOrEmpty(before.types).filter(isAbsoluteIri));
  const newNamed = uniqueSorted(arrayOrEmpty(after.types).filter(isAbsoluteIri));
  if (incoming.length && !before.classNameExpression && !graphical.length) {
    const namedOperands = incoming.map(record=>namedClassNameTypes(record.canonical,ctx.newOntology));
    if (namedOperands.every(Boolean) && same(oldNamed,uniqueSorted([...newNamed,...namedOperands.flat()]))) return true;
  }
  const previous = normalizeClassExpression(before.classNameExpression,oldOntology,true);
  const desired = anonymousAssertionState(incoming);
  const currentGraphs = graphical.map(owner=>normalizeClassExpression(owner.text,oldOntology,true));
  if ([previous,desired.record,...currentGraphs].some(expression=>valueRestrictionHidden(expression,importSettings))) return true;
  const graphExpressions = currentGraphs.map(expression=>expression?.text);
  const incomingExpressions = incoming.map(record=>record.canonical);
  const graphSet = new Set(graphExpressions), incomingSet = new Set(incomingExpressions);
  const comparableGraphs = !before.classNameExpression && graphical.length>0 &&
    graphExpressions.every(Boolean) && graphSet.size===graphical.length &&
    incomingExpressions.every(Boolean) && incomingSet.size===incoming.length &&
    incomingExpressions.every(expression=>graphSet.has(expression));
  const missingGraphs = graphical.filter((_owner,index)=>!incomingSet.has(graphExpressions[index]));
  const oldText = previous?.text ?? null;
  const newText = desired.record?.canonical ?? null;
  const namesMatch = same(oldNamed,newNamed);
  const sameText = !!oldText && oldText===newText && graphExpressions.every(expression=>expression===newText);
  const sameGraphic = comparableGraphs && !missingGraphs.length;
  if (namesMatch && (sameGraphic || !desired.incomplete && sameText)) return false;
  if (!parameters.updateExistingElements || importSettings.showIndividuals===false ||
      importSettings.showIndividualsType_object===false || importSettings.showIndividualClassAssertions===false) return true;

  const incompleteSource = !annotationDatasetIsSingleGraph(arrayOrEmpty(newOntology.sourceRdfQuads)) ||
    arrayOrEmpty(newOntology.sourceRdfQuads).some(quad=>quad.predicate?.value===OWL+'imports');
  const additions = incoming.filter(record=>!graphSet.has(record.canonical));
  if (additions.length && namesMatch && !before.classNameExpression && !anonymousAssertionTextVisible(importSettings) &&
      importSettings.showClasses!==false && importSettings.showClassAssertionsType_graph===true && !missingGraphs.length) {
    const complete = verifiedUploadedClassAssertions(newOntology,iri,incompleteSource,newNamed,incomingExpressions) &&
      graphSet.size===graphical.length;
    for (const added of additions) {
      if (valueRestrictionHidden(added,importSettings)) continue;
      const match = complete &&
        savedAnonymousInstanceOfLine(oldOntology,iri,importSettings,null,added.canonical);
      const change = ctx.add({operation:'add',category:'relationship',bucket:'individuals',iri,field:'anonymousInstanceOfLine',
        title:`Add InstanceOf assertion for ${namedEntity(iri,newOntology,oldOntology)}`,
        description:added.text,newValue:match || {},
        uncertain:!complete ? 'The complete incoming class assertions could not be verified' :
          !match ? 'The existing Object and a unique unnamed Class could not be verified' : null});
      if (additions.length>1 && match && change.status==='planned') {
        change.status = 'review';
        change.reason = 'Choose whether to add this line to the matched Class';
        change.reviewAdd = true;
      }
    }
    return true;
  }

  const boxKey = JSON.stringify(['OWLGrEd',1,'Individual',iri]);
  const elementId = oldOntology._semanticIndex?.[boxKey];
  const index = oldOntology._compartmentIndex?.[elementId];
  const rows = arrayOrEmpty(index?.byName?.ClassName).map(id=>index?.byId?.[id]);
  const [row] = rows;
  const graphLines = Object.values(objectOrEmpty(oldOntology._diagramElements)).filter(graphic=>
    graphic.elementTypeName==='InstanceOf' && elementId &&
    (graphic.startElement===elementId || graphic.endElement===elementId));
  const graphNamed = graphLines.map(line=>line.startElement===elementId && line.semanticKeyStatus==='unique'
    ? associationClassIri(oldOntology,line.endElement) : null);
  if (!graphical.length && sameText && !desired.incomplete && importSettings.showClassAssertionsType_graph===true &&
      graphNamed.every(Boolean) && same(graphNamed.slice().sort(),oldNamed) &&
      newNamed.every(iri=>oldNamed.includes(iri)) && newNamed.length<oldNamed.length &&
      verifiedUploadedClassAssertions(newOntology,iri,incompleteSource,newNamed,incomingExpressions) &&
      oldNamed.filter(iri=>!newNamed.includes(iri)).every(target=>newOntology.classes?.[target])) {
    ctx.retainedClassNames.set(iri,oldText);
    return false;
  }
  if (!anonymousAssertionTextVisible(importSettings) && !graphical.length &&
      !(graphLines.length && !namesMatch)) return true;
  const slot = row?.input ?? String(row?.value ?? '').replace(/^:\s+/u,'');
  const rowMatches = typeof slot==='string' && (!slot.trim() || !!oldText &&
    normalizeClassExpression(slot,oldOntology,true)?.text===oldText);
  if (graphical.length && !before.classNameExpression && (!incoming.length || comparableGraphs && missingGraphs.length)) {
    const complete = verifiedUploadedClassAssertions(newOntology,iri,incompleteSource,newNamed,incomingExpressions);
    for (const selected of missingGraphs) {
      const match = namesMatch && complete && comparableGraphs &&
        savedAnonymousInstanceOfLine(oldOntology,iri,importSettings,selected.elementId);
      const annotationsHidden = match?.annotated && importSettings.showIndividualAnnotations===false;
      const change = ctx.add({operation:'remove',category:'relationship',bucket:'individuals',iri,field:'anonymousInstanceOfLine',
        title:`Remove InstanceOf assertion for ${namedEntity(iri,newOntology,oldOntology)}`,
        description:selected.text,oldValue:match || {},
        uncertain:!complete ? 'The complete incoming class assertions could not be verified' :
          !namesMatch ? 'Other named class assertions also changed in the upload' :
          !match ? 'No unique direct InstanceOf line with an independently verified unnamed Class was found' :
          annotationsHidden ? 'The import settings keep the InstanceOf annotations' : null});
      if (match && !annotationsHidden && change.status==='review' && change.graphical.status!=='ambiguous') {
        const {annotations,...relationship} = match;
        change.reviewDelete = {lineId:match.lineId,annotations:cloneSyncData(annotations),relationship,representation:'InstanceOf'};
      }
    }
    return true;
  }
  const uncertain = desired.incomplete ? 'The upload does not resolve to one supported anonymous class assertion' :
    !namesMatch || graphical.length || graphNamed.some(iri=>!iri) ||
      newNamed.some(iri=>!graphNamed.includes(iri)) ? 'The change would affect other or graphical class assertions' :
    !elementId || !index || rows.length>1 || !rowMatches || populatedCells(row?.subCompartments)
      ? 'Object.ClassName could not be matched as a single anonymous assertion' :
    oldText && incompleteSource ? 'The complete incoming class assertions could not be verified' : null;
  const operation = before.classNameExpression || graphical.length
    ? incoming.length ? 'update' : 'remove' : 'add';
  const value = {elementId,compartmentId:row?.compartmentId ?? null,previous:oldText,
    graphLineIds:graphLines.map(line=>line.elementId).sort()};
  const oldValue = {...value,text:before.classNameExpression,canonical:oldText};
  const newValue = {...value,text:desired.record?.text,canonical:newText,useDatatypeNames:desired.record?.useDatatypeNames};
  const change = ctx.add({operation,category:'compartment',bucket:'individuals',iri,field:'classNameExpression',
    title:`${operation==='add' ? 'Add' : operation==='remove' ? 'Remove' : 'Update'} ClassName expression for ${namedEntity(iri,newOntology,oldOntology)}`,
    ...(operation==='remove' && before.classNameExpression ? {description:before.classNameExpression} : {}),
    ...(operation!=='add' ? {oldValue} : {}),
    ...(operation!=='remove' ? {newValue} : {}),uncertain});
  if (operation==='remove' && change.status==='review' && change.requestedPolicy==='review' && !uncertain) {
    const completeSource = verifiedUploadedClassAssertions(newOntology,iri,incompleteSource);
    const match = completeSource && savedAnonymousClassNameAssertion(oldOntology,iri,oldText,importSettings);
    if (match) {
      change.reason = 'Decide whether to clear the saved ClassName expression';
      change.reviewDelete = {className:match,annotations:[],representation:'ClassName'};
    } else change.reason = completeSource ? 'No unique textual owner of this ClassName expression could be verified' :
      'The complete incoming class assertions could not be verified';
  }
  if (operation==='update' && change.status==='review' && change.requestedPolicy==='review' && !uncertain &&
      oldText && newText && oldText!==newText &&
      verifiedUploadedClassAssertions(newOntology,iri,incompleteSource,newNamed,incomingExpressions)) {
    const match = savedAnonymousClassNameAssertion(oldOntology,iri,oldText,importSettings,newNamed.length>0);
    if (match) {
      change.description = `${before.classNameExpression} → ${desired.record.text}`;
      change.reason = 'Decide whether to replace the saved ClassName expression';
      change.reviewReplace = {...match,replacement:newValue};
    }
  }
  return true;
}

const connectedOwnerKey = (bucket,iri) => JSON.stringify([bucket,iri]);

function textualAnnotations(ctx,bucket,iri,entity) {
  const routed = ctx.connectedProperties.get(connectedOwnerKey(bucket,iri));
  return effectiveAnnotations(entity).filter(row=>!routed?.has(row.p));
}

function diffConnectedAnnotations(ctx) {
  const {oldOntology,newOntology,importSettings} = ctx;
  const records = arrayOrEmpty(oldOntology._connectedAnnotations);
  const oldOwners = new Map(), sourceRows = new Map();
  const quads = newOntology.sourceRdfQuads;
  for (const record of records) {
    if (record.ambiguous) ctx.note('CONNECTED_ANNOTATION_REVIEW','An Annotation box or Connector has an ambiguous Class or Individual target.',
      record.iri);
    const key = connectedOwnerKey(record.bucket,record.iri);
    if (!oldOwners.has(key)) oldOwners.set(key,[]);
    oldOwners.get(key).push(record);
  }
  for (const quad of arrayOrEmpty(quads)) {
    if (quad.subject?.termType!=='NamedNode') continue;
    const iri = quad.subject.value;
    if (!newOntology.classes?.[iri] && !newOntology.individuals?.[iri]) continue;
    if (!sourceRows.has(iri)) sourceRows.set(iri,[]);
    sourceRows.get(iri).push(quad);
  }
  const rdfIncomplete = !Array.isArray(quads) || arrayOrEmpty(newOntology.unprocessedAxioms).length>0 ||
    arrayOrEmpty(quads).some(q=>q.predicate?.value===OWL+'imports');
  for (const bucket of ['classes','individuals']) {
    for (const [iri,entity] of Object.entries(objectOrEmpty(newOntology[bucket]))) {
      if (!isAbsoluteIri(iri)) continue;
      const key = connectedOwnerKey(bucket,iri);
      const old = oldOwners.get(key) ?? [];
      const before = oldOntology[bucket]?.[iri];
      const text = effectiveAnnotations(before);
      const incoming = effectiveAnnotations(entity);
      const raw = sourceRows.get(iri) ?? [];
      const discoveredProperties = raw.map(row=>row.predicate.value).filter(property=>
        newOntology.annotationProperties?.[property] || [RDFS+'label',RDFS+'comment'].includes(property));
      const properties = new Set([...old.map(row=>row.p),...incoming.map(row=>row.p),...discoveredProperties].filter(Boolean));
      const routed = new Set();
      ctx.connectedProperties.set(key,routed);
      for (const p of properties) {
        const boxes = old.filter(row=>row.p===p);
        const inline = text.filter(row=>row.p===p);
        const ambiguousBox = old.some(row=>!row.p) || boxes.some(row=>row.ambiguous);
        const visible = connectedAnnotationVisible(bucket,importSettings,boxes.length>0 || ambiguousBox);
        if (!boxes.length && !ambiguousBox && (!visible || inline.length)) continue;
        const projected = incoming.filter(row=>row.p===p);
        const retypedProperty = !newOntology.annotationProperties?.[p] &&
          !!(newOntology.objectProperties?.[p] || newOntology.dataProperties?.[p]);
        const terms = retypedProperty ? [] : raw.filter(row=>row.predicate.value===p);
        const termsFromProjection = projected.map(row=>row.iri
          ? {termType:'NamedNode',value:row.iri}
          : {termType:'Literal',value:row.v,language:row.lang,datatype:row.dt});
        const source = Array.isArray(quads) ? terms.map(row=>row.object) : termsFromProjection;
        const values = source.map(connectedAnnotationTerm);
        // Keep the existing dedicated Comment representation when selected.
        if (!boxes.length && !ambiguousBox && bucket==='classes' && p===RDFS+'comment' &&
            importSettings.showClassAnnotationsEnableSpecComments!==false &&
            values.every(term=>term?.termType==='Literal' && !term.language && term.datatype==='http://www.w3.org/2001/XMLSchema#string')) continue;
        routed.add(p);
        if (!visible) continue;
        const normalized = new Map(values.filter(Boolean).map(term=>[connectedAnnotationIdentity(term),term]));
        const current = new Map(boxes.map(box=>[connectedAnnotationIdentity(box.annotation),box]));
        const additions = [...normalized].filter(([id])=>!current.has(id)).map(([,value])=>value);
        const removals = boxes.filter(box=>!normalized.has(connectedAnnotationIdentity(box.annotation)));
        const uncertain = (retypedProperty && boxes.length) || ambiguousBox || current.size!==boxes.length || (newOntology.classes?.[iri] && newOntology.individuals?.[iri])
          ? 'The Annotation box, target or Connector is ambiguous'
          : inline.length && (additions.length || removals.length)
            ? 'The Annotation property is represented in both a connected box and a textual compartment'
            : new Set(terms.map(row=>JSON.stringify(row.graph ?? null))).size>1
              ? 'Annotation values from multiple RDF graphs need Review'
              : values.includes(null) ? 'An uploaded RDF value cannot be represented in a connected Annotation'
              : removals.length && rdfIncomplete ? 'The uploaded RDF may be incomplete'
              : removals.length && additions.length && (removals.length!==1 || additions.length!==1)
                ? 'Several changed values cannot be matched to the existing Annotation boxes' : null;
        const operation = (op,annotation,oldBox,reason) => ctx.add({
          category:'annotation',field:'connectedAnnotation',bucket,iri,operation:op,
          title:(op==='repair' ? 'Repair Annotation Connector on ' : 'Connected annotation on ')+
            namedEntity(iri,newOntology,oldOntology)+' · '+
            rowTitle('annotations',{p,v:annotation?.value,lang:annotation?.language},newOntology),
          uncertain:reason,
          ...(oldBox ? {oldValue:{p,annotation:oldBox.annotation,boxId:oldBox.boxId,
            targetId:oldBox.targetId,connectorId:oldBox.connectorId}} : {}),
          ...(annotation ? {newValue:{p,annotation,newTarget:!before,existingProperty:boxes.length>0}} : {})
        });
        if (uncertain) {
          if (additions.length || removals.length || values.includes(null) || ambiguousBox)
            operation('update',additions[0] ?? normalized.values().next().value,removals[0] ?? boxes[0],uncertain);
          continue;
        }
        if (removals.length && additions.length) operation('update',additions[0],removals[0]);
        else {
          for (const term of additions) operation('add',term);
          for (const oldBox of removals) operation('remove',null,oldBox);
        }
        for (const [id, oldBox] of current) {
          if (normalized.has(id) && hasLegacyAnnotationRoute(oldBox.boxId,
            oldOntology._diagramElements?.[oldBox.connectorId])) {
            operation('repair',normalized.get(id),oldBox);
          }
        }
      }
    }
  }
}

function diffEntityCollections(ctx) {
  for (const [bucket, definition] of Object.entries(BUCKETS)) {
    const oldMap = objectOrEmpty(ctx.oldOntology[bucket]);
    const newMap = objectOrEmpty(ctx.newOntology[bucket]);
    for (const iri of uniqueSorted([...Object.keys(oldMap), ...Object.keys(newMap)])) {
      const before = oldMap[iri], after = newMap[iri];
      const name = namedEntity(iri, ctx.newOntology, ctx.oldOntology);
      if (!before && after) {
        // Built-ins are represented by their uses and never need a new box.
        if (bucket==='dataTypes' && isBuiltInDatatype(iri)) continue;
        const entity = cloneSyncData(after);
        const routed = ctx.connectedProperties.get(connectedOwnerKey(bucket,iri));
        if (routed?.size) {
          entity.annotations = textualAnnotations(ctx,bucket,iri,after);
          if (routed.has(RDFS+'label')) delete entity.label;
          if (routed.has(RDFS+'comment')) delete entity.comment;
        }
        if (bucket==='classes' && Array.isArray(entity.superClasses))
          entity.superClasses=entity.superClasses.filter(iri=>!ctx.managedForks?.has(iri));
        // File-local anonymous operand IDs cannot own a saved Class element.
        if (bucket==='classes' && !isAbsoluteIri(iri) &&
            (after.classAxiomOperandOnly || after.anonymousClassAxiomOperand)) continue;
        if (bucket === 'individuals') {
          entity.types = arrayOrEmpty(after.types).filter(isAbsoluteIri);
          const desired = anonymousAssertionState(ctx.anonymousAssertions.byIndividual.get(iri) ?? []);
          if (!entity.types.length && !desired.incomplete && desired.record &&
              !valueRestrictionHidden(desired.record,ctx.importSettings))
            entity.classNameExpression = desired.record;
        }
        ctx.add({ operation: 'add', category: 'entity', bucket, iri,
          title: `Add ${definition.label}: ${name}`, newValue: entity });
      } else if (before && !after) {
        if (bucket==='objectProperties' && ctx.inverseChanges.retire.has(iri)) continue;
        ctx.add({ operation: 'remove', category: 'entity', bucket, iri,
          title: `Remove ${definition.label}: ${name}`, description: 'Missing from uploaded ontology',
          oldValue: { iri, prefixed: before?.prefixed ?? name } });
      } else if (before && after) {
        if (!standaloneOwned(ctx,bucket,iri) && !propertyMigrating(ctx,bucket,iri))
          diffEntityDetails(ctx, bucket, iri, before, after);

      }
    }
  }
}

function uploadedDisjointUnions(ontology) {
  const quads = arrayOrEmpty(ontology.sourceRdfQuads);
  const bySubject = new Map(), result = new Map();
  const key = (node,graph)=>JSON.stringify([node?.termType,node?.value,graph?.value ?? '']);
  for (const q of quads) {
    const id=key(q.subject,q.graph);
    if (!bySubject.has(id)) bySubject.set(id,[]);
    bySubject.get(id).push(q);
  }
  for (const q of quads) {
    if (q.predicate?.value!==OWL+'disjointUnionOf' || q.subject?.termType!=='NamedNode') continue;
    const members=[], seen=new Set();
    let node=q.object;
    while (['BlankNode','NamedNode'].includes(node?.termType) && node.value!==RDF+'nil' &&
        !seen.has(key(node,q.graph))) {
      seen.add(key(node,q.graph));
      const rows=bySubject.get(key(node,q.graph)) ?? [];
      const first=rows.filter(row=>row.predicate?.value===RDF+'first');
      const rest=rows.filter(row=>row.predicate?.value===RDF+'rest');
      if (first.length!==1 || rest.length!==1 || first[0].object?.termType!=='NamedNode') break;
      members.push(first[0].object.value);
      node=rest[0].object;
    }
    const iri=q.subject.value;
    const valid=node?.termType==='NamedNode' && node.value===RDF+'nil' && members.length>=2 &&
      !members.includes(iri) && members.every(isAbsoluteIri) && new Set(members).size===members.length;
    if (!result.has(iri)) result.set(iri,[]);
    result.get(iri).push(valid ? members.sort() : null);
  }
  return result;
}

function forkHasTextualSuperClass(diagram,id,superclassIri) {
  return storedClassRows(diagram,id,'SuperClasses').some(row=>{
    if (!row) return true;
    const value = storedClassCell(row,'SuperClasses','SuperClass');
    const operand = savedClassOperand(value,diagram);
    return operand?.[0]==='class' && operand[1]===superclassIri || !operand && populatedRoot(row);
  });
}

function forkReviewShape(old,diagram) {
  const graphics = objectOrEmpty(diagram._diagramElements);
  const items = Object.values(graphics);
  const fork = graphics[old.forkId], parent = graphics[old.parentLineId];
  const touches = (item,id)=>[item.startElement,item.endElement,item.targetId].includes(id);
  const dependent = id=>items.some(item=>touches(item,id));
  const rows = id=>diagram._compartmentIndex?.[id]?.all;
  const superclassId = savedNamedBoxId(diagram,'Class','Class',old.superclassIri);
  if (!superclassId || old.ambiguous || fork?.type!=='Box' || fork.elementTypeName!=='HorizontalFork' || fork.targetId ||
      parent?.type!=='Line' || parent.elementTypeName!=='GeneralizationToFork' || parent.targetId ||
      parent.startElement!==old.forkId || parent.endElement!==superclassId || dependent(parent.elementId) ||
      items.some(item=>item.elementId!==parent.elementId &&
        (item.elementTypeName==='GeneralizationToFork' && touches(item,superclassId) ||
          item.elementTypeName==='Generalization' && item.endElement===superclassId))) return null;
  const flags = rows(parent.elementId);
  const invalidFlags = flags?.some(row=>{
    if (!['Disjoint','Complete'].includes(row.name) || row.subCompartments!=null) return true;
    const name = row.name.toLowerCase(), value = row.input ?? row.value;
    const enabled = value===true || value===1 || ['true','1','{'+name+'}'].includes(String(value).trim().toLowerCase());
    const disabled = value==null || ['', 'false', '0'].includes(String(value).trim().toLowerCase());
    return enabled!==old[name] || (!enabled && !disabled);
  });
  if (!flags || new Set(flags.map(row=>row.name)).size!==flags.length || invalidFlags ||
      populatedCells(fork.data) || populatedCells(parent.data)) return null;
  const children = new Map(), endpoints = new Map(old.members.map(iri=>[
    savedNamedBoxId(diagram,'Class','Class',iri),iri]));
  if (endpoints.has(null) || endpoints.size!==old.members.length) return null;
  const branches = items.filter(item=>item.elementId!==old.parentLineId && touches(item,old.forkId));
  for (const line of branches) {
    const other = line.startElement===old.forkId ? line.endElement :
      line.endElement===old.forkId ? line.startElement : null;
    const iri = endpoints.get(other), compartments = rows(line.elementId);
    if (!iri || children.has(iri) || line.type!=='Line' || line.elementTypeName!=='AssocToFork' || line.targetId) return null;
    const decoded = compartments?.map(row=>row.name==='Annotation' ? reviewAnnotationCells(row,diagram.prefixes) : null);
    const annotations = decoded?.flatMap(list=>list ?? []) ?? [];
    const hasTextCopy = forkHasTextualSuperClass(diagram,other,old.superclassIri);
    const unsafe = !decoded || decoded.includes(null) || dependent(line.elementId) || populatedCells(line.data);
    children.set(iri,{lineId:line.elementId,annotations,unsafe,hasTextCopy});
  }
  if (children.size!==old.members.length) return null;
  return {children,hasForkRows:!rows(fork.elementId) || rows(fork.elementId).length>0};
}

function describeForkReview(old,after,annotations,branch) {
  return {
    before:{members:old.members,complete:old.complete,disjoint:old.disjoint},
    after:{members:after.members,complete:after.complete,disjoint:after.disjoint},
    ...(branch ? {branch} : {}),
    annotations
  };
}

function addForkBranchReviews(ctx,iri,old,after,shape,incomplete) {
  const {oldOntology,newOntology,parameters,importSettings:settings} = ctx;
  for (const member of old.members.filter(name=>!after.members.includes(name))) {
    const branch = shape?.children.get(member);
    const annotations = branch?.annotations ?? [];
    const keep = !parameters.updateExistingElements || parameters.missingRelationships==='keep' ||
      annotations.length && parameters.missingCompartmentRows==='keep';
    const reason = keep ? 'The sync settings keep this fork branch or its annotations' :
      incomplete || !branch || branch.unsafe || branch.hasTextCopy || annotations.length && settings.showClassAnnotations===false
        ? 'The branch, its annotations, or another representation could not be verified' : null;
    const next = {...after,members:old.members.filter(name=>name!==member)};
    const entry = ctx.add({operation:'remove',category:'relationship',bucket:'classes',iri,field:'forkBranchRemoval',
      title:`Remove HorizontalFork branch: ${namedEntity(member,newOntology,oldOntology)} → ${namedEntity(iri,newOntology,oldOntology)}`,
      oldValue:old,newValue:{member},uncertain:keep ? null : reason});
    const needsChoice = parameters.missingRelationships==='review' ||
      annotations.length && parameters.missingCompartmentRows==='review';
    entry.status = keep ? 'kept' : reason || needsChoice ? 'review' : 'planned';
    entry.requestedPolicy = keep ? 'keep' : reason || needsChoice ? 'review' : 'delete';
    entry.reason = reason ?? (needsChoice ? 'Decide whether to remove this subclass branch' : null);
    entry.forkReview = describeForkReview(old,next,annotations.map(row=>({...row,member})),member);
    if (!reason && needsChoice) entry.reviewDelete = {forkBranch:true};
  }
}

function planForkDefinitions(ctx) {
  const {oldOntology,newOntology,importSettings:settings,parameters} = ctx;
  const managed=new Map();
  ctx.managedForks=managed;
  if (settings.showClasses===false || settings.showSubclasses===false ||
      settings.showSubclassesType_graph===false || settings.showSubclassesGraphicsType_forks===false ||
      settings.showSubclassesType_text===true) return;
  const unions=uploadedDisjointUnions(newOntology), oldForks=new Map();
  for (const item of arrayOrEmpty(oldOntology._forkDefinitions)) {
    if (!oldForks.has(item.superclassIri)) oldForks.set(item.superclassIri,[]);
    oldForks.get(item.superclassIri).push(item);
  }
  const equivalenceVisible=settings.showEquivalentClasses!==false && settings.showEquivalentClassesType_graph!==false;
  const markVisible=settings.showDisjointClasses!==false && settings.showDisjointClassesType_graph!==false &&
    settings.showDisjointClassesMarkAtForks!==false;
  const unionText = members=>writeClassExpression(expressionCombination('or',members.map(iri=>['iri',iri])) ?? ['iri','']);
  const disjointGroups=groupMap(newOntology,'allDisjointClasses');
  const disjointPairs=collectSymmetric(newOntology,'classes','disjointWith');
  const placementAllowed=parameters.addNewElements && parameters.newElementPlacement!=='none';
  const quads = arrayOrEmpty(newOntology.sourceRdfQuads);
  const incomingIncomplete = quads.some(q=>q.predicate?.value===OWL+'imports');
  const reviewIncomplete = incomingIncomplete || arrayOrEmpty(newOntology.unprocessedAxioms).length>0 ||
    !annotationDatasetIsSingleGraph(quads);
  const canReview = [parameters.missingRelationships,parameters.missingCompartmentRows].includes('review');
  const forkOperations=[];
  const projectedAnonymous = new Set(arrayOrEmpty(newOntology.anonymousDisjointUnions)
    .filter(axiom=>axiom.projection).map(axiom=>axiom.owner));
  for (const iri of new Set([...oldForks.keys(),...unions.keys()])) {
    const oldList=oldForks.get(iri) ?? [], old=oldList[0];
    const explicit=unions.get(iri);
    const explicitMembers=explicit?.length===1 && explicit[0];
    if (!old && explicit && !explicitMembers) {
      if (!projectedAnonymous.has(iri))
        ctx.note('DISJOINT_UNION_REVIEW','The DisjointUnion operands could not be verified.',iri);
      continue;
    }
    // When the user requests text or separate disjoint graphics, the parser's
    // equivalent-union/disjointness projection continues through normal sync.
    if (!old && explicitMembers && (!equivalenceVisible || !markVisible)) continue;
    const subclassMembers=Object.entries(objectOrEmpty(newOntology.classes))
      .filter(([,cls])=>arrayOrEmpty(cls.superClasses).includes(iri)).map(([sub])=>sub).sort();
    const members=uniqueSorted([...subclassMembers,...(explicitMembers || [])]);
    const expressions = collectClassExpressionSet(newOntology.classes?.[iri],'equivalentClassExpressions',newOntology).accepted;
    const desiredUnion=unionText(members), oldUnion=old ? unionText(old.members) : null;
    const complete=members.length>=2 && (Boolean(explicitMembers) || expressions.has(desiredUnion));
    const disjoint=members.length>=2 && (Boolean(explicitMembers) || disjointGroups.has(JSON.stringify(members)) ||
      (members.length===2 && disjointPairs.has(JSON.stringify(members))));
    const changedMembers = !old || !same(old.members,members);
    const removing = old?.members.some(member=>!members.includes(member));
    const adding = members.some(member=>!old?.members.includes(member));
    const shape = canReview && old && (removing || old.complete || old.disjoint) ? forkReviewShape(old,oldOntology) : null;
    const hasRemovedAnnotation = removing && old.members.some(member=>
      !members.includes(member) && shape?.children.get(member)?.annotations.length);
    const reviewBranches = removing && canReview &&
      (parameters.missingRelationships==='review' || !shape ||
        hasRemovedAnnotation && parameters.missingCompartmentRows==='review');
    const plainBranchChange = !explicit && old && !old.disjoint && !old.complete && !complete &&
      !(disjoint && settings.showDisjointClassesMarkAtForks===true) && members.length>=2;
    if ((!explicit && !old) || (plainBranchChange && !reviewBranches)) continue;
    // Disjointness by itself uses a marker only when that display setting was selected.
    if (!explicit && !old?.disjoint && disjoint && !markVisible && !complete && members.length>=2) continue;
    const transferToStandalone=Boolean(old?.disjoint && disjoint && !changedMembers &&
      settings.showDisjointClassesMarkAtForks===false && settings.showDisjointClasses!==false &&
      settings.showDisjointClassesType_graph!==false);
    const after={members,complete,disjoint:!transferToStandalone && disjoint &&
      (markVisible || old?.disjoint || Boolean(explicit))};
    if (transferToStandalone) after.disjointTransfer=members.length>=3 &&
      settings.showDisjointClassesGraphicsGroupAsBoxes!==false ? 'group' : 'lines';
    // The existing union row can already supply completeness for this fork.
    // Replacing it with a flag would change the presentation of the same axiom.
    const retainUnionRow = oldList.length===1 && !old.ambiguous && !old.complete &&
      !changedMembers && complete && !transferToStandalone && old.disjoint===after.disjoint &&
      collectClassExpressionSet(oldOntology.classes?.[iri],'equivalentClassExpressions',oldOntology)
        .accepted.has(desiredUnion);
    if (retainUnionRow) after.complete = false;
    const ownedExpressions=new Set(), ownedPairs=new Set(), ownedGroups=new Set();
    const own=(group,disjointFlag,completeFlag)=>{
      if (disjointFlag) {
        disjointMemberPairs(group).forEach(pair=>ownedPairs.add(pair));
        if (group.length>=3) ownedGroups.add(JSON.stringify(group));
      }
      if (completeFlag && group.length>=2) ownedExpressions.add(unionText(group));
    };
    if (old) own(old.members,old.disjoint,old.complete);
    own(explicitMembers || members,after.disjoint || transferToStandalone,complete);
    managed.set(iri,{expressions:ownedExpressions,pairs:ownedPairs,groups:ownedGroups});
    if (old && !changedMembers && old.complete===after.complete && old.disjoint===after.disjoint &&
        (!explicit || explicitMembers)) continue;
    const clearing=old && (old.complete && (!after.complete || changedMembers) ||
      old.disjoint && (!after.disjoint || changedMembers));
    if (plainBranchChange && reviewBranches && !adding) {
      addForkBranchReviews(ctx,iri,old,after,shape,reviewIncomplete);
      continue;
    }
    const reviewed = old && ((removing || clearing) && parameters.missingRelationships==='review' ||
      (clearing || hasRemovedAnnotation) && parameters.missingCompartmentRows==='review');
    const keep=!parameters.updateExistingElements && old ? 'Updating existing elements is disabled' :
      (adding || transferToStandalone || members.length===1 && changedMembers) && !placementAllowed ? 'New graphical elements or placement are disabled' :
      (removing || clearing) && parameters.missingRelationships==='keep' ? 'Missing relationships are kept' :
      clearing && parameters.missingCompartmentRows==='keep' ? 'The fork flag compartments are kept' :
      (reviewed || reviewBranches) && hasRemovedAnnotation && parameters.missingCompartmentRows==='keep'
        ? 'The removed fork branch annotations are kept' : null;
    const disjointGraphics = group=>{
      if (group.length<2) return [];
      const keys=group.map(member=>JSON.stringify(['OWLGrEd',1,'Class',member])).sort();
      const type=group.length===2?'Disjoint':'DisjointClasses';
      const indexKey=JSON.stringify(['OWLGrEd',1,type,...keys]);
      return arrayOrEmpty(oldOntology._elementIdsBySemanticKey?.[indexKey]);
    };
    const sameDisjoint=disjointGraphics(members);
    const competing=new Set([...sameDisjoint,...disjointGraphics(old?.members ?? [])]);
    if (after.disjoint && !old?.disjoint && sameDisjoint.length===1 && competing.size===1 &&
        parameters.missingRelationships==='delete') after.retireDisjointId=sameDisjoint[0];
    const superclassId=oldOntology._semanticIndex?.[JSON.stringify(['OWLGrEd',1,'Class',iri])];
    const equivalentRows=arrayOrEmpty(oldOntology._compartmentIndex?.[superclassId]?.all).filter(row=>
      row.name==='EquivalentClasses' && normalizeClassExpression(
        row.subCompartments?.EquivalentClasses?.EquivalentClasses?.EquivalentClass?.input ??
        row.subCompartments?.EquivalentClasses?.EquivalentClasses?.EquivalentClass?.value,oldOntology)?.text===desiredUnion);
    if (!old?.complete && after.complete && equivalentRows.length===1 && parameters.missingCompartmentRows==='delete')
      after.retireEquivalentId=equivalentRows[0].compartmentId;
    const oldBranchAnnotation=old && members.length===1 && Object.values(objectOrEmpty(oldOntology._axiomAnnotationRows))
      .some(owner=>owner.parentLineId===old.parentLineId && owner.key?.[1]===members[0] && owner.annotations?.length);
    const removedTextualSubclass=old?.members.some(member=>{
      if (members.includes(member)) return false;
      const id=oldOntology._semanticIndex?.[JSON.stringify(['OWLGrEd',1,'Class',member])];
      return forkHasTextualSuperClass(oldOntology,id,iri);
    });
    const partialStandalone=[...Object.values(objectOrEmpty(oldOntology._diagramElements))].some(graphic=>{
      if (!['Disjoint','DisjointClasses'].includes(graphic.elementTypeName) || competing.has(graphic.elementId)) return false;
      try {
        const group=JSON.parse(graphic.semanticKey).slice(3).map(key=>JSON.parse(key)[3]).sort();
        return disjointMemberPairs(group).some(pair=>ownedPairs.has(pair));
      } catch {return false;}
    });
    const targetPairs=new Set(after.disjoint ? disjointMemberPairs(members) : []);
    const obsoletePairs=old?.disjoint && !transferToStandalone ? disjointMemberPairs(old.members).filter(pair=>
      !targetPairs.has(pair)) : [];
    const lostBranches = old?.members.filter(member=>members.length<2 || !members.includes(member)) ?? [];
    const annotations = lostBranches.flatMap(member=>shape?.children.get(member)?.annotations.map(row=>({...row,member})) ?? []);
    const reviewProblem = reviewed && (reviewIncomplete || !shape || !newOntology.classes?.[iri] ||
      lostBranches.some(member=>shape.children.get(member)?.unsafe || shape.children.get(member)?.hasTextCopy) ||
      members.length<2 && shape.hasForkRows || annotations.length && settings.showClassAnnotations===false)
      ? 'The fork, its annotations, or the uploaded class axioms could not be verified' : null;
    const reason=oldList.length>1 || old?.ambiguous || members.some(member=>!isAbsoluteIri(member) || member===iri) ||
        explicit && (!explicitMembers || !same(explicitMembers,members)) ? 'The fork owner or uploaded membership is ambiguous' :
      (old?.complete || after.complete) && !equivalenceVisible || (old?.disjoint || after.disjoint) && !markVisible && !transferToStandalone
        ? 'The selected display settings require a different representation for the fork axioms' :
      (removing || clearing) && (incomingIncomplete || !reviewed && parameters.missingRelationships!=='delete') ||
        clearing && !reviewed && parameters.missingCompartmentRows!=='delete' ? 'Removing a branch or active fork flag requires the applicable Delete settings' :
      reviewed && (after.disjointTransfer || after.retireDisjointId || after.retireEquivalentId)
        ? 'Moving the axiom to another graphical or textual representation needs further verification' :
      changedMembers && old?.complete && oldUnion!==desiredUnion && expressions.has(oldUnion) ||
        obsoletePairs.some(pair=>disjointPairs.has(pair)) ||
        (after.disjoint && [...targetPairs].some(pair=>ctx.anonymousDisjointGroups.pairs.has(pair))) ||
        partialStandalone || competing.size && !after.retireDisjointId
        ? 'Another assertion or graphical owner overlaps this fork definition' :
      !old?.complete && after.complete && equivalentRows.length && !after.retireEquivalentId
        ? 'The equivalent-union row needs Review before conversion to Complete' :
      oldBranchAnnotation ? 'Collapsing the fork would move an annotation on the surviving branch' :
      removedTextualSubclass ? 'The obsolete branch also has a textual superclass row that needs Review' : reviewProblem;
    forkOperations.push({iri,old,after,keep,reason,reviewed,annotations});
  }
  // Two forks sharing a disjoint pair must not independently rewrite it.
  for (const {iri,old,after,keep,reason,reviewed,annotations} of forkOperations) {
    const pairs=managed.get(iri).pairs;
    const shared=[...managed].some(([other,item])=>other!==iri && [...pairs].some(pair=>item.pairs.has(pair)));
    const problem = reason || (shared ? 'Several forks own the same disjointness pair' : null);
    const verb = !old || after.members.length>=2 ? 'Update' : after.members.length===1 ? 'Collapse' : 'Remove';
    const entry = ctx.add({operation:'update',category:'relationship',bucket:'classes',iri,field:'forkDefinition',
      title:`${verb} HorizontalFork for ${namedEntity(iri,newOntology,oldOntology)}`,
      oldValue:old??null,newValue:after,keep,uncertain:keep ? null : problem});
    if (old && (reviewed || entry.status==='review'))
      entry.forkReview = describeForkReview(old,after,annotations);
    if (!reviewed || keep || problem) continue;
    entry.status = 'review';
    entry.requestedPolicy = 'review';
    entry.reason = 'Decide whether to apply this fork change';
    if (after.members.length===0) entry.reviewDelete = {forkDefinition:true};
    else entry.reviewReplace = {forkDefinition:true};
  }
}

// Keep a whole set of requested branch removals for Review if applying it
// would require collapsing or deleting the fork. Match by live Class IDs.
function reviewForkBranchRemovals(ctx, result) {
  const {oldOntology,importSettings,parameters} = ctx;
  if (importSettings.showClasses===false || importSettings.showSubclasses===false ||
      importSettings.showSubclassesType_graph===false || importSettings.showSubclassesGraphicsType_forks===false)
    return;
  const changes = result.changes.filter(change=>change.status==='planned' && change.bucket==='classes');
  const removals = changes.filter(change=>change.field==='superClasses' && change.operation==='remove');
  if (!removals.length) return;
  const all = Object.values(objectOrEmpty(oldOntology._diagramElements));
  const classId = iri=>oldOntology._semanticIndex?.[JSON.stringify(['OWLGrEd',1,'Class',iri])];
  const mark = (items,reason)=>items.forEach(change=>Object.assign(change,{status:'review',reason}));
  for (const superclassIri of new Set(removals.map(change=>change.oldValue))) {
    const superclassId = classId(superclassIri);
    if (!superclassId) continue;
    const parents = all.filter(item=>item.elementTypeName==='GeneralizationToFork' &&
      (item.startElement===superclassId || item.endElement===superclassId));
    if (!parents.length) continue;
    const requested = removals.filter(change=>change.oldValue===superclassIri);
    if (parents.length!==1 || parents[0].endElement!==superclassId) {
      mark(requested,'The superclass does not have one directed HorizontalFork parent link');
      continue;
    }
    const parent=parents[0], forkId=parent.startElement;
    const edges = all.filter(item=>item.type==='Line' && item.elementId!==parent.elementId &&
      (item.startElement===forkId || item.endElement===forkId));
    const children = new Set(edges.filter(item=>item.elementTypeName==='AssocToFork')
      .map(item=>item.startElement===forkId ? item.endElement : item.startElement));
    const branches = requested.filter(change=>children.has(classId(change.iri)));
    if (!branches.length) continue;
    if (children.size!==edges.length || oldOntology._diagramElements[forkId]?.semanticKeyStatus!=='unique' ||
        all.some(item=>item.elementTypeName==='Generalization' && item.endElement===superclassId)) {
      mark(branches,'The HorizontalFork has ambiguous, mixed, or unexpected connections');
      continue;
    }
    const additions = parameters.newElementPlacement==='none' ? [] : changes.filter(change=>change.operation==='add' &&
      (change.field==='superClasses' && change.newValue===superclassIri || change.category==='entity' &&
        arrayOrEmpty(change.newValue?.superClasses).includes(superclassIri)));
    const newChildren = new Set(additions.map(change=>change.iri).filter(iri=>!children.has(classId(iri))));
    if (children.size-branches.length+newChildren.size<2)
      mark(branches,'The removals would leave fewer than two subclasses on the HorizontalFork');
  }
}

// An Association is a graphical *occurrence*, not just an object-property IRI.
// The same property can be drawn on several different ordered Class pairs.
// OWL domain/range arrays are NOT a list of paired edges: multiple domains
// and ranges denote independent OWL axioms and must never be cross-joined.
function associationAppearanceKey(value) {
  return JSON.stringify([value.propertyIri, value.domainIri, value.rangeIri]);
}

function associationNameIri(value, prefixes) {
  if (typeof value !== 'string' || !value.trim()) return null;
  const raw=value.trim();
  if (/^<[^<>\s]+>$/.test(raw)) return raw.slice(1,-1);
  if (/^(?:https?:\/\/|urn:)/i.test(raw)) return raw;
  const colon=raw.indexOf(':');
  if (colon>=0) {
    const base=prefixes[raw.slice(0,colon)];
    return typeof base==='string' && base ? base+raw.slice(colon+1) : null;
  }
  const base=prefixes[''] ?? prefixes[':'];
  return typeof base==='string' && base ? base+raw : null;
}

function associationSnapshotName(ontology, elementId, name) {
  const index=objectOrEmpty(ontology?._compartmentIndex?.[elementId]);
  const ids=arrayOrEmpty(index.byName?.[name]);
  if (ids.length!==1) return null;
  const row=index.byId?.[ids[0]];
  return row?.input ?? row?.value ?? null;
}

function associationClassIri(ontology, elementId) {
  const key=ontology?._diagramElements?.[elementId]?.semanticKey;
  if (typeof key==='string') {
    try {
      const value=JSON.parse(key);
      if (Array.isArray(value) && value[0]==='OWLGrEd' && value[2]==='Class' &&
          typeof value[3]==='string') return value[3];
    } catch { /* Missing or unresolved semantic key. */ }
  }
  for (const [iri,cls] of Object.entries(objectOrEmpty(ontology.classes))) {
    if (arrayOrEmpty(cls?._graphics).some(g=>g?.elementId===elementId &&
        g?.elementTypeName==='Class')) return iri;
  }
  return null;
}

export const ASSOCIATION_PROPERTY_RELATION_FIELDS = Object.freeze([
  'superProperties','equivalentProperties','disjointProperties'
]);

/** OWL equivalentProperty / propertyDisjointWith are symmetric: one asserted
 * direction and a reader's two reconstructed directions mean the same thing.
 * subPropertyOf remains directional. Do not merge distinct full IRIs.
 */
export function effectiveAssociationPropertyRelations(ontology,iri,field) {
  if (!ASSOCIATION_PROPERTY_RELATION_FIELDS.includes(field)) return [];
  const props=objectOrEmpty(ontology?.objectProperties);
  const own=arrayOrEmpty(props[iri]?.[field]).filter(v=>typeof v==='string' && v && !v.startsWith('_:'));
  const incoming=field==='superProperties' ? [] :
    Object.entries(props).filter(([otherIri,other])=>otherIri!==iri &&
      arrayOrEmpty(other?.[field]).includes(iri)).map(([otherIri])=>otherIri);
  return uniqueSorted([...own,...incoming]);
}

/** Return exact drawable property/domain/range occurrences, or a reason to defer. */
export function collectAssociationAppearances(ontology, propertyIri, { existing = false } = {}) {
  const property=ontology?.objectProperties?.[propertyIri];
  if (!isRecord(property)) return { appearances:[], issue:null };
  const inversePartners=arrayOrEmpty(property.inverseOf).filter(v=>typeof v==='string');
  // owl:inverseOf is symmetric, even if only one OWL triple was asserted.
  for (const [otherIri,other] of Object.entries(objectOrEmpty(ontology.objectProperties))) {
    if (otherIri!==propertyIri && arrayOrEmpty(other?.inverseOf).includes(propertyIri)) {
      inversePartners.push(otherIri);
    }
  }
  const inv=uniqueSorted(inversePartners);
  // An explicit inverse axiom is sufficient for grouping only if there is
  // exactly one partner and the two unambiguous Class pairs are reversed.
  // A one-sided inverseOf assertion is symmetric in OWL.
  const other=inv.length===1 ? ontology?.objectProperties?.[inv[0]] : null;
  const partnerEligible=!!other &&
    arrayOrEmpty(property.domain).length===1 && arrayOrEmpty(property.range).length===1 &&
    arrayOrEmpty(other.domain).length===1 && arrayOrEmpty(other.range).length===1 &&
    property.domain[0]===other.range[0] && property.range[0]===other.domain[0] &&
    !arrayOrEmpty(property.Qualifiers).length && !arrayOrEmpty(other.Qualifiers).length &&
    (!Array.isArray(property.associationPairs) || property.associationPairs.length===1) &&
    (!Array.isArray(other.associationPairs) || other.associationPairs.length===1);
  const appearance=(domainIri,rangeIri)=>({propertyIri,domainIri,rangeIri,inverseOf:inv,
    // Carry end-specific characteristics for new lines and for attaching a
    // newly approved NameInv to an existing one-ended line.
    characteristics: Object.fromEntries(Object.keys(ASSOCIATION_CHARACTERISTICS)
      .filter(name=>property.characteristics?.[name]===true).map(name=>[name,true])),
    ...(property.multiplicity != null && String(property.multiplicity)!=='' ?
      {multiplicity:String(property.multiplicity)} : {}),
    // Carries per-end property-relation rows for newly created Associations,
    // including rows expressed in the inverse direction of symmetric axioms.
    superProperties: effectiveAssociationPropertyRelations(ontology,propertyIri,'superProperties'),
    equivalentProperties: effectiveAssociationPropertyRelations(ontology,propertyIri,'equivalentProperties'),
    disjointProperties: effectiveAssociationPropertyRelations(ontology,propertyIri,'disjointProperties'),
    // Full semantic annotations for newly created lines or newly attached
    // inverse roles; a new entity has no independent annotation field tasks.
    annotations: effectiveAnnotations(property),
    propertyChains: cloneSyncData(arrayOrEmpty(property.propertyChains)),
    ...(partnerEligible ? {inversePartnerIri:inv[0],
      inverseAnnotations:effectiveAnnotations(other),
      inversePropertyChains:cloneSyncData(arrayOrEmpty(other.propertyChains)),
      inverseSuperProperties:effectiveAssociationPropertyRelations(ontology,inv[0],'superProperties'),
      inverseEquivalentProperties:effectiveAssociationPropertyRelations(ontology,inv[0],'equivalentProperties'),
      inverseDisjointProperties:effectiveAssociationPropertyRelations(ontology,inv[0],'disjointProperties'),
      inverseCharacteristics:Object.fromEntries(Object.keys(ASSOCIATION_CHARACTERISTICS)
        .filter(name=>other.characteristics?.[name]===true).map(name=>[name,true])),
      ...(other.multiplicity != null && String(other.multiplicity)!=='' ?
        {inverseMultiplicity:String(other.multiplicity)} : {})} : {})});
  const explicit=property.associationPairs;
  if (explicit !== undefined && !(existing &&
      arrayOrEmpty(property._graphics).some(g=>g?.elementTypeName==='Association'))) {
    if (!Array.isArray(explicit) || !explicit.every(pair=>isRecord(pair) &&
        typeof pair.domainIri==='string' && typeof pair.rangeIri==='string' &&
        pair.domainIri && pair.rangeIri)) {
      return {appearances:[],issue:'Invalid explicit associationPairs; expected [{domainIri,rangeIri}]'};
    }
    const declaredDomains=arrayOrEmpty(property.domain);
    const declaredRanges=arrayOrEmpty(property.range);
    if (explicit.some(pair=>
        (declaredDomains.length && !declaredDomains.includes(pair.domainIri)) ||
        (declaredRanges.length && !declaredRanges.includes(pair.rangeIri)))) {
      return {appearances:[],issue:'Explicit associationPairs contradict declared property domain/range'};
    }
    const result=new Map(explicit.map(pair=>{
      const item=appearance(pair.domainIri,pair.rangeIri);
      return [associationAppearanceKey(item),item];
    }));
    return {appearances:[...result.values()],issue:null};
  }
  if (existing) {
    if (arrayOrEmpty(property._graphics).some(g=>g?.elementTypeName==='ObjectProperty'))
      return {appearances:[],issue:null};
    const links=arrayOrEmpty(property._graphics).filter(g=>g?.elementTypeName==='Association');
    if (links.length) {
      const found=new Map();
      const prefixes=objectOrEmpty(ontology.prefixes);
      for (const link of links) {
        const id=link.elementId;
        const graphic=ontology?._diagramElements?.[id] ?? link;
        const fwd=associationNameIri(associationSnapshotName(ontology,id,'Name'),prefixes);
        const inverse=associationNameIri(associationSnapshotName(ontology,id,'NameInv'),prefixes);
        const side=fwd===propertyIri ? 'forward' : inverse===propertyIri ? 'inverse' : null;
        const start=associationClassIri(ontology,graphic.startElement);
        const end=associationClassIri(ontology,graphic.endElement);
        if (!side || !start || !end || graphic.type!=='Line') {
          return {appearances:[],issue:'Association graphic has unresolved Name/NameInv or Class endpoints'};
        }
        const item=side==='forward' ? appearance(start,end) : appearance(end,start);
        const key=associationAppearanceKey(item);
        if (found.has(key)) return {appearances:[],issue:'Duplicate Association graphic for one property and Class pair'};
        found.set(key,item);
      }
      return {appearances:[...found.values()],issue:null};
    }
  }
  const domains=uniqueSorted(arrayOrEmpty(property.domain).filter(x=>typeof x==='string'));
  const ranges=uniqueSorted(arrayOrEmpty(property.range).filter(x=>typeof x==='string'));
  if (domains.length===1 && ranges.length===1) {
    return {appearances:[appearance(domains[0],ranges[0])],issue:null};
  }
  return {appearances:[],issue:domains.length===0 || ranges.length===0 ?
    'Object property has no single named Class domain and range' :
    'Multiple domain/range IRIs do not identify paired Association occurrences'};
}

/** Name and NameInv are the configured graphical owner of an inverse
 * axiom. Established lines need a separate migration to merge or split. */
function planInversePropertyChanges(ctx) {
  const {oldOntology,newOntology,semanticOntology,inverseProjection,parameters,importSettings:settings} = ctx;
  const attach = new Map(), retire = new Map(), protect = new Set();
  const before = collectSymmetric(oldOntology,'objectProperties','inverseOf');
  const shared = arrayOrEmpty(oldOntology._inverseAssociationOwners);
  const ownersByPair = new Map();
  for (const owner of shared) {
    const pair = [owner.forwardIri,owner.inverseIri].sort();
    const key = JSON.stringify(pair);
    if (!ownersByPair.has(key)) ownersByPair.set(key,[]);
    ownersByPair.get(key).push(owner);
    before.set(key,pair);
    pair.forEach(iri=>protect.add(iri));
  }
  const route = iri=>ownedPropertyRoute(ctx,'objectProperties',iri);
  const singleLine = iri=>{
    const found = route(iri);
    if (found?.associations.length!==1 || found.attrs.length || found.boxes.length) return null;
    const line = oldOntology._diagramElements?.[found.associations[0].elementId];
    return line?.semanticKeyStatus==='unique' ? line : null;
  };
  const enabled = (settings.showObjectProperties ?? true)===true && (settings.showClasses ?? true)===true &&
    settings.showObjectPropertiesType_graph===true && (settings.showObjectPropertiesMergeInverse ?? true)===true;
  const report = (operation,pair,reason,keep=false)=>ctx.add({
    operation,category:'relationship',bucket:'objectProperties',field:'inverseOf',
    title:`${operation==='add'?'Add':'Remove'} inverse object properties: `+
      pair.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(' ↔ '),
    ...(keep ? {keep:reason} : {uncertain:reason}),
    ...(operation==='add' ? {newValue:pair} : {oldValue:pair})
  });
  const appearance = iri=>{
    const {appearances,issue} = collectAssociationAppearances(newOntology,iri);
    return !issue && appearances.length===1 ? appearances[0] : null;
  };
  const unchangedEnd = (line,value) => value &&
    associationClassIri(oldOntology,line.startElement)===value.domainIri &&
    associationClassIri(oldOntology,line.endElement)===value.rangeIri;
  const snapshot = id=>oldOntology._compartmentIndex?.[id];
  const hasInverseData = index=>arrayOrEmpty(index?.all).some(row=>row.name?.endsWith('Inv') &&
    (row.name==='NameInv' ? !inactivePropertyCells(row.subCompartments) :
      ![row.input,row.value,row.subCompartments].every(inactivePropertyCells)));
  const hasDependencies = (iri,id)=>{
    const elements = oldOntology._diagramElements;
    if (Object.values(elements ?? {}).some(line=>line.startElement===id || line.endElement===id)) return true;
    const matches = boxDeletionTextMatcher(iri,oldOntology.prefixes,'ObjectProperty');
    return Object.entries(objectOrEmpty(oldOntology._compartmentIndex)).some(([element,index])=>
      arrayOrEmpty(index.all).some(row=>!(element===id && row.name==='NameInv') && matches(elements[element],row)));
  };
  const evidence = [...before.values()].some(pair=>!inverseProjection.pairs.has(propertyPairKey('objectProperties',...pair)))
    ? buildReferenceIndex(semanticOntology) : null;

  for (const [pairKey,pair] of before) {
    if (inverseProjection.pairs.has(propertyPairKey('objectProperties',...pair))) continue;
    if (!enabled) continue;
    if (!parameters.updateExistingElements || [parameters.missingRelationships,parameters.missingCompartmentRows].includes('keep')) {
      report('remove',pair,'Sync settings keep the existing inverse Association role',true);
      continue;
    }
    const records = ownersByPair.get(pairKey) ?? [];
    const [owner] = records;
    const obsolete = owner?.inverseIri, forward = owner?.forwardIri;
    const line = obsolete && singleLine(obsolete);
    const index = owner && snapshot(owner.elementId);
    const absent = obsolete && !newOntology.objectProperties?.[obsolete] && evidence.lookup('objectProperties',obsolete);
    const bothDelete = parameters.missingRelationships==='delete' && parameters.missingCompartmentRows==='delete';
    const exact = records.length===1 && line?.elementId===owner.elementId &&
        singleLine(forward)?.elementId===line.elementId && index && !hasInverseData(index) &&
        !hasDependencies(obsolete,line.elementId) && absent && !absent.references.length && !absent.declarations.length && !evidence.incomplete.length &&
        !pair.some(iri=>inverseProjection.invalid.has(iri)) &&
        unchangedEnd(line,appearance(forward)) && !newOntology.objectProperties[forward].inverseOf.length;
    if (bothDelete && exact) {
      retire.set(obsolete,{elementId:line.elementId,partnerIri:forward});
      protect.delete(obsolete);
    } else {
      const entry = report('remove',pair,!bothDelete ? 'Removing an inverse role requires Delete for both missing relationships and compartment rows' :
        'Removing this inverse axiom needs Review to preserve the existing roles and their data');
      if (propertyReviewRequested(parameters) && owner) {
        const saved = collectAssociationAppearances(oldOntology,obsolete,{existing:true}).appearances[0];
        const safe = exact && saved && completeReviewSource(newOntology);
        markPropertyReview(entry,{iri:obsolete,representation:'Association (NameInv)',field:'Inverse role',
          before:[obsolete],after:[],owner:forward},safe ? {kind:'inverse',action:'remove',bucket:'objectProperties',
            iri:obsolete,elementId:line.elementId,value:{...saved,inversePartnerIri:forward,
              inverseRoleRetirement:{elementId:line.elementId,partnerIri:forward}}}:null,
          safe ? null : 'The inverse role has retained axioms, dependencies, or unverified endpoints');
      }
    }
  }

  for (const [key,{members:pair}] of inverseProjection.pairs) {
    if (before.has(JSON.stringify(pair)) || !enabled) continue;
    const roles = pair.map(iri=>route(iri));
    const existing = pair.filter((_,index)=>roles[index]);
    const [present] = existing;
    const line = present && singleLine(present);
    const index = line && snapshot(line.elementId);
    const value = present && appearance(present);
    const reversible = pair.every((iri,index)=>{
      const end = appearance(iri);
      return end?.inversePartnerIri===pair[1-index] && !inverseProjection.invalid.has(iri) &&
        [end.domainIri,end.rangeIri].every(cls=>isAbsoluteIri(cls) && newOntology.classes?.[cls]?.prefixed!=='');
    });
    const oneFreeEnd = existing.length===1 && parameters.updateExistingElements && line && index &&
      !protect.has(present) && unchangedEnd(line,value) && !hasInverseData(index) &&
      associationNameIri(associationSnapshotName(oldOntology,line.elementId,'Name'),oldOntology.prefixes)===present &&
      arrayOrEmpty(index.byName?.NameInv).length<=1 &&
      !String(associationSnapshotName(oldOntology,line.elementId,'NameInv') ?? '').trim();
    if (parameters.addNewElements && parameters.newElementPlacement!=='none' && reversible &&
        (!existing.length || oneFreeEnd)) {
      attach.set(key,line?.elementId ?? null);
      if (present) protect.add(present);
    } else {
      existing.filter(iri=>route(iri)?.associations.length).forEach(iri=>protect.add(iri));
      report('add',pair,existing.length===2
        ? 'Adding this inverse axiom would merge or change existing representations'
        : 'No verified pair of reversed Class endpoints and free Association roles is available',
        !parameters.addNewElements || parameters.newElementPlacement==='none' ||
          !!existing.length && !parameters.updateExistingElements);
    }
  }
  return {attach,retire,protect};
}

/** Graphical Association changes are compared as ordered triples, not independent sets. */
function diffAssociationAppearances(ctx) {
  const old=objectOrEmpty(ctx.oldOntology.objectProperties);
  const neu=objectOrEmpty(ctx.newOntology.objectProperties);
  for (const iri of uniqueSorted([...Object.keys(old),...Object.keys(neu)])) {
    const owner = ownedPropertyRoute(ctx,'objectProperties',iri);
    if (standaloneOwned(ctx,'objectProperties',iri) || propertyMigrating(ctx,'objectProperties',iri) ||
        (owner?.attrs.length && !owner.associations.length)) continue;
    const inverseKey = arrayOrEmpty(neu[iri]?.inverseOf).map(peer=>propertyPairKey('objectProperties',iri,peer))
      .find(key=>ctx.inverseChanges.attach.has(key));
    const inverseAddition = !!inverseKey;
    const before = inverseAddition && !owner
      ? {appearances:[],issue:null} : collectAssociationAppearances(ctx.oldOntology,iri,{existing:true});
    const after=collectAssociationAppearances(ctx.newOntology,iri);
    // Missing property is an empty list, not an ambiguous domain/range.
    if ((old[iri] && before.issue) || (neu[iri] && after.issue)) {
      // Not every property can be represented as an Association; importantly,
      // never delete old edges when the uploaded property's pairings are unknown.
      if (before.appearances.length || after.appearances.length ||
          arrayOrEmpty(old[iri]?._graphics).some(g=>g?.elementTypeName==='Association') ||
          (neu[iri] && arrayOrEmpty(neu[iri].domain).length &&
           arrayOrEmpty(neu[iri].range).length)) {
        ctx.note('ASSOCIATION_PAIRINGS_UNRESOLVED',
          `Association ${iri}: ${before.issue || after.issue}; graphical changes deferred`,iri);
      }
      continue;
    }
    const a=new Map(before.appearances.map(p=>[associationAppearanceKey(p),p]));
    const b=new Map(after.appearances.map(p=>[associationAppearanceKey(p),p]));
    if (ctx.inverseChanges.protect.has(iri)) {
      if ([...a.keys()].some(key=>!b.has(key)) || [...b.keys()].some(key=>!a.has(key)))
        ctx.note('ASSOCIATION_INVERSE_RESTRUCTURE_DEFERRED',
          `Association ${iri}: the saved roles are kept until the Association migration can be verified`,iri);
      continue;
    }
    const carriesChains = arrayOrEmpty(ctx.oldOntology._propertyChainOwners).some(record=>
      record.role!=='ObjectProperty' && (record.chains.length || record.ambiguous) &&
      owner?.associations.some(item=>item.elementId===record.elementId));
    if (carriesChains && [...a.keys()].some(key=>!b.has(key))) {
      ctx.note('ASSOCIATION_PROPERTY_CHAINS_UNRESOLVED',
        `Association ${iri}: changing the Association occurrence would affect existing property chains and needs Review`,iri);
      continue;
    }
    const removed = [...a].filter(([key])=>!b.has(key)).map(([,value])=>value);
    const added = [...b].filter(([key])=>!a.has(key)).map(([,value])=>value);
    if (owner?.associations.length && removed.length && added.length &&
        ctx.parameters.missingRelationships!=='delete') {
      if (ctx.parameters.missingRelationships==='review' && ctx.parameters.updateExistingElements &&
          ctx.importSettings.showClasses!==false && ctx.importSettings.showObjectProperties!==false &&
          ctx.importSettings.showObjectPropertiesType_graph===true) {
        const [previous] = removed, [next] = added;
        const id = owner.associations[0].elementId;
        const roleData = ({propertyIri,domainIri,rangeIri,...appearance})=>appearance;
        const exact = removed.length===1 && added.length===1 && owner.associations.length===1 &&
          same(roleData(previous),roleData(next)) &&
          !owner.attrs.length && !owner.boxes.length && ctx.parameters.addNewElements &&
          ctx.parameters.newElementPlacement!=='none' && completeReviewSource(ctx.newOntology) &&
          simpleSavedAssociation(ctx.oldOntology,ctx.oldOntology._diagramElements?.[id],iri) &&
          [next.domainIri,next.rangeIri].every(peer=>savedNamedBoxId(ctx.oldOntology,'Class','Class',peer));
        const entry = ctx.add({operation:'update',category:'relationship',bucket:'objectProperties',iri,
          field:'associationEndpoint',title:`Review Association endpoints for ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)}`,
          oldValue:previous,newValue:next});
        markPropertyReview(entry,{iri,representation:'Association (Name)',field:'Domain → Range',
          before:removed.flatMap(value=>[value.domainIri,value.rangeIri]),after:added.flatMap(value=>[value.domainIri,value.rangeIri])},
          {kind:'association',action:'replace',bucket:'objectProperties',iri,elementId:id,value:previous,next},
          exact?null:'The saved Association or the replacement endpoints could not be verified');
      } else ctx.note('PROPERTY_DOMAIN_REVIEW','The existing Association is kept by the missing relationship policy.',iri);
      continue;
    }
    for (const [key,value] of b) if (!a.has(key)) ctx.add({
      operation:'add',category:'relationship',bucket:'objectProperties',
      field:'associationLinks',title:`Association: add ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)} (${namedEntity(value.domainIri,ctx.newOntology,ctx.oldOntology)} → ${namedEntity(value.rangeIri,ctx.newOntology,ctx.oldOntology)})`,
      description:'New graphical Association occurrence (Name plus NameInv when an explicit inverse pair can be merged)',newValue:inverseAddition ? {...value,inverseRoleOwnerId:ctx.inverseChanges.attach.get(inverseKey)} :
        {...value,inversePartnerIri:undefined}
    });
    for (const [key,value] of a) if (!b.has(key)) {
      const entry = ctx.add({
      operation:'remove',category:'relationship',bucket:'objectProperties',
      field:'associationLinks',title:`Association: remove ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)} (${namedEntity(value.domainIri,ctx.newOntology,ctx.oldOntology)} → ${namedEntity(value.rangeIri,ctx.newOntology,ctx.oldOntology)})`,
      uncertain:arrayOrEmpty(ctx.oldOntology._propertyRelationOwners).some(owner=>
        owner.representation==='association' && owner.propertyIri===iri &&
        owner.domainIri===value.domainIri && owner.rangeIri===value.rangeIri &&
        (owner.ambiguous || owner.references.length))
          ? 'The Association end has property relation rows whose ownership must be preserved during removal' : null,
      description:'Graphical Association occurrence missing from uploaded ontology',oldValue:ctx.inverseChanges.retire.has(iri)
        ? {...value,inversePartnerIri:ctx.inverseChanges.retire.get(iri).partnerIri,
          inverseRoleRetirement:ctx.inverseChanges.retire.get(iri)} : value
      });
      if (ctx.parameters.missingRelationships==='review' && ctx.parameters.updateExistingElements &&
          ctx.importSettings.showClasses!==false && ctx.importSettings.showObjectProperties!==false &&
          ctx.importSettings.showObjectPropertiesType_graph===true) {
        const graphic = owner?.associations.length===1 && ctx.oldOntology._diagramElements?.[owner.associations[0].elementId];
        const safe = !entry.reason || entry.reason==='Deletion requested; graphical ownership and dependencies must be checked';
        const exact = !neu[iri] && graphic && owner.attrs.length===0 &&
          simpleSavedAssociation(ctx.oldOntology,graphic,iri) &&
          completeReviewSource(ctx.newOntology) && propertyReviewAbsent(ctx,iri,'objectProperties');
        markPropertyReview(entry,{iri,representation:'Association (Name)',field:'Domain → Range',
          before:[value.domainIri,value.rangeIri],after:[]},
          exact ? {kind:'association',action:'remove',bucket:'objectProperties',iri,elementId:graphic.elementId,value} : null,
          exact?null:safe?'The Association is shared, referenced, or contains other data':entry.reason);
      }
    }
  }
}

/**
 * Multiplicity updates belong to an existing graphical Association occurrence,
 * not a property IRI in isolation. A different Class pair using the same IRI
 * must never be overwritten. A new appearance gets its multiplicity during
 * line creation. Missing multiplicity is a row deletion controlled by
 * missingCompartmentRows; changing an existing value requires updateExistingElements.
 */
function diffAssociationMultiplicities(ctx) {
  // When the user disables rendering cardinality restrictions as Association
  // multiplicities, the absence of a prepared value does NOT mean that an
  // existing graphical value should be cleared (even with Delete selected).
  if ((ctx.importSettings?.showPropertyRestrictions ?? true)!==true ||
      (ctx.importSettings?.showObjectCardinalityRestrictionsAsMultiplicity ?? true)!==true)
    return;
  const old=objectOrEmpty(ctx.oldOntology.objectProperties);
  const neu=objectOrEmpty(ctx.newOntology.objectProperties);
  for (const iri of uniqueSorted([...Object.keys(old),...Object.keys(neu)])) {
    if (!old[iri] || !neu[iri]) continue;
    const before=collectAssociationAppearances(ctx.oldOntology,iri,{existing:true});
    const after=collectAssociationAppearances(ctx.newOntology,iri);
    if (before.issue || after.issue) continue;
    const oldEntries=new Map(before.appearances.map(a=>[associationAppearanceKey(a),a]));
    const newEntries=new Map(after.appearances.map(a=>[associationAppearanceKey(a),a]));
    const multiple=oldEntries.size>1 || newEntries.size>1;
    if (multiple && String(old[iri].multiplicity ?? '')!==String(neu[iri].multiplicity ?? '')) {
      ctx.note('ASSOCIATION_MULTIPLICITY_PAIRINGS_AMBIGUOUS',
        `Association ${iri}: one property has multiple drawn Class pairs; multiplicity must be specified per occurrence`,iri);
      continue;
    }
    for (const [key,a] of oldEntries) {
      const b=newEntries.get(key);
      if (!b) continue; // Add/remove of the whole Association is handled separately.
      const oldMult=String(old[iri].multiplicity ?? '');
      const newMult=String(neu[iri].multiplicity ?? '');
      if (oldMult===newMult) continue;
      if (oldMult && !newMult && arrayOrEmpty(ctx.newOntology.classes?.[a.domainIri]?.restrictions).some(row=>
          row.inverseExpression && row.onClass===a.rangeIri &&
          (arrayOrEmpty(neu[iri].inverseOf).includes(row.onProperty) ||
           arrayOrEmpty(neu[row.onProperty]?.inverseOf).includes(iri)))) {
        ctx.note('INVERSE_RESTRICTION_REVIEW','An existing inverse Association multiplicity requires Review',iri);
        continue;
      }
      const operation=newMult==='' ? 'remove' : 'update';
      const appearance={propertyIri:iri,domainIri:a.domainIri,rangeIri:a.rangeIri};
      ctx.add({operation,category:'compartment',bucket:'objectProperties',iri,
        field:'associationMultiplicity',
        title:`Association ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)}: ${newMult==='' ? 'remove' : 'set'} multiplicity (${namedEntity(a.domainIri,ctx.newOntology,ctx.oldOntology)} → ${namedEntity(a.rangeIri,ctx.newOntology,ctx.oldOntology)})`,
        oldValue:{...appearance,multiplicity:oldMult},
        newValue:{...appearance,multiplicity:newMult}});
    }
  }
}

/** Each OWL property has its own characteristic flags; an explicit inverse
 * pair puts those flags on different ends of the SAME Association line.
 * Compare only occurrences that already exist in BOTH ontologies: a new line
 * gets its full set of flags on creation, not a second in-place operation.
 * Removals are controlled by missingCompartmentRows, not relationships.
 */
function diffAssociationCharacteristics(ctx) {
  const old=objectOrEmpty(ctx.oldOntology.objectProperties);
  const neu=objectOrEmpty(ctx.newOntology.objectProperties);
  for (const iri of uniqueSorted([...Object.keys(old),...Object.keys(neu)])) {
    if (!old[iri] || !neu[iri]) continue;
    const before=collectAssociationAppearances(ctx.oldOntology,iri,{existing:true});
    const after=collectAssociationAppearances(ctx.newOntology,iri);
    if (before.issue || after.issue) {
      if (Object.keys(ASSOCIATION_CHARACTERISTICS).some(name=>
        Boolean(old[iri].characteristics?.[name])!==Boolean(neu[iri].characteristics?.[name])))
        ctx.note('ASSOCIATION_CHARACTERISTICS_PAIRINGS_UNRESOLVED',
          `Association ${iri}: characteristic end could not be matched safely`,iri);
      continue;
    }
    const existing=new Map(before.appearances.map(a=>[associationAppearanceKey(a),a]));
    const incoming=new Map(after.appearances.map(a=>[associationAppearanceKey(a),a]));
    for (const [key,a] of existing) {
      if (!incoming.has(key)) continue;
      for (const characteristic of Object.keys(ASSOCIATION_CHARACTERISTICS)) {
        const beforeValue=old[iri].characteristics?.[characteristic]===true;
        const afterValue=neu[iri].characteristics?.[characteristic]===true;
        if (beforeValue===afterValue) continue;
        const appearance={propertyIri:iri,domainIri:a.domainIri,rangeIri:a.rangeIri,
          characteristic,enabled:true};
        const operation=afterValue ? 'add' : 'remove';
        ctx.add({operation,category:'compartment',bucket:'objectProperties',iri,
          field:'associationCharacteristic',
          title:`Association ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)}: `+
            `${operation==='add' ? 'enable' : 'remove'} ${characteristic} `+
            `(${namedEntity(a.domainIri,ctx.newOntology,ctx.oldOntology)} → `+
            `${namedEntity(a.rangeIri,ctx.newOntology,ctx.oldOntology)})`,
          oldValue:beforeValue ? appearance : null,
          newValue:afterValue ? appearance : null});
      }
    }
  }
}

/** A SuperProperty row belongs to one particular Association end. New
 * Associations already carry their superproperties when created.
 */
/** Association Annotation/AnnotationInv rows are compared as multisets by
 * full Type + Value + Language. A property may have several physical line
 * occurrences; each common, unambiguously paired occurrence gets its own
 * approved row tasks. New lines already carry their complete annotations.
 * Unresolvable endpoint pairings must never fall back to an arbitrary line.
 */
function diffAssociationAnnotations(ctx) {
  const old=objectOrEmpty(ctx.oldOntology.objectProperties);
  const neu=objectOrEmpty(ctx.newOntology.objectProperties);
  for (const iri of uniqueSorted([...Object.keys(old),...Object.keys(neu)])) {
    if (!old[iri] || !neu[iri] ||
        !arrayOrEmpty(old[iri]._graphics).some(g=>g?.elementTypeName==='Association')) continue;
    const {removed,added}=multisetDelta(effectiveAnnotations(old[iri]),
      effectiveAnnotations(neu[iri]),'annotations');
    if (!removed.length && !added.length) continue;
    const newAnnotationCounts=collectedCounts(effectiveAnnotations(neu[iri]),'annotations');
    const before=collectAssociationAppearances(ctx.oldOntology,iri,{existing:true});
    const after=collectAssociationAppearances(ctx.newOntology,iri);
    if (before.issue || after.issue) {
      ctx.note('ASSOCIATION_ANNOTATIONS_UNRESOLVED',
        `Association ${iri}: annotation end could not be matched safely`,iri);
      continue;
    }
    const incoming=new Set(after.appearances.map(associationAppearanceKey));
    for (const appearance of before.appearances) {
      if (!incoming.has(associationAppearanceKey(appearance))) continue;
      for (const [operation,items] of [['remove',removed],['add',added]]) {
        for (const annotation of items) {
          const value={propertyIri:iri,domainIri:appearance.domainIri,
            rangeIri:appearance.rangeIri,annotation,
            // The whole semantic row is gone: ALL identical graphical roots
            // are safe to remove, including duplicated original-import rows.
            ...(operation==='remove' ?
              {removeAll:!newAnnotationCounts.has(rowFingerprint(annotation,'annotations'))} : {})};
          ctx.add({operation,category:'annotation',bucket:'objectProperties',iri,
            field:'associationAnnotation',
            title:`Association ${namedEntity(iri,ctx.newOntology,ctx.oldOntology)}: `+
              `${operation} ${rowTitle('annotations',annotation,operation==='add' ?
                ctx.newOntology : ctx.oldOntology)} `+
              `(${namedEntity(appearance.domainIri,ctx.newOntology,ctx.oldOntology)} → `+
              `${namedEntity(appearance.rangeIri,ctx.newOntology,ctx.oldOntology)})`,
            oldValue:operation==='remove'?value:null,
            newValue:operation==='add'?value:null});
        }
      }
    }
  }
}

/** Plan edits only on the exact element and role that owns the saved rows. */
function diffPropertyChains(ctx) {
  const {oldOntology,newOntology,importSettings:settings,parameters,chainProjection} = ctx;
  if (settings.showObjectProperties===false || settings.showObjectPropertiesPropertyChains===false) return;
  const byProperty = new Map();
  for (const owner of arrayOrEmpty(oldOntology._propertyChainOwners)) {
    if (!byProperty.has(owner.propertyIri)) byProperty.set(owner.propertyIri,[]);
    byProperty.get(owner.propertyIri).push(owner);
  }
  const incompleteUpload = chainProjection.invalid.has(null) ||
    arrayOrEmpty(newOntology.sourceRdfQuads).some(quad=>quad.predicate?.value===OWL+'imports');
  for (const [iri,owners] of byProperty) {
    if (!newOntology.objectProperties?.[iri]) continue;
    const owner = owners[0];
    const existing = new Map(owners.flatMap(item=>item.chains).map(chain=>[propertyChainIdentity(chain),chain]));
    const desired = chainProjection.byProperty.get(iri) ?? new Map();
    const removed = [...existing].filter(([key])=>!desired.has(key));
    const added = [...desired].filter(([key])=>!existing.has(key));
    if (!removed.length && !added.length) continue;
    const graphic = oldOntology._diagramElements?.[owner.elementId];
    const route = ownedPropertyRoute(ctx,'objectProperties',iri);
    const standalone = owner.role==='ObjectProperty';
    const appearances = !standalone && collectAssociationAppearances(newOntology,iri);
    if (!standalone && (settings.showClasses===false || settings.showObjectPropertiesType_graph!==true)) continue;
    const ownerUnverified = owners.length!==1 || owner.ambiguous || graphic?.semanticKeyStatus!=='unique' ||
      (standalone ? route?.boxes.length!==1 || !!route.attrs.length || !!route.associations.length :
        !!route?.attrs.length || !!route?.boxes.length || appearances.issue ||
        !appearances.appearances.some(item=>item.domainIri===owner.domainIri && item.rangeIri===owner.rangeIri));
    const uncertain = ownerUnverified ? 'The property chain has no unique, unchanged diagram owner' :
      chainProjection.invalid.has(iri) || incompleteUpload && removed.length
        ? 'The upload may omit or contain an incomplete chain for this property' : null;
    const keepReplacement = !parameters.updateExistingElements || parameters.missingRelationships!=='delete' ||
      parameters.missingCompartmentRows!=='delete';
    for (const [operation,items] of [['remove',removed],['add',added]]) {
      for (const [,chain] of items) {
        const value = {propertyIri:iri,ownerElementId:owner.elementId,ownerRole:owner.role,chain,
          domainIri:owner.domainIri,rangeIri:owner.rangeIri};
        ctx.add({operation,category:'compartment',bucket:'objectProperties',iri,field:'associationPropertyChain',
          title:`${namedEntity(iri,newOntology,oldOntology)}: ${operation} property chain ${rowTitle('propertyChains',chain,newOntology)}`,
          uncertain:uncertain || (operation==='add' && removed.length && keepReplacement
            ? 'The existing chain is kept by sync settings, so its replacement requires Review' : null),
          ...(operation==='add' ? {newValue:value} : {oldValue:value})});
      }
    }
  }
}

function collectSymmetric(ontology, bucket, field) {
  const pairs = new Map();
  for (const [source, item] of Object.entries(objectOrEmpty(ontology[bucket]))) {
    for (const target of arrayOrEmpty(item?.[field])) {
      if (typeof target !== 'string') continue;
      const nodes = [source, target].sort();
      const key = JSON.stringify(nodes);
      pairs.set(key, nodes);
    }
  }
  // An owl:AllDisjointClasses group expresses every unordered binary
  // disjointness pair. The graphical reader also reconstructs those pairs.
  // Expand groups on BOTH sides so a group-to-binary representation change
  // cannot be mistaken for removed semantic disjointness axioms.
  if (bucket === 'classes' && field === 'disjointWith') {
    for (const group of arrayOrEmpty(ontology.allDisjointClasses)) {
      const names = uniqueSorted(arrayOrEmpty(group).filter(v =>
        typeof v === 'string' && v && !v.startsWith('_:')));
      for (let i = 0; i < names.length; i++) {
        for (let j = i + 1; j < names.length; j++) {
          const pair = [names[i], names[j]];
          pairs.set(JSON.stringify(pair), pair);
        }
      }
    }
  }
  return pairs;
}
function diffSymmetric(ctx, disjointGroupPairs) {
  for (const definition of ctx.managedForks?.values() ?? [])
    for (const pair of definition.pairs) disjointGroupPairs.add(pair);
  const forkPairs = new Set(arrayOrEmpty(ctx.oldOntology._disjointForkGroups).flatMap(disjointMemberPairs));
  const unresolvedMixedGroups = arrayOrEmpty(ctx.newOntology.mixedDisjointClassGroups).filter(group=>!group.enumerations.length);
  const unknownDisjointMembers = arrayOrEmpty(ctx.newOntology.unprocessedAxioms)
    .some(axiom=>['UnresolvedDisjointClassGroup','UnresolvedAnonymousDisjointUnion','MalformedDisjointUnion']
      .includes(axiom.type)) ||
    unresolvedMixedGroups.some(group=>!group.named.length);
  const unresolvedMixedMembers = new Set(unresolvedMixedGroups.flatMap(group=>group.named));
  const markedForkOwners = new Set(arrayOrEmpty(ctx.oldOntology._forkDefinitions)
    .filter(fork=>fork.complete || fork.disjoint).map(fork=>fork.superclassIri));
  const overlappingUnionPairs = new Set(arrayOrEmpty(ctx.newOntology.anonymousDisjointUnions)
    .filter(axiom=>axiom.projection && markedForkOwners.has(axiom.owner))
    .flatMap(axiom=>disjointMemberPairs(axiom.projection.named)));
  for (const spec of SYMMETRIC_RELATIONS) {
    const before = collectSymmetric(ctx.oldOntology, spec.bucket, spec.field);
    const after = collectSymmetric(ctx.newOntology, spec.bucket, spec.field);
    for (const key of uniqueSorted([...before.keys(), ...after.keys()])) {
      const a = before.get(key), b = after.get(key);
      if (Boolean(a) === Boolean(b) || (spec.field==='disjointWith' && spec.bucket==='classes' && disjointGroupPairs.has(key))) continue;
      const pair = b || a;
      if (spec.bucket==='classes' && pair.every(iri=>!isAbsoluteIri(iri))) continue;
      if (spec.field==='equivalentClasses' && ctx.equivalentGroupOwnsPair(pair)) continue;
      if (Object.hasOwn(propertyBuckets,spec.bucket) &&
          pair.some(iri=>standaloneOwned(ctx,spec.bucket,iri) || propertyMigrating(ctx,spec.bucket,iri))) continue;
      const op = b ? 'add' : 'remove';
      if (op==='add' && spec.bucket==='classes' && spec.field==='disjointWith' &&
          ctx.anonymousDisjointGroups.pairs.has(key)) continue;
      let uncertain;
      if (spec.field==='disjointWith' && spec.bucket==='classes' && ctx.parameters.missingRelationships!=='keep') {
        if (forkPairs.has(key)) uncertain = 'Disjointness marked on a HorizontalFork requires Review';
        if (op==='remove' && (unknownDisjointMembers || pair.some(iri=>unresolvedMixedMembers.has(iri))))
          uncertain = 'An unresolved disjoint class group may still include this pair';
      }
      if (op==='add' && spec.field==='disjointWith' && spec.bucket==='classes' && overlappingUnionPairs.has(key))
        uncertain = 'An existing marked HorizontalFork needs Review before changing this DisjointUnion';
      if (spec.field === 'complementOf') {
        if (op==='add' && pair.some((iri,index)=>
          [...collectClassExpressionSet(ctx.oldOntology.classes?.[iri],
            'equivalentClassExpressions',ctx.oldOntology).accepted.values()]
            .some(expression=>expression.namedComplementIri===pair[1-index]))) continue;
        if (pair[0] === pair[1] || !pair.every(isAbsoluteIri))
          uncertain = 'ComplementOf graphics require two distinct named Classes';
        else if (op === 'remove' && (arrayOrEmpty(ctx.newOntology.unprocessedAxioms).length ||
            pair.some(iri => arrayOrEmpty(ctx.newOntology.classes?.[iri]?.equivalentClassExpressions).length)))
          uncertain = 'A complex or unprocessed axiom may still express this complement';
      }
      ctx.add({ operation: op, category: 'relationship', bucket: spec.bucket,
        field: spec.field, uncertain,
        title: `${op === 'add' ? 'Added' : 'Removed'} ${spec.label.toLowerCase()}: ${pair.map(iri => namedEntity(iri, ctx.newOntology, ctx.oldOntology)).join(' ↔ ')}`,
        oldValue: a ?? null, newValue: b ?? null });
    }
  }
}

// owl:sameAs / owl:differentFrom are symmetric. The diagram reader can
// emit A->B AND B->A, while N3 may contain only one asserted direction.
function collectSymmetricIndividualFacts(ontology, predicate) {
  const result = new Map();
  for (const [source, individual] of Object.entries(objectOrEmpty(ontology.individuals))) {
    for (const fact of arrayOrEmpty(individual?.objFacts)) {
      if (fact?.p !== predicate || typeof fact.object !== 'string' || fact.negative === true) continue;
      const pair = [source, fact.object].sort();
      result.set(JSON.stringify(pair), pair);
    }
  }
  // OWL AllDifferent supplies n-ary distinctness independently of explicit
  // owl:differentFrom triples. Expand both snapshots to the same pair view,
  // as done for AllDisjointClasses; do not invent asserted objFacts.
  if (predicate === OWL+'differentFrom') {
    for (const group of arrayOrEmpty(ontology.allDifferent)) {
      const names=uniqueSorted(arrayOrEmpty(group).filter(iri=>
        typeof iri==='string' && !!iri && !iri.startsWith('_:')));
      for(let i=0;i<names.length;i++)for(let j=i+1;j<names.length;j++) {
        const pair=[names[i],names[j]];
        result.set(JSON.stringify(pair),pair);
      }
    }
  }
  return result;
}
function diffIndividualSymmetric(ctx) {
  for (const [predicate, description] of Object.entries(INDIVIDUAL_SYMMETRIC)) {
    const before = collectSymmetricIndividualFacts(ctx.oldOntology, predicate);
    const same = predicate===OWL+'sameAs';
    const after = same ? ctx.sameIndividualGroups.after : ctx.differentPairsAfter;
    for (const key of uniqueSorted([...before.keys(), ...after.keys()])) {
      const a = before.get(key), b = after.get(key);
      if (Boolean(a) === Boolean(b)) continue;
      const pair = b || a, op = b ? 'add' : 'remove';
      if (same ? ctx.sameIndividualGroups.ownsPair(pair) : ctx.differentGroupPairs.has(key)) continue;
      ctx.add({ operation: op, category: 'relationship', bucket: 'individuals', field: predicate,
        title: `${op === 'add' ? 'Added' : 'Removed'} ${description.toLowerCase()}: ${pair.map(iri => namedEntity(iri, ctx.newOntology, ctx.oldOntology)).join(' ↔ ')}`,
        oldValue: a ?? null, newValue: b ?? null });
    }
  }
}

const individualFactRoots = {
  sameAs:'SameIndividuals', differentFrom:'DifferentIndividuals',
  direct:['Property','IsNegativeAssertion','Annotation'],
  inverse:['InvProperty','InvIsNegativeAssertion','AnnotationInv']
};

export function individualFactReviewVisible(field,value,settings) {
  if (settings.showIndividuals===false || settings.showIndividualsType_object===false) return false;
  const toggle = field==='dataFacts' ? 'DataPropertyAssertions' : 'ObjectPropertyAssertions';
  if (['objFacts','dataFacts'].includes(field))
    return settings['showIndividuals'+(value.negative===true?'Negative':'')+toggle]!==false;
  const family = field===OWL+'sameAs'?'Same':'Different';
  return settings['show'+family+'Individuals']!==false && settings['show'+family+'IndividualsType_text']!==false;
}

function plainIndividualFactCells(row,root,fields) {
  const sub = row?.subCompartments;
  const wrapper = sub?.[root], cells = wrapper?.[root];
  return isRecord(cells) && Object.keys(sub).length===1 && Object.keys(wrapper).length===1 &&
    Object.entries(cells).every(([name,cell])=>fields.includes(name) && isRecord(cell) &&
      Object.entries(cell).every(([key,value])=>['input','value'].includes(key) && (value==null || typeof value==='string')));
}

function factDatatypeIri(text,prefixes) {
  const name = text?.trim();
  if (!name) return DATATYPE_XSD+'string';
  return name.includes(':') ? associationNameIri(name,prefixes) :
    datatypeExpressionIri({IRItype:'simpleIRI',value:name},prefixes);
}

export function savedIndividualFactReview(diagram,iri,field,value) {
  const graphics = Object.values(objectOrEmpty(diagram._diagramElements));
  if (graphics.some(g=>g.elementTypeName==='ObjectList')) return null;
  const relation = Object.hasOwn(INDIVIDUAL_SYMMETRIC,field);
  const object = field==='objFacts', data = field==='dataFacts', kind = relation?'relation':object?'link':'data';
  if (!relation && !object && !data || !value) return null;
  const members = relation ? value : object ? [iri,value.object] : [iri];
  if (!Array.isArray(members) || members.length!==(data?1:2) || !members.every(isAbsoluteIri) ||
      new Set(members).size!==members.length || !relation && !isAbsoluteIri(value.p)) return null;
  const ownerIds = members.map(name=>savedNamedBoxId(diagram,'Individual','Object',name));
  const [from,to] = ownerIds;
  if (ownerIds.some(id=>!id)) return null;
  const prefixes = {...IMPLICIT_NAMESPACE_PREFIXES,...diagram.prefixes};
  const name = input=>associationNameIri(input,prefixes);
  if (ownerIds.some((id,index)=>name(storedClassRows(diagram,id,'Name')[0]?.input ??
      storedClassRows(diagram,id,'Name')[0]?.value)!==members[index])) return null;
  const incident = (g,id)=>[g.startElement,g.endElement,g.targetId].includes(id);
  const between = g=>incident(g,from) && incident(g,to);
  // A standalone assertion may share this fact, even if its own key is unresolved.
  if (!relation && graphics.some(g=>g.elementTypeName==='linePropertyObject' && incident(g,from))) return null;

  if (data) {
    if (value.lang || typeof value.value!=='string') return null;
    const root = value.negative===true?'NegativeDataPropertyAssertion':'DataPropertyAssertion';
    const rows = storedClassRows(diagram,from,root);
    const matches = [];
    for (const row of rows) {
      if (!plainIndividualFactCells(row,root,['Property','Value','Type'])) return null;
      const p = name(storedClassCell(row,root,'Property'));
      const literal = storedClassCell(row,root,'Value');
      const dt = factDatatypeIri(storedClassCell(row,root,'Type'),prefixes);
      if (!p || literal==null || !dt) return null;
      if (p===value.p && literal===value.value && dt===(value.dt || DATATYPE_XSD+'string'))
        matches.push({id:from,compartmentId:row.compartmentId});
    }
    return matches.length===1 ? {kind,ownerIds,root,rows:matches} : null;
  }

  if (relation) {
    const sameAs = field===OWL+'sameAs';
    const lineType = sameAs?'SameAsIndivid':'DifferentIndivid';
    const groupType = sameAs?'SameAsIndivids':'DifferentIndivids';
    const root = sameAs?individualFactRoots.sameAs:individualFactRoots.differentFrom;
    if (graphics.some(g=>g.elementTypeName===lineType && between(g))) return null;
    for (const group of graphics.filter(g=>g.elementTypeName===groupType)) {
      const connected = ownerIds.map(id=>graphics.some(g=>incident(g,id) && incident(g,group.elementId)));
      if (connected.every(Boolean) || group.semanticKeyStatus!=='unique' && connected.some(Boolean)) return null;
    }
    const matches = [];
    for (const [index,id] of ownerIds.entries()) {
      let count = 0;
      for (const row of storedClassRows(diagram,id,root)) {
        if (!plainIndividualFactCells(row,root,['Individual'])) return null;
        const target = name(storedClassCell(row,root,'Individual'));
        if (!target) return null;
        if (target===members[1-index]) {
          matches.push({id,compartmentId:row.compartmentId});
          count++;
        }
      }
      if (count>1) return null;
    }
    return matches.length ? {kind,ownerIds,root,rows:matches} : null;
  }

  if (Object.hasOwn(INDIVIDUAL_SYMMETRIC,value.p)) return null;
  const matching = [];
  for (const line of graphics.filter(g=>g.elementTypeName==='LinkObject' && between(g))) {
    const id = line.elementId;
    const rows = diagram._compartmentIndex?.[id]?.all;
    if (line.type!=='Line' || line.semanticKeyStatus!=='unique' || line.targetId || populatedCells(line.data) ||
        !Array.isArray(rows) || graphics.some(g=>incident(g,id))) return null;
    const roles = {};
    for (const [direction,[property,flag,annotation]] of Object.entries({
      direct:individualFactRoots.direct,inverse:individualFactRoots.inverse
    })) {
      const props = storedClassRows(diagram,id,property), flags = storedClassRows(diagram,id,flag);
      const rawName = props[0]?.input ?? props[0]?.value ?? '';
      const propertyIri = name(rawName);
      const rawFlag = flags[0]?.input ?? flags[0]?.value ?? '';
      if (props.length>1 || flags.length>1 || [...props,...flags].some(r=>populatedCells(r?.subCompartments)) ||
          typeof rawName!=='string' || (rawName.trim() && !propertyIri) ||
          !['','true','false'].includes(String(rawFlag).trim().toLowerCase())) return null;
      const notes = storedClassRows(diagram,id,annotation).map(row=>{
        const wrapper = row?.subCompartments?.[annotation];
        if (!wrapper || Object.keys(row.subCompartments).length!==1) return null;
        const cells = wrapper[annotation] ?? wrapper;
        if (wrapper[annotation] && Object.keys(wrapper).length!==1) return null;
        return reviewAnnotationCells({...row,subCompartments:{Annotation:{Annotation:cells}}},prefixes);
      });
      const negative = String(rawFlag).trim().toLowerCase()==='true';
      if (notes.includes(null) || !propertyIri && (notes.flat().length || negative)) return null;
      roles[direction] = {propertyIri,negative,annotations:notes.flat()};
    }
    const side = line.startElement===from?'direct':'inverse';
    if (roles[side].propertyIri!==value.p || roles[side].negative!==(value.negative===true)) continue;
    const allowed = Object.values(individualFactRoots).filter(Array.isArray).flat();
    if (rows.some(row=>!allowed.includes(row.name))) return null;
    const other = roles[side==='direct'?'inverse':'direct'];
    matching.push({kind,ownerIds,side,lineId:id,other:other.propertyIri,annotations:roles[side].annotations});
  }
  return matching.length===1 ? matching[0] : null;
}

function uploadedIndividualAssertions(ontology) {
  const key = (subject,property,object,datatype,language,negative)=>
    JSON.stringify([subject,property,object,datatype,language,negative]);
  const termKey = (subject,property,term,negative)=>key(subject,property,term?.value,
    term?.termType==='Literal' ? term.datatype?.value ?? term.datatype ?? DATATYPE_XSD+'string' : null,
    term?.language || '',negative);
  const supported = term=>['Literal','NamedNode'].includes(term?.termType);
  const facts = new Set(), negative = new Map();
  const roots = [OWL+'sourceIndividual',OWL+'assertionProperty',OWL+'targetIndividual',OWL+'targetValue'];
  for (const q of arrayOrEmpty(ontology.sourceRdfQuads)) {
    const predicate = q.predicate?.value;
    if (q.subject?.termType==='NamedNode' && supported(q.object))
      facts.add(termKey(q.subject.value,predicate,q.object,false));
    if (!roots.includes(predicate)) continue;
    const id = JSON.stringify([q.subject?.termType,q.subject?.value]);
    if (!negative.has(id)) negative.set(id,new Map());
    const parts = negative.get(id);
    if (!parts.has(predicate)) parts.set(predicate,[]);
    parts.get(predicate).push(q.object);
  }
  const bySubject = new Map();
  for (const parts of negative.values()) {
    const subjects = new Set((parts.get(roots[0]) ?? [])
      .filter(term=>term?.termType==='NamedNode').map(term=>term.value));
    for (const subject of subjects) {
      if (!bySubject.has(subject)) bySubject.set(subject,[]);
      bySubject.get(subject).push(parts);
    }
  }
  return (subject,field,fact)=>{
    const data = field==='dataFacts';
    if (!data && field!=='objFacts') return false;
    const value = key(subject,fact.p,data?fact.value:fact.object,data?fact.dt || DATATYPE_XSD+'string':null,
      data?fact.lang || '':'',fact.negative===true);
    if (fact.negative!==true) return facts.has(value);
    return (bySubject.get(subject) ?? []).some(parts=>
      (parts.get(roots[1]) ?? []).some(term=>term?.termType==='NamedNode' && term.value===fact.p) &&
      (parts.get(roots[data?3:2]) ?? []).some(term=>supported(term) && termKey(subject,fact.p,term,true)===value));
  };
}

function markIndividualFactReviews(ctx,result) {
  const {parameters,oldOntology,newOntology,importSettings} = ctx;
  if (!parameters.updateExistingElements) return;
  let stillUploaded;
  for (const entry of result.changes) {
    const {iri,field,operation,bucket,oldValue:value} = entry;
    if (operation!=='remove' || bucket!=='individuals' ||
        !['dataFacts','objFacts',...Object.keys(INDIVIDUAL_SYMMETRIC)].includes(field) ||
        !individualFactReviewVisible(field,value,importSettings)) continue;
    const match = savedIndividualFactReview(oldOntology,iri,field,value);
    const rules = field==='dataFacts'?[parameters.missingCompartmentRows]:
      field==='objFacts' && match && !match.other && !match.annotations.length?[parameters.missingRelationships]:
      [parameters.missingRelationships,parameters.missingCompartmentRows];
    if (!rules.includes('review')) continue;
    if (rules.includes('keep')) {
      entry.status = 'kept';
      entry.requestedPolicy = 'keep';
      entry.reason = 'The sync settings keep this assertion or its compartment rows';
      continue;
    }
    const representation = match?.root || (field==='objFacts' ?
      match ? 'LinkObject ('+individualFactRoots[match.side][0]+')' : 'Object assertion' :
      field==='dataFacts'?'Data assertion':field===OWL+'sameAs'?'SameIndividuals':'DifferentIndividuals');
    const factReview = {representation,subject:iri ?? value[0],property:value.p ?? field,
      ...(field==='dataFacts' ? {literal:value.value,datatype:value.dt || DATATYPE_XSD+'string'} :
        {object:value.object ?? value[1]}),negative:value.negative===true,
      ...(match?.other ? {remainingRole:match.other} : {}),
      annotations:match?.annotations ?? []};
    entry.factReview = factReview;
    entry.status = 'review';
    entry.requestedPolicy = 'review';
    stillUploaded ??= uploadedIndividualAssertions(newOntology);
    if (!match || !completeReviewSource(newOntology) || stillUploaded(iri,field,value) ||
        match.annotations?.length && importSettings.showIndividualAnnotations===false) {
      entry.reason = 'The saved assertion, its annotations, or its other representations could not be verified';
      entry.reviewBlocker = reviewSourceBlocker(newOntology) ||
        (stillUploaded(iri,field,value) && keepReviewBlocker('source','The same assertion is still present in the uploaded RDF.',
          'Compare the predicate, target or literal, and assertion polarity in the upload.')) ||
        (match?.annotations?.length && importSettings.showIndividualAnnotations===false &&
          reviewImportSetting('Individuals → Annotations','The saved assertion has annotations hidden by the project import settings.')) ||
        keepReviewBlocker('owner','The assertion has no uniquely verified saved carrier.',
          'Check the listed Individual’s fact rows, LinkObject roles, and any standalone assertion boxes for another copy.');
      continue;
    }
    entry.reviewDelete = {individualFact:{...match,iri,field,value},annotations:factReview.annotations};
    entry.reason = 'Decide whether to remove the verified assertion';
  }
}

const reviewedAnnotationEntityTypes = {
  classes:['Class','Class','showClasses','showClassAnnotations'],
  individuals:['Individual','Object','showIndividuals','showIndividualsType_object','showIndividualAnnotations'],
  annotationProperties:['AnnotationProperty','AnnotationProperty','showAnnotationPropertyDefs'],
  dataTypes:['DataType','DataType','showDataTypes'],
  objectProperties:['ObjectProperty','ObjectProperty','showObjectProperties','showObjectPropertyAnnotations'],
  dataProperties:['DataProperty','DataProperty','showDataProperties','showDataPropertyAnnotations']
};
const reviewedAxiomFlags = {
  SubClassOf:['showClasses','showSubclasses','showSubclassesType_graph','showClassAnnotations'],
  AnonymousSubClassOf:['showClasses','showSubclasses','showSubclassesType_graph','showClassAnnotations'],
  ClassAssertion:['showClasses','showIndividuals','showIndividualsType_object','showIndividualClassAssertions','showClassAssertionsType_graph','showIndividualAnnotations'],
  SubObjectPropertyOf:['showObjectProperties','showObjectPropertiesSubObjectProperties','showObjectPropertyAnnotations'],
  DisjointClasses:['showClasses','showDisjointClasses','showDisjointClassesType_graph','showClassAnnotations'],
  Disjoint:['showClasses','showDisjointClasses','showDisjointClassesType_graph','showClassAnnotations'],
  EquivalentClass:['showClasses','showEquivalentClasses','showEquivalentClassesType_graph','showClassAnnotations'],
  ComplementOf:['showClasses','showComplementOf','showComplementOfType_graph','showClassAnnotations'],
  SameAsIndivid:['showIndividuals','showIndividualsType_object','showSameIndividuals','showSameIndividualsType_graph','showIndividualAnnotations'],
  SameAsIndivids:['showIndividuals','showIndividualsType_object','showSameIndividuals','showSameIndividualsType_graph','showSameIndividualsGraphicsGroupAsBoxes','showIndividualAnnotations'],
  DifferentIndivid:['showIndividuals','showIndividualsType_object','showDifferentIndividuals','showDifferentIndividualsType_graph','showIndividualAnnotations'],
  DifferentIndivids:['showIndividuals','showIndividualsType_object','showDifferentIndividuals','showDifferentIndividualsType_graph','showIndividualAnnotations']
};

export function reviewedAnnotationVisible({field,bucket,value},settings) {
  if (field==='connectedAnnotation') return connectedAnnotationVisible(bucket,settings,true);
  if (field==='ontologyAnnotation') return settings.showOntoAnnotations!==false;
  if (field==='axiomAnnotation') {
    const [kind,,,object,negative] = value.key;
    if (kind==='ObjectAssertion') return settings.showIndividualAnnotations!==false &&
      individualFactReviewVisible('objFacts',{negative,object},settings);
    return reviewedAxiomFlags[kind]?.every(flag=>settings[flag]!==false) &&
      (kind!=='ClassAssertion' || settings.showClassAssertionsType_graph===true) &&
      (!value.anonymousSubclass?.restriction || settings.showPropertyRestrictions!==false) &&
      (!value.anonymousSubclass?.dataValue || settings.showDataProperties!==false);
  }
  if (field==='associationAnnotation') return settings.showClasses!==false &&
    settings.showObjectProperties!==false && settings.showObjectPropertiesType_graph===true &&
    settings.showObjectPropertyAnnotations!==false;
  if (field==='attributeItems') return propertyAttributeReviewVisible({importSettings:settings},value.kind) &&
    settings[value.kind==='object'?'showObjectPropertyAnnotations':'showDataPropertyAnnotations']!==false;
  if (bucket==='classes' && settings.showClassAnnotationsType_text===false ||
      bucket==='individuals' && settings.showIndividualAnnotationType_text===false) return false;
  return reviewedAnnotationEntityTypes[bucket]?.slice(2).every(flag=>settings[flag]!==false);
}

function annotationReviewProperty(name,prefixes) {
  return standardAnnotationIri(name) ?? associationNameIri(name,{...IMPLICIT_NAMESPACE_PREFIXES,...prefixes});
}

export function savedAnnotationList(cell) {
  if (!isRecord(cell) || Object.keys(cell).some(key=>!['input','value'].includes(key))) return null;
  const lists = [cell.input,cell.value].flatMap(value=>{
    try {
      const parsed = Array.isArray(value)?value:JSON.parse(value);
      return Array.isArray(parsed)?[parsed]:[];
    } catch { return []; }
  });
  return lists[0] && (lists.length===1 || same(lists[0],lists[1])) ? lists[0] : null;
}

function savedReviewAnnotationRow(row,root,prefixes) {
  if (root==='Comment') return row?.subCompartments==null && typeof (row?.input ?? row?.value)==='string'
    ? [{p:RDFS+'comment',v:row.input ?? row.value,lang:null}] : null;
  if (root==='Annotation') return reviewAnnotationCells(row,prefixes);
  const wrapper = row?.subCompartments?.[root];
  if (!wrapper || Object.keys(row.subCompartments).length!==1 ||
      Object.hasOwn(wrapper,root) && Object.keys(wrapper).length!==1) return null;
  return reviewAnnotationCells({...row,subCompartments:{Annotation:{Annotation:wrapper[root] ?? wrapper}}},prefixes);
}

export function savedReviewedAnnotation(diagram, spec) {
  const {field,bucket,iri,value} = spec;
  const graphics = objectOrEmpty(diagram._diagramElements);
  const all = Object.values(graphics);
  const prefixes = diagram.prefixes;
  const neighbors = id=>all.filter(g=>[g.startElement,g.endElement,g.targetId].includes(id));
  const equal = (a,b)=>a && b && rowFingerprint(a,'annotations')===rowFingerprint(b,'annotations');
  const input = row=>row?.input ?? row?.value;
  const rows = id=>diagram._compartmentIndex?.[id]?.all ?? [];
  if (field==='connectedAnnotation') {
    const targets = arrayOrEmpty(diagram._connectedAnnotations).filter(item=>item.bucket===bucket &&
      item.iri===iri && (item.p===value.p || !item.p));
    const exact = targets.filter(item=>connectedAnnotationIdentity(item.annotation)===connectedAnnotationIdentity(value.annotation));
    return targets.every(item=>!item.ambiguous) &&
      new Set(targets.map(item=>connectedAnnotationIdentity(item.annotation))).size===targets.length &&
      ![value.boxId,value.connectorId].some(id=>populatedCells(graphics[id]?.data)) &&
      exact.length===1 && exact[0].boxId===value.boxId &&
      exact[0].connectorId===value.connectorId && exact[0].targetId===value.targetId &&
      !effectiveAnnotations(diagram[bucket]?.[iri]).some(annotation=>annotation.p===value.p)
      ? {elementId:value.boxId,root:'Annotation box and Connector',anchorIds:[value.targetId,value.connectorId]} : null;
  }
  if (field==='ontologyAnnotation') {
    const matching = all.filter(g=>{
      const stored = rows(g.elementId), fields = ['AnnotationType','Value','Language','Property'];
      const cell = root=>input(stored.find(row=>row.name===root));
      return g.elementTypeName==='Annotation' && g.type==='Box' && !g.targetId && !populatedCells(g.data) &&
        !neighbors(g.elementId).length &&
        stored.every(row=>fields.includes(row.name) && row.subCompartments==null) &&
        new Set(stored.map(row=>row.name)).size===stored.length && !cell('Property') &&
        equal({p:annotationReviewProperty(cell('AnnotationType'),prefixes),v:cell('Value'),lang:cell('Language')},value);
    });
    return matching.length===1 ? {elementId:matching[0].elementId,root:'Ontology Annotation box',anchorIds:[]} : null;
  }

  let elementId, root, annotation, anchorIds = [];
  if (field==='axiomAnnotation') {
    const {key,pairs,anonymousSubclass,target} = value;
    const owner = anonymousSubclass?savedAnonymousSubclassAnnotationOwner(diagram,anonymousSubclass.key):
      diagram._axiomAnnotationRows?.[JSON.stringify(key)];
    if (!owner || owner.ambiguous || owner.legacy?.populated ||
        target && (target.elementId!==owner.elementId || target.root!==owner.root ||
          target.parentLineId!==owner.parentLineId) ||
        pairs && !same(pairs.map(pair=>JSON.stringify(pair)).sort(),arrayOrEmpty(owner.pairs).map(pair=>JSON.stringify(pair)).sort())) return null;
    [elementId,root,annotation] = [owner.elementId,owner.root ?? 'Annotation',value.annotation];
    if (!elementId) {
      // Binary owners are indexed by their unordered named endpoints.
      const [type,...members] = key;
      if (!['EquivalentClass','Disjoint','ComplementOf','SameAsIndivid','DifferentIndivid'].includes(type)) return null;
      const individual = type.endsWith('Individ');
      const kind = individual?'Individual':'Class';
      const endpointKeys = members.map(iri=>JSON.stringify(['OWLGrEd',1,kind,iri])).sort();
      if (members.some(iri=>!savedNamedBoxId(diagram,kind,individual?'Object':'Class',iri))) return null;
      elementId = diagram._semanticIndex?.[JSON.stringify(['OWLGrEd',1,type,...endpointKeys])];
    }
    const graphic = graphics[elementId];
    if (!graphic || graphic.targetId || (!anonymousSubclass && graphic.semanticKeyStatus!=='unique')) return null;
    if (graphic.type==='Line') {
      if (neighbors(elementId).length) return null;
      anchorIds = [graphic.startElement,graphic.endElement];
      if (owner.parentLineId) {
        const parent = graphics[owner.parentLineId];
        if (!parent || parent.elementTypeName!=='GeneralizationToFork' || parent.semanticKeyStatus!=='unique' ||
            ![parent.startElement,parent.endElement].some(id=>anchorIds.includes(id))) return null;
        anchorIds.push(parent.elementId,parent.startElement,parent.endElement);
      }
    } else {
      const connectors = neighbors(elementId);
      if (!connectors.length || connectors.some(g=>g.type!=='Line' || g.elementTypeName!=='Line' ||
          g.targetId || neighbors(g.elementId).length)) return null;
      anchorIds = connectors.flatMap(g=>[g.elementId,g.startElement,g.endElement]);
    }
  } else if (field==='associationAnnotation') {
    const {propertyIri,domainIri,rangeIri} = value;
    const ids = [domainIri,rangeIri].map(iri=>savedNamedBoxId(diagram,'Class','Class',iri));
    if (ids.some(id=>!id)) return null;
    const [from,to] = ids;
    const candidates = all.filter(g=>g.elementTypeName==='Association' && g.type==='Line' && !g.targetId)
      .flatMap(graphic=>{
        const roles = [];
        if (graphic.startElement===from && graphic.endElement===to) roles.push(['Name','Annotation']);
        if (graphic.startElement===to && graphic.endElement===from) roles.push(['NameInv','AnnotationInv']);
        return roles.filter(([role])=>associationNameIri(associationSnapshotName(diagram,graphic.elementId,role),prefixes)===propertyIri)
          .map(([,root])=>({graphic,root}));
      });
    if (candidates.length!==1 || candidates[0].graphic.semanticKeyStatus!=='unique' ||
        neighbors(candidates[0].graphic.elementId).length) return null;
    [elementId,root,annotation,anchorIds] = [candidates[0].graphic.elementId,candidates[0].root,value.annotation,ids];
  } else {
    const [kind,type] = reviewedAnnotationEntityTypes[bucket] ?? [];
    elementId = kind && savedNamedBoxId(diagram,kind,type,iri);
    if (!elementId) return null;
    if (field==='attributeItems') {
      const candidates = storedClassRows(diagram,elementId,'Attributes').filter(row=>
        associationNameIri(storedClassCell(row,'Attributes','Name'),prefixes)===value.attributeIri);
      if (candidates.length!==1) return null;
      const [row] = candidates;
      const sub = row.subCompartments, wrapper = sub?.Attributes;
      const list = savedAnnotationList(wrapper?.Attributes?.Annotation);
      if (!list || Object.keys(sub).length!==1 || Object.keys(wrapper).length!==1) return null;
      const matches = list.filter(item=>equal({p:annotationReviewProperty(item?.annotationType,prefixes),
        v:item?.value,lang:item?.language},value.item));
      if (matches.length!==1 || Object.keys(matches[0]).some(key=>
          !['annotationType','value','language','input','name'].includes(key))) return null;
      return {elementId,root:'Attributes',rowId:row.compartmentId,attributeItem:matches[0],anchorIds:[]};
    }
    if (arrayOrEmpty(diagram._connectedAnnotations).some(item=>item.iri===iri && item.bucket===bucket &&
        item.p===value.p)) return null;
    annotation = value;
  }
  const graph = graphics[elementId];
  if (!graph || graph.targetId) return null;
  const roots = root?[root]:['Annotation','Comment'];
  const candidates = roots.flatMap(name=>storedClassRows(diagram,elementId,name));
  const values = candidates.map(row=>savedReviewAnnotationRow(row,row.name,prefixes));
  if (values.some(value=>!value)) return null;
  const matches = candidates.filter((_row,index)=>values[index].some(a=>equal(a,annotation)));
  if (matches.length!==1 || !matches[0].compartmentId) return null;
  if (matches[0].name==='Comment' && candidates.filter(row=>row.name==='Comment').length!==1) return null;
  anchorIds = uniqueSorted(anchorIds.filter(id=>id!==elementId));
  if (anchorIds.some(id=>!graphics[id] || graphics[id].targetId)) return null;
  return {elementId,root:matches[0].name,rowId:matches[0].compartmentId,anchorIds};
}

function reviewAnnotationValue(value,encoded) {
  if (value?.termType==='NamedNode') return {value:value.value,iriValue:true};
  if (value?.termType==='Literal') return {value:value.value,language:value.language,datatype:value.datatype};
  const {v,lang,dt} = value ?? {};
  if (encoded && !lang && typeof v==='string') {
    if (/^<[^<>]+>$/.test(v)) return {value:v.slice(1,-1),iriValue:true};
    const quoted = /^("(?:[^"\\]|\\.)*")(?:\^\^<([^<>]+)>)?$/u.exec(v);
    if (quoted) {
      try { return {value:JSON.parse(quoted[1]),datatype:quoted[2]}; }
      catch { /* The unparsed text is still useful in the review. */ }
    }
  }
  return {value:v,language:lang,datatype:dt};
}

function markAnnotationReviews(ctx,result) {
  const {parameters,oldOntology,newOntology,importSettings} = ctx;
  if (!parameters.updateExistingElements) return;
  const sourceComplete = Array.isArray(newOntology.sourceRdfQuads) && completeReviewSource(newOntology);
  const witness = new Map();
  if (sourceComplete && parameters.missingCompartmentRows==='review') for (const q of newOntology.sourceRdfQuads) {
    if (q.subject?.termType!=='NamedNode' || !q.predicate?.value || !q.object) continue;
    const key = JSON.stringify([q.subject.value,q.predicate.value]);
    if (!witness.has(key)) witness.set(key,[]);
    witness.get(key).push(q.object);
  }
  const retained = (subject,annotation)=>witness.get(JSON.stringify([subject,annotation.p]))?.some(term=>
    term.termType==='Literal' && term.value===annotation.v &&
    (term.language || '').toLowerCase()===String(annotation.lang || '').replace(/^@/,'').toLowerCase() ||
    term.termType==='NamedNode' && term.value===(annotation.iri ?? annotation.v));
  const nested = new Set(result.changes.filter(change=>change.field==='attributeItems' &&
    change.oldValue?.subfield==='annotations').map(change=>JSON.stringify([
      change.oldValue.attributeIri,rowFingerprint(change.oldValue.item,'annotations')])));
  if (parameters.missingCompartmentRows==='review') result.changes = result.changes.filter(change=>
    !(change.field==='annotations' && change.operation==='remove' && propertyBuckets[change.bucket] &&
      nested.has(JSON.stringify([change.iri,rowFingerprint(change.oldValue,'annotations')]))));
  for (const entry of result.changes) {
    const {operation,field,bucket,iri,oldValue:value,newValue} = entry;
    if (!value || !['annotations','attributeItems','associationAnnotation','axiomAnnotation',
        'ontologyAnnotation','connectedAnnotation'].includes(field) ||
        field==='attributeItems' && value.subfield!=='annotations') continue;
    const connected = field==='connectedAnnotation';
    const replace = operation==='update' && (connected || field==='axiomAnnotation' && value.anonymousSubclass);
    if (operation!=='remove' && !replace) continue;
    const rules = connected && !replace ?
      [parameters.missingElements,parameters.missingRelationships,parameters.missingCompartmentRows] :
      [parameters.missingCompartmentRows];
    if (!rules.includes('review') && !replace) continue;
    if (replace && parameters.missingCompartmentRows==='delete') continue;
    if (rules.includes('keep')) {
      entry.status = 'kept';
      entry.requestedPolicy = 'keep';
      entry.reason = 'The sync settings keep the saved annotation';
      continue;
    }
    if (!rules.includes('review')) continue;
    const spec = {field,bucket,iri,value};
    const match = savedReviewedAnnotation(oldOntology,spec);
    const annotation = value.annotation ?? value.item ?? value;
    const owner = field==='axiomAnnotation' ? value.key[0] :
      field==='ontologyAnnotation' ? 'Ontology' : reviewedAnnotationEntityTypes[bucket]?.[1];
    const members = field==='axiomAnnotation' ? value.key.slice(1) : field==='ontologyAnnotation' ?
      [oldOntology.ontology?.iri].filter(Boolean) : field==='associationAnnotation' ?
        [iri,value.domainIri,value.rangeIri] : field==='attributeItems'?[iri,value.attributeIri]:[iri];
    const encoded = field==='axiomAnnotation' && (configuredAxiomKinds.has(owner) || owner==='AnonymousSubClassOf' || owner==='SameAsIndivid');
    const metadataIri = field==='ontologyAnnotation' && ontologyResourceAnnotations.has(annotation.p) &&
      isAbsoluteIri(annotation.v);
    const carrier = match && (field==='axiomAnnotation' || field==='associationAnnotation') ?
      oldOntology._diagramElements[match.elementId]?.elementTypeName : null;
    const review = {owner,members,representation:match?.root ?? 'Annotation',property:value.p ?? annotation.p,
      ...(carrier ? {carrier} : {}),...reviewAnnotationValue(annotation,encoded),...(metadataIri ? {iriValue:true} : {}),
      ...(replace && newValue?.annotation ? {after:reviewAnnotationValue(newValue.annotation,encoded)} : {})};
    entry.annotationReview = review;
    entry.status = 'review';
    entry.requestedPolicy = 'review';
    const stillUploaded = ['annotations','attributeItems','associationAnnotation'].includes(field) &&
      retained(value.attributeIri ?? iri,annotation);
    if (!match || !reviewedAnnotationVisible(spec,importSettings) || !sourceComplete || stillUploaded ||
        entry.uncertain || annotation.unsupported || replace && (!newValue || !review.after)) {
      entry.reason ||= 'The saved annotation, its owner, or the upload could not be verified';
      entry.reviewBlocker = reviewSourceBlocker(newOntology,{requireRdf:true}) ||
        (stillUploaded && keepReviewBlocker('source','The annotation value is still present in the uploaded RDF.',
          'Check the annotation property, value, and language in the source.')) ||
        (!reviewedAnnotationVisible(spec,importSettings) && reviewImportSetting(
          [owner,'Annotations'].filter(Boolean).join(' → '), 'The annotation or its owner is hidden by the project import settings.')) ||
        (annotation.unsupported && keepReviewBlocker('unsupported','The annotation’s RDF value has no supported diagram representation.')) ||
        keepReviewBlocker('owner',entry.uncertain || 'The saved annotation has no uniquely verified owner or value.',
          'Check the exact value and language on the listed owner and look for a duplicate Annotation row or connected box.');
      continue;
    }
    const selected = {...spec,...match,...(replace?{replacement:newValue}:{}),operation};
    if (replace) entry.reviewReplace = {annotation:selected};
    else entry.reviewDelete = {annotation:selected};
    entry.reason = replace ? 'Decide whether to replace the saved annotation value' : 'Decide whether to remove the saved annotation';
  }
}

function groupMap(ontology, field) {
  const result = new Map();
  for (const list of arrayOrEmpty(ontology[field])) {
    if (!Array.isArray(list)) continue;
    const sorted = uniqueSorted(list.filter(v => typeof v === 'string'));
    if (sorted.length < 2) continue;
    result.set(JSON.stringify(sorted), sorted);
  }
  return result;
}
export function maximalNamedPairCliques(edges) {
  const adjacency = new Map();
  for (const key of edges) {
    const [a,b] = JSON.parse(key);
    if (!adjacency.has(a)) adjacency.set(a,new Set());
    if (!adjacency.has(b)) adjacency.set(b,new Set());
    adjacency.get(a).add(b);
    adjacency.get(b).add(a);
  }
  const cliques = [];
  function search(clique,candidates,excluded) {
    if (!candidates.size && !excluded.size) {
      if (clique.length>=3) cliques.push(clique.sort());
      return;
    }
    const [pivot] = [...candidates,...excluded].sort((a,b)=>adjacency.get(b).size-adjacency.get(a).size);
    for (const member of [...candidates].filter(iri=>!adjacency.get(pivot).has(iri)).sort()) {
      const neighbors = adjacency.get(member);
      search([...clique,member],new Set([...candidates].filter(iri=>neighbors.has(iri))),
        new Set([...excluded].filter(iri=>neighbors.has(iri))));
      candidates.delete(member);
      excluded.add(member);
    }
  }
  search([],new Set(adjacency.keys()),new Set());
  return cliques.sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
}

function disjointMemberPairs(members) {
  return members.flatMap((first,index)=>members.slice(index+1).map(second=>JSON.stringify([first,second])));
}

// Identity and named class equivalence are transitive. Index their connected
// components without adding synthetic edges to the uploaded assertions.
function connectedPairComponents(pairs, allowAnonymous = false) {
  const adjacency = new Map(), membership = new Map();
  const valid = iri=>isAbsoluteIri(iri) || allowAnonymous && typeof iri==='string' && iri.startsWith('_:');
  for (const [a,b] of pairs.values()) {
    if (a===b || !valid(a) || !valid(b)) continue;
    if (!adjacency.has(a)) adjacency.set(a,[]);
    if (!adjacency.has(b)) adjacency.set(b,[]);
    adjacency.get(a).push(b);
    adjacency.get(b).push(a);
  }
  const components = [];
  for (const start of adjacency.keys()) {
    if (membership.has(start)) continue;
    const members = [start];
    membership.set(start,members);
    for (const iri of members) {
      for (const next of adjacency.get(iri)) {
        if (membership.has(next)) continue;
        members.push(next);
        membership.set(next,members);
      }
    }
    components.push(members.sort());
  }
  return {membership,components};
}

function annotatedNamedPairs(quads, relationship) {
  const annotated = new Map(), records = new Map();
  const pair = (a,b) => a?.termType==='NamedNode' && b?.termType==='NamedNode' && a.value!==b.value
    ? [a.value,b.value].sort() : null;
  const addPair = (a,b) => {
    const members = pair(a,b);
    if (members) annotated.set(JSON.stringify(members),members);
  };
  const termKey = term => JSON.stringify([term?.termType,term?.value]);
  for (const {subject,predicate,object} of quads) {
    if (predicate?.value===OWL+'annotatedProperty' && object?.value===relationship)
      records.set(termKey(subject),{sources:[],targets:[]});
  }
  for (const {subject,predicate,object} of quads) {
    if (subject?.termType==='Quad' && subject.predicate?.value===relationship)
      addPair(subject.subject,subject.object);
    if (!records.size) continue;
    const record = records.get(termKey(subject));
    if (!record) continue;
    switch (predicate?.value) {
      case OWL+'annotatedSource': record.sources.push(object); break;
      case OWL+'annotatedTarget': record.targets.push(object); break;
      case OWL+'annotatedProperty':
      case RDF+'type': break;
      default: record.annotated=true;
    }
  }
  for (const {annotated:hasAnnotation,sources,targets} of records.values()) {
    if (!hasAnnotation) continue;
    for (const source of sources) for (const target of targets) addPair(source,target);
  }
  return [...annotated.values()];
}

const reviewedGroupTypes = {
  allEquivalentClasses:'EquivalentClasses', allDisjointClasses:'DisjointClasses',
  sameAsGroups:'SameAsIndivids', allDifferent:'DifferentIndivids'
};

function groupRemovalReview(ctx,entry,id,members,safetyReason,keep) {
  const {oldOntology:diagram,newOntology:upload,parameters,importSettings:settings} = ctx;
  const type = reviewedGroupTypes[entry.field];
  const individual = type==='SameAsIndivids' || type==='DifferentIndivids';
  const graphics = diagram._diagramElements ?? {};
  const items = Object.values(graphics);
  const group = graphics[id];
  const rows = diagram._compartmentIndex?.[id]?.all;
  const owner = diagram._axiomAnnotationRows?.[JSON.stringify([type,...members])];
  const scoped = item=>[item.startElement,item.endElement,item.targetId].includes(id);
  const lines = items.filter(scoped);
  const checkedMembers = new Set(members.map(iri=>savedNamedBoxId(diagram,individual?'Individual':'Class',
    individual?'Object':'Class',iri)));
  const label = {EquivalentClasses:'<<equivalent>>',DisjointClasses:'<<disjoint>>',
    SameAsIndivids:'<<sameAs>>',DifferentIndivids:'<<different>>'}[type];
  const noteRows = rows?.filter(row=>row.name==='Annotation') ?? [];
  const decoded = noteRows.map(row=>reviewAnnotationCells(row,diagram.prefixes));
  const annotations = owner?.legacy?.populated ? owner.annotations ?? [] : decoded.flatMap(row=>row ?? []);
  const annotationsVisible = settings[individual?'showIndividualAnnotations':'showClassAnnotations']!==false;
  const protectedNotes = annotations.length && (parameters.missingCompartmentRows==='keep' || !annotationsVisible);
  const needsChoice = parameters.missingRelationships==='review' ||
    parameters.missingRelationships==='delete' && annotations.length>0 && parameters.missingCompartmentRows==='review';
  if (!needsChoice && entry.status!=='review') return entry;
  entry.groupReview = {members,annotations,representation:type};
  if (!needsChoice || keep) return entry;
  const legacyRows = rows?.filter(row=>['AnnotationType','ValueLanguage'].includes(row.name)) ?? [];
  const wrongRows = !rows || rows.filter(row=>row.name==='Label').length>1 || decoded.includes(null) ||
    rows.some(row=>row.name==='Label' ?
      row.subCompartments!=null || [row.input,row.value].some(value=>!['',label].includes(value ?? '')) :
      row.name!=='Annotation' && (type!=='SameAsIndivids' || !legacyRows.includes(row))) ||
    legacyRows.length && (!owner?.legacy || owner.ambiguous || owner.elementId!==id);
  const exact = group?.semanticKeyStatus==='unique' && group.type==='Box' && group.elementTypeName===type &&
    !group.targetId && !populatedCells(group.data) && !checkedMembers.has(null) && checkedMembers.size===members.length &&
    lines.length===members.length && lines.every(line=>{
      const other = line.startElement===id ? line.endElement : line.endElement===id ? line.startElement : null;
      return checkedMembers.delete(other) && line.type==='Line' && line.elementTypeName==='Line' && !line.targetId &&
        !populatedCells(line.data) && diagram._compartmentIndex?.[line.elementId]?.all?.length===0 &&
        !items.some(item=>[item.startElement,item.endElement,item.targetId].includes(line.elementId));
    });
  const memberIds = new Set(lines.map(line=>line.startElement===id ? line.endElement : line.startElement));
  const disjoint = type==='DisjointClasses';
  const overlappingText = disjoint && members.some(iri=>{
    const memberId = savedNamedBoxId(diagram,'Class','Class',iri);
    return storedClassRows(diagram,memberId,'DisjointClasses').some(row=>{
      const operand = savedClassOperand(storedClassCell(row,'DisjointClasses','DisjointClass'),diagram);
      return operand?.[0]==='class' && members.includes(operand[1]) || !operand && row && populatedRoot(row);
    });
  });
  const overlappingLine = disjoint && items.some(line=>line.elementTypeName==='Disjoint' &&
    memberIds.has(line.startElement) && memberIds.has(line.endElement));
  const overlappingGroup = disjoint && items.some(other=>other.elementTypeName==='DisjointClasses' &&
    other.elementId!==id && new Set(items.flatMap(line=>line.startElement===other.elementId && memberIds.has(line.endElement)
      ? [line.endElement] : line.endElement===other.elementId && memberIds.has(line.startElement) ? [line.startElement] : [])).size>1);
  const source = arrayOrEmpty(upload.sourceRdfQuads);
  const incomplete = arrayOrEmpty(upload.unprocessedAxioms).length || !annotationDatasetIsSingleGraph(source) ||
    source.some(quad=>quad.predicate?.value===OWL+'imports');
  entry.status = 'review';
  entry.requestedPolicy = 'review';
  entry.reason = safetyReason || (protectedNotes ? 'The import or sync settings keep the group annotations' :
    incomplete ? 'The uploaded ontology may omit a group axiom' :
    !exact || wrongRows || overlappingText || overlappingLine || overlappingGroup ?
      'A group member, connector, annotation, or other representation needs verification' :
      'Decide whether to remove the complete saved group');
  if (!safetyReason && !protectedNotes && !incomplete && exact && !wrongRows && !overlappingText && !overlappingLine && !overlappingGroup)
    entry.reviewDelete = {namedGroup:{id,connectors:lines.map(line=>line.elementId)},annotations};
  else entry.reviewBlocker = (incomplete && reviewSourceBlocker(upload)) ||
    (overlappingText && keepReviewBlocker('text','A member Class has a Disjoint Classes row that also covers this group.')) ||
    (overlappingLine && keepReviewBlocker('duplicate','A pair of members also has a separate Disjoint line.')) ||
    (overlappingGroup && keepReviewBlocker('duplicate','Another saved group shares two or more members.')) ||
    (wrongRows && keepReviewBlocker('owner','The group box has saved rows that cannot be verified as group annotations.')) ||
    (!exact && keepReviewBlocker('owner','The group’s saved connectors do not uniquely identify all its members.',
      'Trace every connector from the group box to its member and look for missing, repeated, or attached lines.'));
  return entry;
}

function diffEquivalentClassGroups(ctx) {
  const {oldOntology,newOntology,importSettings,parameters} = ctx;
  const graph = importSettings.showClasses!==false && importSettings.showEquivalentClasses!==false &&
    importSettings.showEquivalentClassesType_graph!==false;
  const boxes = importSettings.showEquivalentClassesGraphicsGroupAsBoxes!==false;
  const groups = arrayOrEmpty(oldOntology._equivalentClassGroups);
  const source = arrayOrEmpty(newOntology.sourceRdfQuads);
  // Some parser routes omit a named edge from the Class model. Retain the
  // assertion when both operands can be identified as Classes in this sync.
  const knownClass = iri => newOntology.classes?.[iri] ||
    (oldOntology.classes?.[iri] && !newOntology.dataTypes?.[iri]);
  const assertedPairs = source.filter(q=>q.predicate?.value===OWL+'equivalentClass' &&
    q.subject?.termType==='NamedNode' && q.object?.termType==='NamedNode' &&
    knownClass(q.subject.value) && knownClass(q.object.value))
    .map(q=>[q.subject.value,q.object.value].sort());
  const previous = collectSymmetric(oldOntology,'classes','equivalentClasses');
  const incomingPairs = collectSymmetric(newOntology,'classes','equivalentClasses');
  for (const pair of assertedPairs) incomingPairs.set(JSON.stringify(pair),pair);
  const old = connectedPairComponents(previous), next = connectedPairComponents(incomingPairs);
  const annotated = annotatedNamedPairs(source,OWL+'equivalentClass');
  const claimed = new Set(), claimsByMember = new Map();
  ctx.equivalentGroupOwnsPair = ([a,b])=>!!claimsByMember.get(a)?.some(members=>members.has(b));
  const handled = new Set();
  const scope = (index,members) => new Set(members.map(iri=>index.membership.get(iri)).filter(Boolean));
  const claim = members => {
    if (claimed.has(members)) return;
    claimed.add(members);
    const set = new Set(members);
    for (const iri of members) {
      if (!claimsByMember.has(iri)) claimsByMember.set(iri,[]);
      claimsByMember.get(iri).push(set);
    }
  };
  const containsAnnotation = members => {
    const set = new Set(members);
    return annotated.some(([a,b])=>set.has(a) && set.has(b));
  };
  const describe = members => members.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(', ');
  const noteGroup = (operation,members,reason,keep) => ctx.add({
    category:'group',field:'allEquivalentClasses',operation,
    title:`${reason ? 'Review' : operation==='add' ? 'Added' : 'Removed'} equivalent class group${members.length ? ': '+describe(members) : ''}`,
    ...(operation==='add' ? {newValue:members} : {oldValue:members}),
    uncertain:keep ? undefined : reason,keep
  });
  const graphics = objectOrEmpty(oldOntology._diagramElements);
  const oldBinary = arrayOrEmpty(oldOntology._namedEquivalentClassRows).slice();
  for (const line of Object.values(graphics)) {
    if (line.elementTypeName!=='EquivalentClass') continue;
    const names = [line.startElement,line.endElement].map(id=>{
      const key = graphics[id]?.semanticKey || graphics[id]?.candidateSemanticKey;
      return key && JSON.parse(key)[3];
    });
    oldBinary.push(names);
  }
  const singleGraph = annotationDatasetIsSingleGraph(source);
  const completeDataset = singleGraph && !source.some(q=>q.predicate?.value===OWL+'imports');
  const keepRemoval = !graph ? 'Import settings hide graphical class equivalence' :
    !parameters.updateExistingElements || parameters.missingRelationships==='keep' ?
      'Sync settings keep the current equivalent class group' : null;

  for (const {id,members,complete,hasAnnotations,unrecognizedAnnotations} of groups) {
    claim(members);
    const incoming = scope(next,members);
    for (const component of incoming) {
      handled.add(component);
      claim(component);
    }
    const exact = incoming.size===1 && [...incoming][0].length===members.length &&
      members.every(iri=>next.membership.has(iri));
    const unique = complete && graphics[id]?.semanticKeyStatus==='unique' &&
      members.every(isAbsoluteIri);
    if (exact && unique && !containsAnnotation(members)) continue;
    for (const component of scope(old,members)) claim(component);
    const affected = uniqueSorted([...members,...[...incoming].flat()]);
    const overlaps = groups.some(other=>other.id!==id && other.members.some(iri=>members.includes(iri))) ||
      oldBinary.some(pair=>pair.some(iri=>members.includes(iri)));
    const protectedAnnotation = hasAnnotations &&
      (parameters.missingCompartmentRows==='keep' || importSettings.showClassAnnotations===false);
    const reason = !unique ? 'The standalone equivalent class group does not have exact, unique Class connectors' :
      exact ? 'An annotated binary equivalence has no exact Annotation owner on the standalone group' :
      incoming.size ? 'Some members remain equivalent or join other Classes; changing group membership requires Review' :
      overlaps ? 'Other diagram equivalences overlap the group; changing their representation requires Review' :
      unrecognizedAnnotations ? 'The group has unrecognized Annotation rows' :
      protectedAnnotation ? 'The import or sync parameters keep the group Annotation rows' :
      !completeDataset ? 'The uploaded ontology may omit named class equivalences' : null;
    groupRemovalReview(ctx,noteGroup('remove',affected,reason,keepRemoval),id,members,reason,keepRemoval);
  }

  if (!graph || !boxes) return;
  const keepAddition = !parameters.addNewElements || parameters.newElementPlacement==='none'
    ? 'Sync settings disable new group boxes' : null;
  for (const members of next.components) {
    if (members.length<3 || handled.has(members)) continue;
    const existing = scope(old,members);
    const exact = existing.size===1 && [...existing][0].length===members.length &&
      members.every(iri=>old.membership.has(iri));
    const annotatedPairs = containsAnnotation(members);
    // Keep an existing binary or textual component of the same membership.
    // With annotations, the binary renderer still checks the exact pair.
    if (exact && annotatedPairs) continue;
    claim(members);
    if (exact) continue;
    for (const component of existing) claim(component);
    const reason = existing.size ? 'The equivalences overlap existing diagram relationships; regrouping requires Review' :
      annotatedPairs ? 'The annotated binary equivalences have no exact standalone group owner' :
      !singleGraph ? 'Equivalence across multiple uploaded RDF graphs needs Review' : null;
    noteGroup('add',members,reason,keepAddition);
  }
}

// A standalone box owns the entire n-ary axiom. Do not feed its pairwise
// projection into the binary renderer or let it regroup existing graphics.
function diffDisjointClassGroups(ctx) {
  const {oldOntology,newOntology,importSettings,parameters} = ctx;
  const allPairs = new Set();
  const before = groupMap(oldOntology,'allDisjointClasses'), after = groupMap(newOntology,'allDisjointClasses');
  const incompleteOwners = new Map();
  if (parameters.missingRelationships==='review' && parameters.updateExistingElements) {
    const graphics = objectOrEmpty(oldOntology._diagramElements);
    const boxes = Object.values(graphics).filter(item=>item.elementTypeName==='DisjointClasses');
    const connectors = Object.values(graphics).filter(item=>item.elementTypeName==='Line' && item.type==='Line');
    for (const box of boxes) {
      const members = uniqueSorted(connectors.flatMap(line=>{
        const other = line.startElement===box.elementId ? line.endElement :
          line.endElement===box.elementId ? line.startElement : null;
        const iri = classIriFromSemanticKey(graphics[other]?.semanticKey);
        return iri?[iri]:[];
      }));
      const key = JSON.stringify(members);
      if (members.length<3 || before.has(key) || connectors.some(line=>
        [line.startElement,line.endElement].includes(box.elementId) &&
        !classIriFromSemanticKey(graphics[line.startElement===box.elementId?line.endElement:line.startElement]?.semanticKey)))
        continue;
      before.set(key,members);
      incompleteOwners.set(key,box.elementId);
    }
  }
  const oldPairs = collectSymmetric(oldOntology,'classes','disjointWith');
  const diagramGroupPairs = new Set([...before.values()].filter(members=>members.length>=3).flatMap(disjointMemberPairs));
  const newPairs = collectSymmetric(newOntology,'classes','disjointWith');
  const forkPairs = new Set(arrayOrEmpty(oldOntology._disjointForkGroups).flatMap(disjointMemberPairs));
  const graph = importSettings.showClasses!==false && importSettings.showDisjointClasses!==false &&
    importSettings.showDisjointClassesType_graph!==false;
  const boxes = importSettings.showDisjointClassesGraphicsGroupAsBoxes!==false;
  const source = arrayOrEmpty(newOntology.sourceRdfQuads);
  const unresolvedDisjointGroups = new Set(source.filter(q=>q.predicate?.value===RDF+'type' &&
    q.object?.value===OWL+'AllDisjointClasses').map(q=>q.subject?.value));
  const mayOmitDisjointness = source.some(q=>q.predicate?.value===OWL+'imports') ||
    arrayOrEmpty(newOntology.unprocessedAxioms).some(axiom=>unresolvedDisjointGroups.has(axiom.subject) ||
      ['UnresolvedAnonymousDisjointUnion','MalformedDisjointUnion'].includes(axiom.type));
  const anonymousUnionNamedGroups = arrayOrEmpty(newOntology.anonymousDisjointUnions)
    .filter(axiom=>axiom.projection).map(axiom=>axiom.projection.named);
  const owned = new Set([...ctx.managedForks?.values() ?? []].flatMap(fork=>[...fork.groups]));
  for (const [key,members] of before) {
    if (members.length<3 || owned.has(key)) continue;
    const named = members.filter(isAbsoluteIri);
    const pairs = disjointMemberPairs(named);
    pairs.forEach(pair=>allPairs.add(pair));
    if (after.has(key) || arrayOrEmpty(newOntology.mixedDisjointClassGroups).some(group=>
      group.enumerations.length && members.every(iri=>group.named.includes(iri))) ||
      anonymousUnionNamedGroups.some(named=>members.every(iri=>named.includes(iri)))) continue;
    const semanticKey = JSON.stringify(['OWLGrEd',1,'DisjointClasses',
      ...members.map(iri=>JSON.stringify(['OWLGrEd',1,'Class',iri])).sort()]);
    const id = oldOntology._semanticIndex?.[semanticKey] ?? incompleteOwners.get(key);
    const graphic = oldOntology._diagramElements?.[id];
    const owner = oldOntology._axiomAnnotationRows?.[JSON.stringify(['DisjointClasses',...members])];
    const match = !incompleteOwners.has(key) && graphic?.elementTypeName==='DisjointClasses' && graphic.type==='Box' && graphic.semanticKeyStatus==='unique';
    const protectedAnnotation = owner?.annotations?.length &&
      (parameters.missingCompartmentRows==='keep' || importSettings.showClassAnnotations===false);
    const review = named.length!==members.length || !match || pairs.some(pair=>forkPairs.has(pair))
      ? 'The standalone group is ambiguous or overlaps disjointness marked on a HorizontalFork'
      : pairs.some(pair=>newPairs.has(pair)) ? 'Some member pairs are still disjoint; changing the group representation requires Review'
      : mayOmitDisjointness ? 'The uploaded ontology may omit disjointness axioms'
      : owner?.ambiguous || protectedAnnotation ? 'The group has ambiguous Annotation rows or the settings keep them' : null;
    const keep = !graph || !parameters.updateExistingElements || parameters.missingRelationships==='keep';
    const entry = ctx.add({operation:'remove',category:'group',field:'allDisjointClasses',oldValue:members,
      uncertain:keep ? null : review,
      title:`Removed disjoint class group: ${members.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(', ')}`});
    groupRemovalReview(ctx,entry,id,members,review,keep);
  }
  for (const [key,members] of after) {
    if (members.length<3 || owned.has(key)) continue;
    const named = members.filter(isAbsoluteIri);
    const pairs = disjointMemberPairs(named);
    const conversion = pairs.some(pair=>oldPairs.has(pair));
    const duplicates = arrayOrEmpty(newOntology.allDisjointClasses).some(group=>
      Array.isArray(group) && group.length!==members.length && JSON.stringify(uniqueSorted(group))===key);
    const unsafeMembers = named.length!==members.length || duplicates;
    if (named.length!==members.length && ctx.anonymousDisjointGroups.evidence.size) {
      pairs.forEach(pair=>allPairs.add(pair));
      continue;
    }
    const useExistingBinaryMode = !boxes && graph && !unsafeMembers &&
      !pairs.some(pair=>diagramGroupPairs.has(pair) || forkPairs.has(pair));
    if (useExistingBinaryMode) continue;
    pairs.forEach(pair=>allPairs.add(pair));
    if (before.has(key)) continue;
    ctx.add({operation:'add',category:'group',field:'allDisjointClasses',newValue:members,
      uncertain:unsafeMembers ? 'A graphical DisjointClasses group needs distinct named Classes' :
        graph && conversion ? 'Existing disjoint pairs overlap this group; changing their representation requires Review' : null,
      title:`Added disjoint class group: ${members.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(', ')}`});
  }
  return allPairs;
}

function differentGroupSource(quads) {
  const key = term=>JSON.stringify([term?.termType,term?.value]);
  const roots = new Set(), lists = new Map(), valid = [];
  for (const {subject,predicate,object} of quads) {
    const p = predicate?.value, id = key(subject);
    if (p===RDF+'type' && object?.value===OWL+'AllDifferent') roots.add(id);
    if (![OWL+'members',OWL+'distinctMembers',RDF+'first',RDF+'rest'].includes(p)) continue;
    if (!lists.has(id)) lists.set(id,[]);
    lists.get(id).push({p,object});
  }
  const arcs = (id,properties)=>(lists.get(id) ?? []).filter(({p})=>properties.includes(p)).map(({object})=>object);
  let incomplete = false;
  for (const root of roots) {
    const heads = arcs(root,[OWL+'members',OWL+'distinctMembers']);
    let node = heads[0];
    const visited = new Set(), members = [];
    while (heads.length===1 && ['BlankNode','NamedNode'].includes(node?.termType) &&
        node.value!==RDF+'nil' && !visited.has(key(node))) {
      const id = key(node);
      visited.add(id);
      const operands = arcs(id,[RDF+'first']), rest = arcs(id,[RDF+'rest']);
      if (operands.length!==1 || rest.length!==1 ||
          !['NamedNode','BlankNode'].includes(operands[0]?.termType)) break;
      const term = operands[0];
      members.push(term.termType==='BlankNode' ? '_:'+term.value : term.value);
      node = rest[0];
    }
    if (heads.length!==1 || node?.termType!=='NamedNode' || node.value!==RDF+'nil' ||
        members.length<2 || new Set(members).size!==members.length) incomplete = true;
    else valid.push(members);
  }
  return {groups:roots.size ? valid : null,incomplete};
}

function diffDifferentIndividualGroups(ctx) {
  const {oldOntology,newOntology,importSettings,parameters} = ctx;
  const relationship = OWL+'differentFrom';
  const groups = arrayOrEmpty(oldOntology._differentIndividualGroups);
  const graphics = objectOrEmpty(oldOntology._diagramElements);
  const claimed = ctx.differentGroupPairs = new Set();
  const review = ctx.reviewedDifferentGroupKeys = new Set();
  const source = arrayOrEmpty(newOntology.sourceRdfQuads);
  const uploaded = differentGroupSource(source);
  const explicit = groupMap({allDifferent:uploaded.groups ?? newOntology.allDifferent},'allDifferent');
  const before = collectSymmetricIndividualFacts(oldOntology,relationship);
  const after = collectSymmetricIndividualFacts({...newOntology,allDifferent:[...explicit.values()]},relationship);
  for (const {subject,predicate,object} of source) {
    if (predicate?.value!==relationship || subject?.termType!=='NamedNode' || object?.termType!=='NamedNode') continue;
    const pair = [subject.value,object.value].sort();
    after.set(JSON.stringify(pair),pair);
  }
  ctx.differentPairsAfter = after;
  const boxes = importSettings.showDifferentIndividualsGraphicsGroupAsBoxes!==false;
  const visible = ['showIndividuals','showIndividualsType_object','showDifferentIndividuals','showDifferentIndividualsType_graph']
    .every(flag=>importSettings[flag]!==false);
  const singleGraph = annotationDatasetIsSingleGraph(source);
  const mayOmit = uploaded.incomplete || !singleGraph || source.some(q=>q.predicate?.value===OWL+'imports');
  const annotated = new Set(annotatedNamedPairs(source,relationship).map(pair=>JSON.stringify(pair)));
  const otherOwners = new Set([
    ...arrayOrEmpty(oldOntology._differentIndividualTextPairs).map(pair=>JSON.stringify(pair)),
    ...arrayOrEmpty(oldOntology._differentObjectListGroups).flatMap(disjointMemberPairs)
  ]);
  for (const graphic of Object.values(graphics)) {
    if (graphic?.elementTypeName!=='DifferentIndivid') continue;
    const key = graphic.semanticKey || graphic.candidateSemanticKey;
    if (key) otherOwners.add(JSON.stringify(JSON.parse(key).slice(3).map(member=>JSON.parse(member)[3]).sort()));
  }
  const diagramGroups = new Map();
  for (const group of groups) for (const key of disjointMemberPairs(group.members))
    diagramGroups.set(key,(diagramGroups.get(key) ?? 0)+1);
  const put = (operation,members,reason,keep) => {
    if (reason || keep) review.add(JSON.stringify(members));
    return ctx.add({operation,category:'group',field:'allDifferent',
      title:`${reason ? 'Review' : operation==='add' ? 'Added' : 'Removed'} different individuals group${members.length ?
        ': '+members.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(', ') : ''}`,
      ...(operation==='add' ? {newValue:members} : {oldValue:members}),
      uncertain:keep ? undefined : reason,keep});
  };
  const keepRemoval = !visible ? 'Import settings hide graphical different individuals' :
    !parameters.updateExistingElements || parameters.missingRelationships==='keep' ?
      'Sync settings keep the current different individuals group' : null;
  const existing = new Set();
  for (const {id,members,complete,hasAnnotations,unrecognizedAnnotations} of groups) {
    const key = JSON.stringify(members), pairs = disjointMemberPairs(members);
    existing.add(key);
    pairs.forEach(pair=>claimed.add(pair));
    const unique = complete && members.every(isAbsoluteIri) && graphics[id]?.semanticKeyStatus==='unique';
    const remaining = pairs.filter(pair=>after.has(pair)).length;
    if (unique && remaining===pairs.length) continue;
    const protectedAnnotation = hasAnnotations &&
      (parameters.missingCompartmentRows==='keep' || importSettings.showIndividualAnnotations===false);
    const reason = !unique ? 'The standalone group does not have exact, unique Individual connectors' :
      remaining ? 'Some member pairs are still different; changing the group membership requires Review' :
      pairs.some(pair=>otherOwners.has(pair) || diagramGroups.get(pair)>1)
        ? 'Another diagram representation shares a distinctness pair with this group' :
      unrecognizedAnnotations ? 'The group has unrecognized Annotation rows' :
      protectedAnnotation ? 'The import or sync parameters keep the group Annotation rows' :
      mayOmit ? 'The uploaded ontology may omit distinctness axioms' : null;
    groupRemovalReview(ctx,put('remove',members,reason,keepRemoval),id,members,reason,keepRemoval);
  }
  if (uploaded.incomplete) {
    ctx.note('DIFFERENT_GROUP_SOURCE_REVIEW','An incomplete or ambiguous owl:AllDifferent list requires Review.');
  }
  if (!visible || !boxes) {
    for (const key of explicit.keys()) if (!existing.has(key)) review.add(key);
    return;
  }

  const candidates = new Map([...explicit].filter(([,members])=>members.length>=3));
  const explicitPairs = new Set([...candidates.values()].flatMap(disjointMemberPairs));
  const namedPairs = [...after].filter(([,pair])=>pair[0]!==pair[1] && pair.every(isAbsoluteIri)).map(([key])=>key);
  for (const clique of maximalNamedPairCliques(namedPairs)) {
    const pairs = disjointMemberPairs(clique);
    if (!pairs.some(key=>explicitPairs.has(key))) candidates.set(JSON.stringify(clique),clique);
  }
  const candidatePairCount = new Map();
  for (const members of candidates.values()) for (const pair of disjointMemberPairs(members))
    candidatePairCount.set(pair,(candidatePairCount.get(pair) ?? 0)+1);
  const keepAddition = !parameters.addNewElements || parameters.newElementPlacement==='none'
    ? 'Sync settings disable new group boxes' : null;
  for (const [key,members] of candidates) {
    if (existing.has(key)) continue;
    const pairs = disjointMemberPairs(members.filter(isAbsoluteIri));
    if (!explicit.has(key) && pairs.every(pair=>before.has(pair))) continue;
    pairs.forEach(pair=>claimed.add(pair));
    const reason = !members.every(isAbsoluteIri) ? 'A DifferentIndivids group needs distinct named Individuals' :
      !singleGraph ? 'Distinctness across multiple uploaded RDF graphs needs Review' :
      pairs.some(pair=>before.has(pair) || diagramGroups.has(pair) || candidatePairCount.get(pair)>1)
        ? 'Distinctness pairs overlap another representation; changing group ownership requires Review' :
      pairs.some(pair=>annotated.has(pair)) ? 'An annotated binary distinctness axiom has no exact owner on the group' : null;
    put('add',members,reason,keepAddition);
  }
}

function diffSameIndividualGroups(ctx) {
  const {oldOntology,newOntology,importSettings,parameters} = ctx;
  const predicate = OWL+'sameAs';
  const source = arrayOrEmpty(newOntology.sourceRdfQuads);
  const after = collectSymmetricIndividualFacts(newOntology,predicate);
  const individualId = term => term?.termType==='NamedNode' ? term.value :
    term?.termType==='BlankNode' ? '_:'+term.value : null;
  for (const quad of source) {
    if (quad.predicate?.value!==predicate) continue;
    const a=individualId(quad.subject), b=individualId(quad.object);
    if (!a || !b || a===b) continue;
    const pair = [a,b].sort();
    after.set(JSON.stringify(pair),pair);
  }
  const before = connectedPairComponents(collectSymmetricIndividualFacts(oldOntology,predicate));
  const incoming = connectedPairComponents(after,true);
  const groups = arrayOrEmpty(oldOntology._sameIndividualGroups);
  const annotated = annotatedNamedPairs(source,predicate);
  const graphics = objectOrEmpty(oldOntology._diagramElements);
  const binaryMembers = new Set(arrayOrEmpty(oldOntology._sameIndividualTextPairs).flat());
  for (const graphic of Object.values(graphics)) {
    if (graphic?.elementTypeName!=='SameAsIndivid') continue;
    for (const endpoint of [graphics[graphic.startElement],graphics[graphic.endElement]]) {
      const key = endpoint?.semanticKey || endpoint?.candidateSemanticKey;
      if (key && endpoint.elementTypeName==='Object') binaryMembers.add(JSON.parse(key)[3]);
    }
  }

  const visible = ['showIndividuals','showIndividualsType_object','showSameIndividuals','showSameIndividualsType_graph']
    .every(flag=>importSettings[flag]!==false);
  const allowBoxes = importSettings.showSameIndividualsGraphicsGroupAsBoxes!==false;
  const singleGraph = annotationDatasetIsSingleGraph(source);
  const mayOmit = !singleGraph || source.some(q=>q.predicate?.value===OWL+'imports');
  const keepRemoval = !visible ? 'Import settings hide graphical same individuals' :
    !parameters.updateExistingElements || parameters.missingRelationships==='keep' ?
      'Sync settings keep the current same individuals group' : null;
  const keepAddition = !parameters.addNewElements || parameters.newElementPlacement==='none'
    ? 'Sync settings disable new group boxes' : null;
  const record = (operation,members,reason,keep) => ctx.add({
    category:'group',field:'sameAsGroups',operation,
    title:`${reason ? 'Review' : operation==='add' ? 'Added' : 'Removed'} same individuals group${members.length ?
      ': '+members.map(iri=>namedEntity(iri,newOntology,oldOntology)).join(', ') : ''}`,
    ...(operation==='add' ? {newValue:members} : {oldValue:members}),
    uncertain:keep ? undefined : reason,keep
  });
  const handled = new Set(), claimed = new Set(), claimsByMember = new Map();
  const matched = new Set(), pendingAnnotated = [];
  ctx.sameIndividualGroups = {after,matched,pendingAnnotated,record,
    ownsPair:([a,b])=>!!claimsByMember.get(a)?.some(members=>members.has(b))};
  const componentsFor = (index,members)=>new Set(members.map(iri=>index.membership.get(iri)).filter(Boolean));
  const claim = members => {
    if (claimed.has(members)) return;
    claimed.add(members);
    const set = new Set(members);
    for (const iri of members) {
      if (!claimsByMember.has(iri)) claimsByMember.set(iri,[]);
      claimsByMember.get(iri).push(set);
    }
  };
  const sameMembers = (touching,members)=>touching.size===1 && [...touching][0].length===members.length &&
    [...touching][0].every((iri,index)=>iri===members[index]);

  for (const {id,members,complete} of groups) {
    claim(members);
    const touching = componentsFor(incoming,members);
    for (const component of touching) {
      handled.add(component);
      claim(component);
    }
    const unique = complete && graphics[id]?.semanticKeyStatus==='unique' && members.every(isAbsoluteIri);
    if (unique && sameMembers(touching,members)) {
      matched.add(id);
      continue;
    }
    for (const component of componentsFor(before,members)) claim(component);
    const overlap = members.some(iri=>binaryMembers.has(iri)) ||
      groups.some(other=>other.id!==id && other.members.some(iri=>members.includes(iri)));
    const annotationOwner = oldOntology._axiomAnnotationRows?.[JSON.stringify(['SameAsIndivids',...members])];
    const protectedAnnotation = annotationOwner?.annotations?.length &&
      (parameters.missingCompartmentRows==='keep' || importSettings.showIndividualAnnotations===false);
    const reason = !unique ? 'The standalone group does not have exact, unique Individual connectors' :
      touching.size ? 'Some members remain equivalent or join other Individuals; changing membership requires Review' :
      overlap ? 'Another diagram representation overlaps the group identity' :
      !annotationOwner || annotationOwner.ambiguous ? 'The group Annotation owner is ambiguous' :
      protectedAnnotation ? 'The import or sync parameters keep the group Annotation rows' :
      mayOmit ? 'The uploaded ontology may omit identity axioms' : null;
    const affected = reason ? uniqueSorted([...members,...[...touching].flat()]).filter(isAbsoluteIri) : members;
    groupRemovalReview(ctx,record('remove',affected,reason,keepRemoval),id,members,reason,keepRemoval);
  }
  if (!visible || !allowBoxes) return;
  for (const members of incoming.components) {
    if (members.length<3 || handled.has(members)) continue;
    const existing = componentsFor(before,members);
    const hasAnnotation = annotated.some(([a,b])=>incoming.membership.get(a)===members &&
      incoming.membership.get(b)===members);
    claim(members);
    if (sameMembers(existing,members)) {
      const exactBinary = ([a,b])=>oldOntology._axiomAnnotationRows?.[JSON.stringify(['SameAsIndivid',a,b])];
      if (hasAnnotation && annotated.some(pair=>pair.every(iri=>incoming.membership.get(iri)===members) && !exactBinary(pair)))
        record('add',members,'A binary Annotation has no exact owner within the existing identity component',keepAddition);
      continue;
    }
    for (const component of existing) claim(component);
    const reason = !members.every(isAbsoluteIri) ? 'A SameAsIndivids group needs distinct named Individuals' :
      existing.size ? 'Identity pairs overlap another representation; changing group ownership requires Review' :
      !singleGraph ? 'Identity across multiple uploaded RDF graphs needs Review' : null;
    if (hasAnnotation && !reason && !keepAddition) pendingAnnotated.push(members);
    else record('add',members.filter(isAbsoluteIri),reason,keepAddition);
  }
}

function diffGroups(ctx) {
  for (const [field, title] of Object.entries(GROUPS)) {
    if (['allDisjointClasses','allEquivalentClasses','allDifferent','sameAsGroups'].includes(field)) continue;
    const before = groupMap(ctx.oldOntology, field);
    const after = groupMap(ctx.newOntology, field);
    for (const key of uniqueSorted([...before.keys(), ...after.keys()])) {
      const a = before.get(key), b = after.get(key);
      if (Boolean(a) === Boolean(b)) continue;
      const members = b || a;
      const op = b ? 'add' : 'remove';
      ctx.add({ operation: op, category: 'group', field,
        title: `${op === 'add' ? 'Added' : 'Removed'} ${title.toLowerCase()}: ${members.map(iri => namedEntity(iri, ctx.newOntology, ctx.oldOntology)).join(', ')}`,
        oldValue: a ?? null, newValue: b ?? null,
        uncertain: 'Grouped relationships require graphical connector reconciliation' });
    }
  }
}

const IMPLICIT_NAMESPACE_PREFIXES = {
  rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
  rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
  owl: 'http://www.w3.org/2002/07/owl#',
  xsd: 'http://www.w3.org/2001/XMLSchema#'
};

const REVIEW_AXIOM_TYPES = Object.freeze({
  superClasses:'SubClassOf', superClassExpressions:'SubClassOf', restrictions:'SubClassOf',
  restrictionLine:'SubClassOf', anonymousSubclassLine:'SubClassOf', forkBranchRemoval:'SubClassOf',
  equivalentClasses:'EquivalentClasses', equivalentClassExpressions:'EquivalentClasses',
  allEquivalentClasses:'EquivalentClasses', complementOf:'EquivalentClasses', ComplementOf:'EquivalentClasses',
  disjointWith:'DisjointClasses', disjointClassExpressions:'DisjointClasses', allDisjointClasses:'DisjointClasses',
  types:'ClassAssertion', classNameExpression:'ClassAssertion', anonymousInstanceOfLine:'ClassAssertion',
  [OWL+'sameAs']:'SameIndividual', sameAsGroups:'SameIndividual', SameAsIndivid:'SameIndividual', SameAsIndivids:'SameIndividual',
  [OWL+'differentFrom']:'DifferentIndividuals', allDifferent:'DifferentIndividuals', DifferentIndivid:'DifferentIndividuals',
  DifferentIndivids:'DifferentIndividuals', AnonymousSubClassOf:'SubClassOf', EquivalentClass:'EquivalentClasses', Disjoint:'DisjointClasses',
  annotations:'AnnotationAssertion', connectedAnnotation:'AnnotationAssertion', associationAnnotation:'AnnotationAssertion',
  ontologyAnnotation:'Ontology annotation', inverseOf:'InverseObjectProperties', keys:'HasKey',
  associationPropertyChain:'SubObjectPropertyOf • property chain', propertyChain:'SubObjectPropertyOf • property chain',
  datatypeDefinition:'DatatypeDefinition', definitionExpression:'DatatypeDefinition', base:'DatatypeDefinition',
  associationLinks:'Property domain and range', associationEndpoint:'Property domain and range',
  attributeDomain:'Property domain', attributeRange:'Property range', attributes:'Class attribute',
  propertyMigration:'Property representation', standaloneProperty:'Property representation',
  objectListRow:'Individual membership', associationMultiplicity:'Property multiplicity',
  associationCharacteristic:'Object property characteristic', 'ontology.iri':'Ontology identity'
});

function reviewAxiomType(change) {
  const {category,bucket,field,oldValue,newValue,annotationReview,forkReview,propertyReview} = change;
  const value = newValue ?? oldValue;
  const property = bucket==='dataProperties'?'DataProperty':bucket==='annotationProperties'?'AnnotationProperty':'ObjectProperty';
  if (category==='namespace') return 'Namespace binding';
  if (category==='entity') return 'Entity declaration';
  if (change.classAxiomReview?.kind)
    return REVIEW_AXIOM_TYPES[change.classAxiomReview.kind] ?? change.classAxiomReview.kind;
  if (field==='forkDefinition')
    return forkReview?.before.complete || forkReview?.after.complete ? 'DisjointUnion' : 'HorizontalFork';
  if (field==='objFacts' || field==='dataFacts' || field==='axiomAnnotation' && value?.key?.[0]==='ObjectAssertion') {
    const prefix = value?.negative || value?.key?.[4]===true ? 'Negative' : '';
    return prefix+(field==='dataFacts'?'DataProperty':'ObjectProperty')+'Assertion';
  }
  if (field==='axiomAnnotation') {
    const owner = annotationReview?.owner ?? value?.key?.[0];
    return REVIEW_AXIOM_TYPES[owner] ?? owner ?? 'Axiom annotation';
  }
  if (field==='attributeItems' && value?.subfield==='annotations') return 'AnnotationAssertion';
  if (['subPropertyPair','superProperties'].includes(field)) return 'Sub'+property+'Of';
  if (field==='propertyGroup') return change.groupReview?.axiomType ?? 'Property group';
  if (['equivalentProperties','equivalentPropertyPair','equivalentPropertyComponent'].includes(field)) return 'Equivalent'+property+'s';
  if (['disjointProperties','disjointPropertyPair'].includes(field)) return 'Disjoint'+property+'s';
  if (field==='propertyEndpoint') return property+(propertyReview?.field==='Domain'?'Domain':'Range');
  if (field==='domain' || field==='range') return property+(field==='domain'?'Domain':'Range');
  return REVIEW_AXIOM_TYPES[field] ?? ({annotation:'AnnotationAssertion',group:'Relationship group',
    relationship:'Relationship',assertion:'Individual assertion',axiom:'OWL axiom'})[category] ?? 'Diagram change';
}

const reviewOperandFields = new Set([
  'iri','p','annotationPropertyIri','attributeIri','propertyIri','subjectIri','subclassIri','superclassIri',
  'classIri','individualIri','targetIri','fillerIri','domainIri','rangeIri','object','remainingRole','owner',
  'before','after','members','pair','subPropertyPair','equivalentPair','disjointPair',
  'withheldPairs','keyItems','chain','items','onProperty','someValuesFrom','allValuesFrom','onClass'
]);

export function syncReviewFilterMetadata(change) {
  const names = new Set();
  const add = name=>{
    if (typeof name!=='string') return;
    if (name.startsWith('<') && name.endsWith('>')) name = name.slice(1,-1);
    if (!name.startsWith('_:') && (isAbsoluteIri(name) ||
        /^[\p{L}_][\p{L}\p{N}\p{M}_.-]*$/u.test(name))) names.add(name);
  };
  const expression = text=>{
    if (typeof text!=='string') return;
    for (const [token] of text.matchAll(namespaceNameToken))
      if (!token.startsWith('@') && !namespaceExpressionKeyword.test(token)) add(token);
  };
  const operands = value=>{
    if (Array.isArray(value)) {
      value.forEach(operands);
      return;
    }
    if (typeof value==='string') {
      add(value);
      return;
    }
    for (const [field,term] of Object.entries(objectOrEmpty(value))) {
      if (reviewOperandFields.has(field)) operands(term);
      else if (['expression','text','canonical'].includes(field)) expression(term);
    }
  };
  add(change.iri);
  for (const value of [change.oldValue,change.newValue,change.propertyReview,change.groupReview]) {
    operands(value);
    if (change.field==='axiomAnnotation') operands(value?.key?.slice(1));
  }
  for (const [kind,value] of change.classAxiomReview?.operands ?? []) {
    if (kind==='expression') expression(value);
    else add(value);
  }
  for (const value of [change.forkReview?.before,change.forkReview?.after]) operands(value);
  add(change.forkReview?.member);
  for (const value of change.annotationReview?.members ?? []) add(value);
  add(change.annotationReview?.property);
  add(change.annotationReview?.iriValue && change.annotationReview.value);
  for (const value of [change.factReview?.subject,change.factReview?.property,change.factReview?.object]) add(value);
  for (const line of change.boxReview?.lines ?? []) {
    add(line.from);
    add(line.to);
    add(line.label);
  }
  for (const use of change.namespaceReview?.uses ?? []) {
    add(use.name);
    add(use.owner);
  }
  if (['anonymousInstanceOfLine','classNameExpression'].includes(change.field) && !change.oldValue?.expression)
    expression(change.description);
  return {axiomType:reviewAxiomType(change),entities:[...names]};
}

function canonicalNamespaceMap(prefixes) {
  const result = {...objectOrEmpty(prefixes)};
  if (result[''] === undefined && result[':'] !== undefined) result[''] = result[':'];
  delete result[':'];
  return result;
}

// Inspect the saved spelling, since a full IRI or another alias can denote
// the same entity without depending on the binding under review.
const namespaceNameField = /^(?:Name(?:Inv)?|ClassName|Property(?:Inv)?|InvProperty|Role|Type|Domain|Range|DataTypeDefinition|AnnotationType|Individual|(?:Super|Equivalent|Disjoint|Complement)Class(?:es)?|(?:Super|Equivalent|Disjoint|Inverse)Propert(?:y|ies)(?:Inv)?)$/u;
const namespaceExpressionField = /^(?:ClassName|(?:Super|Equivalent|Disjoint|Complement)Class(?:es)?|Domain|Range|Type|DataTypeDefinition)$/u;
const namespaceExpressionKeyword = /^(?:and|or|not|some|only|value|self|inverse|inv|min|max|exactly|that|true|false)$/iu;
const namespaceLocalName = String.raw`[\p{L}\p{N}_][\p{L}\p{N}\p{M}_.-]*`;
const namespaceNameToken = new RegExp([
  String.raw`"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|<[^<>\s]+>|@[A-Za-z]+(?:-[A-Za-z0-9]+)*`,
  String.raw`(?:[A-Za-z][\w+.-]*://|urn:)[^\s<>"'(),{}\[\]]+`,
  namespaceLocalName+String.raw`\{[^{}\s]+\}`,
  String.raw`(?:[\p{L}_][\p{L}\p{N}\p{M}_.-]*)?:`+namespaceLocalName,
  String.raw`[\p{L}_][\p{L}\p{N}\p{M}_.-]*`
].join('|'),'gu');

function namespaceDependencies(diagram,prefixes,reviewedPrefixes) {
  const graphics = diagram._diagramElements ?? {};
  const usesByPrefix = new Map([...reviewedPrefixes].map(prefix=>[prefix,[]]));
  const matches = (text,field,elementType) => {
    if (typeof text!=='string') return [];
    const datatype = ['Type','DataTypeDefinition'].includes(field) ||
      field==='Name' && elementType==='DataType' || field==='Range' && elementType==='DataProperty';
    const className = field==='ClassName' || field.endsWith('Class') || field.endsWith('Classes') ||
      field==='Name' && elementType==='Class';
    return [...text.matchAll(namespaceNameToken)].flatMap(([token])=>{
      if (/^["'<@]|^(?:[A-Za-z][\w+.-]*:\/\/|urn:)/u.test(token)) return [];
      const braces = token.match(/^(.+)\{(.+)\}$/u);
      if (braces) {
        const [,local,binding] = braces;
        return reviewedPrefixes.has(binding) ? [binding+':'+local] : [];
      }
      const colon = token.indexOf(':');
      if (colon>=0) return reviewedPrefixes.has(token.slice(0,colon)) ? [token] : [];
      if (!reviewedPrefixes.has('') || field==='AnnotationType' && standardAnnotationIri(token) ||
          className && ['Thing','Nothing'].includes(token) ||
          namespaceExpressionField.test(field) && namespaceExpressionKeyword.test(token) ||
          datatype && datatypeExpressionIri({IRItype:'simpleIRI',value:token},{})!=null ||
          field==='DataTypeDefinition' && DATA_FACET_ORDER.includes(token))
        return [];
      return [token];
    });
  };
  for (const [elementId,index] of Object.entries(objectOrEmpty(diagram._compartmentIndex))) {
    const graphic = graphics[elementId];
    if (!graphic || graphic.elementTypeName==='Namespaces') continue;
    const rows = arrayOrEmpty(index.all);
    const owner = rows.find(row=>row.name==='Name') ?? rows.find(row=>row.name==='ClassName');
    const ownerName = owner?.input ?? owner?.value;
    for (const row of rows) {
      const names = new Set();
      const addText = (text,field)=>matches(text,field,graphic.elementTypeName).forEach(name=>names.add(name));
      if (graphic.elementTypeName==='ObjectList' && row.name==='Individuals') {
        for (const item of objectListStoredRow(row,diagram).items ?? []) {
          if (item.id!=='IRI') addText(item.name,'Property');
          if (item.id==='IRI' || item.id.endsWith('_out')) addText(item.value,'Individual');
        }
      } else {
        const cells = row.nested?.length ? row.nested : [row];
        for (const cell of cells) {
          const field = cell.path?.at(-1) ?? row.name;
          if (typeof field!=='string') continue;
          if (['Key','PropertyChain'].includes(field)) {
            decodePropertyListCell(cell,name=>{
              addText(name,field);
              return associationNameIri(name,prefixes);
            },field==='Key' ? classKeyIdentity : propertyChainIdentity);
          } else if (namespaceNameField.test(field)) {
            addText(cell.input ?? cell.value,field);
          }
        }
      }
      for (const name of names) {
        const colon = name.indexOf(':');
        const prefix = colon<0 ? '' : name.slice(0,colon);
        usesByPrefix.get(prefix).push({name,elementId,compartmentId:row.compartmentId,
          type:graphic.elementTypeName ?? 'Diagram element',field:row.name ?? 'Compartment',
          ...(typeof ownerName==='string' && ownerName.trim() ? {owner:ownerName.trim()} : {})});
      }
    }
  }
  for (const uses of usesByPrefix.values()) uses.sort((a,b)=>
    a.name.localeCompare(b.name) || a.elementId.localeCompare(b.elementId) ||
    String(a.compartmentId).localeCompare(String(b.compartmentId)));
  return usesByPrefix;
}

function diffPrefixes(ctx) {
  const additions = {};
  const reviews = new Map();
  const before = canonicalNamespaceMap(ctx.oldOntology.prefixes);
  const after = canonicalNamespaceMap(ctx.newOntology.prefixes);
  const known = {...IMPLICIT_NAMESPACE_PREFIXES, ...before};
  const aliases = new Set(Object.values(known));
  const uploadedBases = new Set(Object.values(after));
  for (const prefix of uniqueSorted([...Object.keys(before), ...Object.keys(after)])) {
    const a = Object.hasOwn(known, prefix) ? known[prefix] : undefined;
    const b = Object.hasOwn(after, prefix) ? after[prefix] : undefined;
    if (a === b || a === undefined && prefix && aliases.has(b) ||
        prefix && b === undefined && ctx.parameters.namespacePolicy!=='replace' && uploadedBases.has(a)) continue;
    const op = a === undefined ? 'add' : b === undefined ? 'remove' : 'update';
    const label = prefix ? prefix+':' : 'default namespace';
    const title = op==='update' ? (prefix ? 'Conflicting namespace prefix '+label : 'Conflicting default namespace') :
      (op==='add' ? 'Add ' : 'Remove ')+(prefix ? 'namespace prefix '+label : label);
    const change = ctx.add({operation:op,category:'namespace',field:prefix,title,
      description:b || a,oldValue:a,newValue:b});
    if (op==='update' || prefix && op==='remove' && change.status==='review') {
      change.namespaceReview = {kind:prefix ? 'prefix' : 'default',prefix,
        saved:a ?? null,uploaded:b ?? null};
      reviews.set(prefix,change.namespaceReview);
      change.description = '';
      change.reason = op==='remove' ? 'Check saved uses before removing this binding' :
        prefix ? 'This prefix has a different binding in the upload' :
          'Changing the default namespace can change what unqualified names refer to';
    } else if (!prefix) {
      change.status = 'kept';
      change.reason = 'Synchronization preserves the diagram default namespace';
    } else if (op === 'add' && change.status === 'planned') {
      if (!/^[A-Za-z_][\w.-]*$/.test(prefix) ||
          ['__proto__', 'constructor', 'prototype'].includes(prefix) || !isAbsoluteIri(b)) {
        change.status = 'review';
        change.reason = 'The diagram cannot safely store this prefix or namespace IRI';
      } else if (!ctx.parameters.updateExistingElements) {
        change.status = 'kept';
        change.reason = 'updateExistingElements=false preserves the Namespaces box';
      } else {
        aliases.add(b);
        additions[prefix] = b;
      }
    }
  }
  if (reviews.size) {
    const uses = namespaceDependencies(ctx.oldOntology,known,new Set(reviews.keys()));
    for (const [prefix,review] of reviews) review.uses = uses.get(prefix);
  }
  return additions;
}

const versionsWithReplacement = new Set([OWL + 'versionIRI', OWL + 'versionInfo']);
const ontologyResourceAnnotations = new Set(['versionIRI','priorVersion',
  'backwardCompatibleWith','incompatibleWith'].map(name => OWL + name));

function annotationDatasetIsSingleGraph(quads) {
  return new Set(quads.map(q=>JSON.stringify([q?.graph?.termType || 'DefaultGraph',q?.graph?.value || '']))).size<=1;
}

function annotationRdfValue(p, term, iriValue = false) {
  const language = term?.language || '';
  const datatype = term?.datatype || '';
  const stringType = language ? RDF + 'langString' : 'http://www.w3.org/2001/XMLSchema#string';
  const supported = iriValue
    ? term?.termType === 'NamedNode' && isAbsoluteIri(term.value)
    : term?.termType === 'Literal' && (!datatype || datatype === stringType);
  return {p, v:term?.value ?? '', lang:language || null,
    unsupported:!supported || term?.value === ''};
}

function ontologyAnnotationsFromUpload(ctx, entity) {
  const rows = effectiveAnnotations(entity).filter(row => row.p !== OWL + 'imports');
  const quads = ctx.newOntology.sourceRdfQuads;
  if (!Array.isArray(quads)) return rows;
  const headers = new Map(quads.filter(q=>q?.predicate?.value===RDF+'type' &&
    q.object?.value===OWL+'Ontology' && q.subject).map(q=>[JSON.stringify(q.subject),q.subject]));
  if (headers.size!==1) {
    if (headers.size>1)
      ctx.note('ONTOLOGY_METADATA_AMBIGUOUS','Multiple ontology headers require Review before synchronizing annotations.');
    return null;
  }
  if (!annotationDatasetIsSingleGraph(quads)) {
    ctx.note('ONTOLOGY_METADATA_AMBIGUOUS','Ontology annotations across multiple RDF graphs require Review.');
    return null;
  }
  const [header] = headers.values();
  const predicates = new Set([...rows.map(row => row.p), RDFS + 'label']);
  return quads.filter(q => q?.subject?.termType === header.termType &&
    q.subject.value === header.value && predicates.has(q.predicate?.value))
    .map(q => annotationRdfValue(q.predicate.value, q.object, ontologyResourceAnnotations.has(q.predicate.value)));
}

function diffOntologyMetadata(ctx) {
  const a = objectOrEmpty(ctx.oldOntology.ontology);
  const b = objectOrEmpty(ctx.newOntology.ontology);
  const namespaceFallback = a.iriSource === 'defaultNamespace';
  if (namespaceFallback && a.iri && b.iri && a.iri !== b.iri) {
    ctx.note('ONTOLOGY_IRI_UNVERIFIED',
      `The diagram uses default namespace ${a.iri} as its ontology IRI. The upload declares ${b.iri}. The diagram's ontology identity could not be verified.`);
  } else if (a.iri && b.iri && a.iri !== b.iri) {
    ctx.note('ONTOLOGY_IRI_CHANGED',
      'The uploaded ontology IRI differs from the graphical ontology IRI; review scope before synchronizing.',
      `${a.iri} -> ${b.iri}`);
  }
  // The reader can only infer an identity from the default namespace.
  // The usual trailing separator is already explained in Comparison limits.
  const comparableFallback = namespaceFallback && b.iri &&
    (a.iri===b.iri+'#' || a.iri===b.iri+'/');
  if ((a.iri ?? null)!==(b.iri ?? null) && (!namespaceFallback || b.iri && !comparableFallback)) {
    const change = ctx.add({operation:'update',category:'field',field:'ontology.iri',
      title:namespaceFallback ? 'Unverified ontology identity' : 'Ontology identity differs',
      oldValue:a.iri ?? null,newValue:b.iri ?? null,
      uncertain:namespaceFallback ? 'The saved diagram only supplies a default namespace' :
        'Verify the saved and uploaded ontology identities before changing the ontology IRI'});
    change.identityReview = {saved:a.iri ?? null,uploaded:b.iri ?? null,savedFromDefault:namespaceFallback};
  }
  if (b.iri || Array.isArray(b.annotations)) {
    const incoming = ontologyAnnotationsFromUpload(ctx, b);
    if (!incoming) return;
    const before = effectiveAnnotations(a).filter(row => row.p !== OWL + 'imports');
    const properties = new Set([...before, ...incoming].map(row => row.p));
    for (const property of properties) {
      const oldRows = before.filter(row => row.p === property);
      const newRows = incoming.filter(row => row.p === property);
      const scopeChanged = !namespaceFallback && a.iri && b.iri && a.iri !== b.iri;
      if (scopeChanged && (oldRows.length || newRows.length)) continue;
      if (newRows.some(row=>row.unsupported))
        ctx.note('ONTOLOGY_ANNOTATION_UNSUPPORTED','The ontology Annotation box cannot preserve some uploaded RDF values.',property);
      if (property === OWL + 'versionIRI' && (oldRows.length > 1 || newRows.length > 1)) {
        ctx.note('ONTOLOGY_METADATA_AMBIGUOUS', 'Multiple version IRIs require Review before synchronization.');
        continue;
      }
      const {removed, added} = multisetDelta(oldRows, newRows, 'annotations');
      const title = row => 'Ontology annotation ' + rowTitle('annotations', row, ctx.newOntology);
      const operation = (op, value, oldValue) => ctx.add({operation:op, field:'ontologyAnnotation',
        category:'annotation', title:title(value || oldValue), oldValue, newValue:value,
        uncertain: (value || oldValue)?.unsupported ? 'The Annotation box cannot preserve this RDF value' : null});
      const replace = versionsWithReplacement.has(property) && oldRows.length === 1 &&
        newRows.length === 1 && removed.length === 1 && added.length === 1 &&
        (oldRows[0].lang || null) === (newRows[0].lang || null);
      if (replace) operation('update', added[0], removed[0]);
      else {
        for (const row of added) operation('add', row);
        for (const row of removed) {
          // Another uploaded value with the same lexical form may have an
          // unsupported datatype. Preserve the box until its type is resolved.
          if (!newRows.some(value => value.unsupported)) operation('remove', null, row);
        }
      }
    }
  }
}


const axiomBinaryTypes = new Map([
  [OWL+'equivalentClass', 'EquivalentClass'], [OWL+'disjointWith', 'Disjoint'],
  [OWL+'sameAs', 'SameAsIndivid'], [OWL+'differentFrom', 'DifferentIndivid']
]);

const configuredAxiomKinds = new Set([
  'SubClassOf','ClassAssertion','SubObjectPropertyOf','ObjectAssertion','SameAsIndivids','DifferentIndivids'
]);

export function axiomAnnotationRdfValue(p, term) {
  const language = term?.language || '';
  const datatype = term?.datatype?.value ?? term?.datatype;
  const lexical = term?.value;
  let v = lexical;
  if (term?.direction) return {p,unsupported:true};
  if (term?.termType === 'NamedNode' && isAbsoluteIri(lexical)) v = '<' + lexical + '>';
  else if (term?.termType !== 'Literal') return {p,unsupported:true};
  else if (!language && datatype && datatype !== 'http://www.w3.org/2001/XMLSchema#string') {
    if (!isAbsoluteIri(datatype)) return {p,unsupported:true};
    v = JSON.stringify(lexical) + '^^<' + datatype + '>';
  } else if (!language && /^(?:<|_:|")/.test(lexical)) v = JSON.stringify(lexical);
  return {p,v,lang:language || null,unsupported:typeof v !== 'string' || !v};
}

function sameAsAnnotationGroups(ctx, previous, items, ensure) {
  const {matched,pendingAnnotated,record} = ctx.sameIndividualGroups;
  const pairs = [...items.values()].filter(item=>item.key[0]==='SameAsIndivid');
  const pairId = pair=>JSON.stringify(['SameAsIndivid',...pair]);
  const groups = Object.values(previous).filter(owner=>owner.type==='SameAsIndivids' && matched.has(owner.elementId));
  // New groups connect in sorted member order. Use the same exported pair
  // path when deciding if one annotation can safely belong to the whole box.
  for (const members of pendingAnnotated) {
    groups.push({key:['SameAsIndivids',...members],fresh:true,
      pairs:members.slice(1).map((iri,index)=>[members[index],iri])});
  }
  for (const group of groups) {
    const members = group.key.slice(1);
    const set = new Set(members);
    const edges = group.pairs.map(pair=>items.get(pairId(pair)));
    const related = pairs.filter(item=>item.key.slice(1).every(iri=>set.has(iri)));
    const hasAnnotation = item=>item?.annotations.length || item?.unsupported;
    // An unannotated identity chain proves membership only. Preserve the
    // existing group annotation through equivalent RDF encodings.
    if (!group.fresh && !related.some(hasAnnotation)) {
      if (ctx.parameters.missingCompartmentRows==='review' && !group.ambiguous &&
          group.annotations?.length && edges.length && edges.every(Boolean) &&
          !group.pairs.some(pair=>previous[pairId(pair)])) {
        const item = ensure(group.key);
        item.pairs = group.pairs;
      }
      continue;
    }
    const otherPairs = related.filter(item=>!edges.includes(item));
    const competing = group.pairs.some(pair=>groups.some(other=>other!==group &&
      other.pairs.some(edge=>pairId(edge)===pairId(pair))));
    const signature = item=>JSON.stringify(item.annotations.map(row=>rowFingerprint(row,'annotations')).sort());
    const exact = !group.ambiguous && edges.length>0 &&
      edges.every(item=>item && item.annotations.length && !item.unsupported && item.owners.size<=1) &&
      new Set(edges.map(signature)).size===1 &&
      !competing && !otherPairs.some(hasAnnotation) && !group.pairs.some(pair=>previous[pairId(pair)]);
    if (!exact) {
      const reason = 'SameAs group annotations require the same set on every exported pair';
      ctx.note('AXIOM_ANNOTATION_REVIEW',reason+'.',group.key.join(' · '));
      record('add',members,reason);
      continue;
    }
    if (group.fresh) record('add',members);
    const item = ensure(group.key);
    item.pairs = group.pairs;
    item.annotations = edges[0].annotations;
    for (const edge of edges) items.delete(JSON.stringify(edge.key));
  }
}

function diffAnonymousSubclassAnnotations(ctx, item, source) {
  const {owner,key,restriction,dataValue} = source;
  const existing = owner.annotations;
  const fingerprint = row=>rowFingerprint(row,'annotations');
  const review = () => ctx.note('AXIOM_ANNOTATION_REVIEW',
    'Anonymous subclass axiom annotation values or their graphical owner require Review.',item.key.join(' · '));
  if (item.unsupported || item.owners.size>1 || new Set(existing.map(fingerprint)).size!==existing.length) {
    review();
    return;
  }
  const {removed,added} = multisetDelta(existing,item.annotations,'annotations');
  const slot = row=>JSON.stringify([row.p,row.lang || '']);
  const target = {elementId:owner.elementId,type:owner.type,root:owner.root};
  const value = annotation=>({key:item.key,annotation,target,anonymousSubclass:{key,restriction,dataValue}});
  const emit = (operation,row,before) => ctx.add({
    category:'annotation',field:'axiomAnnotation',operation,
    title:item.key.join(' · ')+' · '+rowTitle('annotations',row,ctx.newOntology),
    ...(operation!=='remove' ? {newValue:value(row)} : {}),
    ...(operation!=='add' ? {oldValue:value(before ?? row)} : {})
  });
  const changing = new Set(added.map(slot).filter(key=>removed.some(row=>slot(row)===key)));
  for (const key of changing) {
    const from = removed.filter(row=>slot(row)===key);
    const to = added.filter(row=>slot(row)===key);
    if (from.length===1 && to.length===1) emit('update',to[0],from[0]);
    else review();
  }
  for (const row of removed) if (!changing.has(slot(row))) emit('remove',row);
  for (const row of added) if (!changing.has(slot(row))) emit('add',row);
}

function diffAxiomAnnotations(ctx) {
  const quads = ctx.newOntology.sourceRdfQuads;
  if (!Array.isArray(quads)) return;
  if (!annotationDatasetIsSingleGraph(quads)) {
    ctx.note('AXIOM_ANNOTATION_REVIEW','Axiom Annotation ownership across multiple RDF graphs requires Review.');
    return;
  }
  const outgoing = new Map();
  const termKey = term => JSON.stringify([term?.termType, term?.value]);
  for (const quad of quads) {
    const key = termKey(quad?.subject);
    if (!outgoing.has(key)) outgoing.set(key, []);
    outgoing.get(key).push(quad);
  }
  const arcs = (node, predicate) => (outgoing.get(termKey(node)) || [])
    .filter(q => q.predicate?.value === predicate).map(q => q.object);
  const one = (node, predicate) => {
    const terms = arcs(node, predicate);
    return terms.length === 1 ? terms[0] : null;
  };
  const iri = term => term?.termType === 'NamedNode' && isAbsoluteIri(term.value);
  const rdfList = (node,namedCells=false) => {
    const members = [], seen = new Set();
    while ((node?.termType==='BlankNode' || namedCells && node?.termType==='NamedNode' && node.value!==RDF+'nil') &&
        !seen.has(termKey(node))) {
      seen.add(termKey(node));
      const member = one(node, RDF + 'first');
      if (!iri(member)) return null;
      members.push(member.value);
      node = one(node, RDF + 'rest');
    }
    return node?.value === RDF+'nil' && members.length >= 3 && new Set(members).size === members.length
      ? members : null;
  };
  const keyForTriple = (source, predicate, target) => {
    const type = axiomBinaryTypes.get(predicate);
    if (type && iri(source) && iri(target) && source.value !== target.value)
      return [type, ...[source.value,target.value].sort()];
    if (predicate === OWL+'equivalentClass' && iri(source) && target?.termType === 'BlankNode') {
      const complement = one(target, OWL+'complementOf');
      if (iri(complement) && complement.value !== source.value &&
          (outgoing.get(termKey(target)) || []).every(q =>
            [RDF+'type', OWL+'complementOf'].includes(q.predicate?.value)))
        return ['ComplementOf', ...[source.value,complement.value].sort()];
    }
    if (!iri(source) || !iri(target)) return null;
    if (predicate === RDFS+'subClassOf') return ['SubClassOf',source.value,target.value];
    if (predicate === RDF+'type' && arrayOrEmpty(ctx.newOntology.individuals?.[source.value]?.types).includes(target.value))
      return ['ClassAssertion',source.value,target.value];
    if (predicate === RDFS+'subPropertyOf' &&
        ctx.hierarchyProjection.pairs.has(subPropertyPairKey('objectProperties',source.value,target.value)))
      return ['SubObjectPropertyOf',source.value,target.value];
    if (isAbsoluteIri(predicate) && arrayOrEmpty(ctx.newOntology.individuals?.[source.value]?.objFacts)
      .some(fact=>!fact.negative && fact.p===predicate && fact.object===target.value))
      return ['ObjectAssertion',source.value,predicate,target.value,false];
    return null;
  };
  const claims = anonymousSubclassAnnotationClaims(ctx.newOntology,ctx.oldOntology);
  const sourceClaim = (subject,predicate,object,graph) =>
    claims.get(JSON.stringify([subject?.value,predicate,object?.value,graph?.value ?? '']));
  const anonymousKeys = new Map();
  const anonymousKey = claim => {
    const operands = JSON.parse(claim.key).slice(1).map(operand=>JSON.parse(operand)[1]);
    return ['AnonymousSubClassOf',...operands];
  };
  const items = new Map();
  const ensure = key => {
    const id = JSON.stringify(key);
    if (!items.has(id)) items.set(id, {key, annotations:[], owners:new Set(), unsupported:false});
    return items.get(id);
  };
  for (const quad of quads) {
    const claim = sourceClaim(quad.subject,quad.predicate?.value,quad.object,quad.graph);
    const key = claim ? anonymousKey(claim) : keyForTriple(quad.subject,quad.predicate?.value,quad.object);
    if (key) ensure(key);
    if (claim) anonymousKeys.set(JSON.stringify(key),claim);
  }
  // Alternate annotation encodings stay in inventory. In particular,
  // their presence cannot be treated as an empty upload annotation set.
  for (const quad of quads) {
    if (quad.predicate?.value!==RDF+'reifies' || quad.object?.termType!=='Quad') continue;
    const statement = quad.object;
    const claim = sourceClaim(statement.subject,statement.predicate?.value,statement.object,quad.graph);
    if (claim) ensure(anonymousKey(claim)).unsupported = true;
  }
  const structural = new Set([RDF+'type', OWL+'annotatedSource',
    OWL+'annotatedProperty', OWL+'annotatedTarget', OWL+'members', OWL+'distinctMembers',
    OWL+'sourceIndividual', OWL+'assertionProperty', OWL+'targetIndividual', OWL+'targetValue']);
  // Normalize OWL reification and group nodes from the lossless dataset
  // shared by N3 and RDFLib. Blank node identifiers never enter the key.
  for (const triples of outgoing.values()) {
    const node = triples[0]?.subject;
    const types = arcs(node, RDF+'type').map(term => term.value);
    let key = null, declarations = [];
    if (types.includes(OWL+'Axiom')) {
      const source = one(node, OWL+'annotatedSource');
      const property = one(node, OWL+'annotatedProperty');
      const target = one(node, OWL+'annotatedTarget');
      declarations = triples.filter(q => !structural.has(q.predicate?.value));
      const claim = sourceClaim(source,property?.value,target,triples[0].graph);
      if (!claim && declarations.length && (!source || !property || !target)) {
        const sources = arcs(node,OWL+'annotatedSource');
        const properties = arcs(node,OWL+'annotatedProperty');
        const targets = arcs(node,OWL+'annotatedTarget');
        if (properties.some(term=>term.value===RDFS+'subClassOf')) {
          for (const [statement,possible] of claims) {
            const [subject,,object] = JSON.parse(statement);
            if (sources.some(term=>term.value===subject) && targets.some(term=>term.value===object))
              ensure(anonymousKey(possible)).unsupported = true;
          }
        }
      }
      const candidate = claim ? anonymousKey(claim) : keyForTriple(source,property?.value,target);
      if (candidate && arcs(source, property.value).some(term => termKey(term) === termKey(target)))
        key = candidate;
    } else if (types.includes(OWL+'NegativePropertyAssertion')) {
      const source = one(node,OWL+'sourceIndividual'), property = one(node,OWL+'assertionProperty');
      const target = one(node,OWL+'targetIndividual');
      if (iri(source) && iri(property) && iri(target) && !arcs(node,OWL+'targetValue').length)
        key = ['ObjectAssertion',source.value,property.value,target.value,true];
      if (key) declarations = triples.filter(q=>!structural.has(q.predicate?.value));
    } else if (types.includes(OWL+'AllDisjointClasses') || types.includes(OWL+'AllDifferent')) {
      const distinct = types.includes(OWL+'AllDifferent');
      const type = distinct ? 'DifferentIndivids' : 'DisjointClasses';
      const allowed = [...arcs(node, OWL+'members'), ...(distinct ? arcs(node, OWL+'distinctMembers') : [])];
      const members = allowed.length === 1 ? rdfList(allowed[0],distinct) : null;
      if (members) key = [type, ...members.sort()];
      declarations = triples.filter(q => !structural.has(q.predicate?.value));
    }
    if (!key) {
      if (declarations.length) ctx.note('AXIOM_ANNOTATION_OWNER_UNSUPPORTED',
        'Some OWL axiom annotations have no supported, exact line or group representation.');
      continue;
    }
    const item = ensure(key);
    if (declarations.length) item.owners.add(termKey(node));
    for (const q of declarations) {
      const property = q.predicate?.value;
      if (key[0]==='ObjectAssertion' && arrayOrEmpty(ctx.newOntology.objectProperties?.[key[2]]?.Qualifiers)
          .some(row=>row.Property===property || associationNameIri(row.Property,ctx.newOntology.prefixes || {})===property)) {
        item.unsupported = true;
        continue;
      }
      const value = configuredAxiomKinds.has(key[0]) || ['SameAsIndivid','AnonymousSubClassOf'].includes(key[0])
        ? axiomAnnotationRdfValue(property,q.object) : annotationRdfValue(property,q.object);
      if (value.unsupported || !isAbsoluteIri(value.p)) item.unsupported = true;
      else if (!item.annotations.some(row => rowFingerprint(row,'annotations') === rowFingerprint(value,'annotations')))
        item.annotations.push(value);
    }
  }
  const previous = objectOrEmpty(ctx.oldOntology._axiomAnnotationRows);
  const propertyBoxes = ctx.oldOntology._elementIdsBySemanticKey;
  const canHaveHierarchyConnector = iri =>
    arrayOrEmpty(propertyBoxes?.[JSON.stringify(['OWLGrEd',1,'ObjectProperty',iri])]).length>0;
  sameAsAnnotationGroups(ctx,previous,items,ensure);
  for (const [id, item] of items) {
    const anonymous = anonymousKeys.get(id);
    if (anonymous) {
      diffAnonymousSubclassAnnotations(ctx,item,anonymous);
      continue;
    }
    const old = previous[id];
    if (item.key[0]==='EquivalentClass' && !old && ctx.equivalentGroupOwnsPair(item.key.slice(1))) continue;
    if (item.key[0]==='SameAsIndivid' && !old && ctx.sameIndividualGroups.ownsPair(item.key.slice(1))) continue;
    if (item.key[0]==='DifferentIndivids' && ctx.reviewedDifferentGroupKeys.has(JSON.stringify(item.key.slice(1)))) continue;
    if (item.key[0]==='DifferentIndivid' && !old && ctx.differentGroupPairs.has(JSON.stringify(item.key.slice(1)))) {
      if (item.owners.size)
        ctx.note('AXIOM_ANNOTATION_REVIEW','A binary distinctness Annotation has no exact owner on a DifferentIndivids group.',
          item.key.join(' · '));
      continue;
    }
    // Association and Attribute hierarchy entries do not own annotation
    // rows. The upload inventory preserves the complete annotated axiom.
    if (item.key[0]==='SubObjectPropertyOf' && !old && propertyBoxes &&
        !item.key.slice(1).every(canHaveHierarchyConnector)) continue;
    if (item.unsupported || item.owners.size > 1 || old?.ambiguous) {
      ctx.note('AXIOM_ANNOTATION_REVIEW', 'Axiom annotation values or their graphical owner require Review.',
        item.key.join(' · '));
      continue;
    }
    const {removed, added} = multisetDelta(old?.annotations, item.annotations, 'annotations');
    if (old?.legacy?.flatOnly && (item.annotations.length>1 ||
        item.annotations.some(row=>!row.lang && /^(?:<|_:|")|@[^\s]+$/.test(row.v)))) {
      ctx.note('AXIOM_ANNOTATION_REVIEW','The legacy SameAs group needs the repeated Annotation compartment for these values.',
        item.key.join(' · '));
      continue;
    }
    for (const [operation, rows] of [['remove', removed], ['add', added]]) {
      for (const row of rows) {
        const target = old?.elementId ? {elementId:old.elementId, type:old.type,
          root:old.root, parentLineId:old.parentLineId} : null;
        const value = {key:item.key, annotation:row, ...(target ? {target} : {}),
          ...(item.pairs ? {pairs:item.pairs} : {})};
        ctx.add({category:'annotation', field:'axiomAnnotation', operation,
          title:item.key.join(' · ') + ' · ' + rowTitle('annotations', row, ctx.newOntology),
          ...(operation === 'add' ? {newValue:value} : {oldValue:value})});
      }
    }
  }
}

/**
 * Copy ontology semantics without sharing mutable arrays or nested records with
 * either caller. N3 parser state contains Sets/Maps, so JSON cloning would lose
 * information. Graphical reader internals are intentionally not copied into
 * semantic rows: they are passed through the delta root _graphics index.
 */
function cloneSyncData(value, seen = new WeakMap()) {
  if (value === null || typeof value !== 'object') return value;
  if (seen.has(value)) return seen.get(value);
  if (value instanceof Set) {
    const copy = new Set(); seen.set(value, copy);
    for (const item of value) copy.add(cloneSyncData(item, seen));
    return copy;
  }
  if (value instanceof Map) {
    const copy = new Map(); seen.set(value, copy);
    for (const [key, item] of value) copy.set(cloneSyncData(key, seen), cloneSyncData(item, seen));
    return copy;
  }
  if (Array.isArray(value)) {
    const copy = []; seen.set(value, copy);
    for (const item of value) copy.push(cloneSyncData(item, seen));
    return copy;
  }
  const copy = {}; seen.set(value, copy);
  for (const [key, item] of Object.entries(value)) {
    // A graphical read snapshot can contain large nested MongoDB records;
    // those belong in oldOntology and are referenced by IDs instead.
    if (key === '_graphics' || key === '_sync' || key === '_diagramElements' ||
        key === '_semanticIndex' || key === '_elementIdsBySemanticKey' ||
        key === '_compartmentIndex' || key === 'diagnostics') continue;
    copy[key] = cloneSyncData(item, seen);
  }
  return copy;
}

/**
 * Minimal GRAPHICAL CHANGE payload. The named ontology buckets contain ONLY
 * entities with actionable operations, not copies of unchanged entities.
 *
 * - add: complete new semantic entity, plus _sync.action='add'
 * - update: iri/prefixed, _graphics and only _sync.add/remove/set fields
 * - delete: identity and _graphics, plus _sync.action='delete'
 *
 * All unchanged existing graphic elements are addressable via root _graphics.
 * The preview builder includes only 'planned' changes; the review builder
 * includes only 'approved' changes. Neither performs any writes.
 */
function oldGraphicIndex(oldOntology) {
  return {
    semanticIndex: objectOrEmpty(oldOntology?._semanticIndex),
    elementIdsBySemanticKey: objectOrEmpty(oldOntology?._elementIdsBySemanticKey),
    diagramElements: objectOrEmpty(oldOntology?._diagramElements),
    compartmentIndex: objectOrEmpty(oldOntology?._compartmentIndex)
  };
}

function graphicsForChange(change, graphics) {
  const entityIds = arrayOrEmpty(change?.graphical?.elementIds);
  const result = [];
  for (const elementId of entityIds) {
    if (graphics.diagramElements[elementId]) result.push(graphics.diagramElements[elementId]);
    else result.push({ elementId });
  }
  return result;
}

function makeDeltaEntity(change, graphics, prefixes) {
  const iri = change.iri;
  const source = change.operation === 'add' ? change.newValue : change.oldValue;
  const prefixed = source?.prefixed ?? compactName(iri, { prefixes });
  const identity = { iri, ...(prefixed == null ? {} : { prefixed }) };
  if (change.category === 'entity' && change.operation === 'add') {
    const entity = isRecord(source) ? cloneSyncData(source) : identity;
    entity.iri = iri;
    entity._sync = { action: 'add' };
    return entity;
  }
  return {
    ...identity,
    _graphics: graphicsForChange(change, graphics),
    _sync: change.category === 'entity' && change.operation === 'remove'
      ? { action: 'delete' }
      : { action: 'update', add: {}, remove: {}, set: {} }
  };
}

function putNested(object, dottedField, value) {
  const path = dottedField.split('.');
  let target = object;
  for (let i = 0; i < path.length - 1; i++) {
    target = target[path[i]] ||= {};
  }
  target[path[path.length - 1]] = cloneSyncData(value);
}

function appendFieldChange(target, field, operation, value) {
  if (operation === 'update' && field === 'attributes') {
    (target._sync.set.attributes ||= []).push(cloneSyncData(value));
  } else if (operation === 'update') {
    putNested(target._sync.set, field, value);
  } else if (operation === 'add' || operation === 'remove') {
    const list = (target._sync[operation][field] ||= []);
    list.push(cloneSyncData(value));
  }
}

function addRootRelationship(root, change) {
  const bucket = change.bucket || 'ontology';
  const field = change.field || 'unknown';
  const collection = (root.relationships[bucket] ||= {});
  const entry = (collection[field] ||= { add: [], remove: [] });
  entry[change.operation].push(cloneSyncData(
    change.operation === 'add' ? change.newValue : change.oldValue
  ));
}

/**
 * Construct an ontology-shaped, change-ONLY payload. `changes` already have
 * the user's requested policy/status; only eligible changes become actions.
 * `_graphics` is shared by reference to avoid copying large MongoDB snapshots.
 * Consumers MUST treat it as read-only. The three lookup maps are not semantic
 * ontology records and are never included in comparison operations.
 */
export function buildDeltaSyncOntology(changes, {
  oldPrefixes = {}, newPrefixes = {}, graphics = {},
  stage = 'proposal', approved = false, newClassAttributes = {}, namespaceContext = null, individualTypeTargets = {}
} = {}) {
  if (!Array.isArray(changes)) {
    throw new TypeError('buildDeltaSyncOntology expects a changes array');
  }
  const graphicIndex = {
    semanticIndex: objectOrEmpty(graphics.semanticIndex),
    elementIdsBySemanticKey: objectOrEmpty(graphics.elementIdsBySemanticKey),
    diagramElements: objectOrEmpty(graphics.diagramElements),
    compartmentIndex: objectOrEmpty(graphics.compartmentIndex)
  };
  const root = {
    mode: 'delta', stage, approved,
    // Policy approval is NOT the same as validated graphical write safety.
    renderingReady: false,
    prefixes: { add: {}, remove: [], set: {} },
    incomingPrefixes: canonicalNamespaceMap(newPrefixes),
    namespaceContext, forkDefinitions:[],
    ontology: { add: {}, remove: {}, set: {} },
    axiomAnnotations: [], connectedAnnotations: [], anonymousSubclassLines: [], anonymousInstanceOfLines: [],
    reviewedNamedGeneralizations: [], reviewedInstanceOfLines: [],
    reviewedClassNameRows: [], reviewedClassAxioms: [], reviewedGroups: [], reviewedPropertyGroups: [], reviewedProperties: [], reviewedIndividualFacts: [], reviewedAnnotations: [],
    propertyBoxes: [],
    relationships: {},
    restrictionLines: [], // Exact, approved graphical Restriction line operations.
    classExpressionRows: [],
    objectListRows: [], // Independent of Class creation/deletion payload.
    groups: {},
    operationIds: [],
    boxDeletions: []
  };
  const delta = {
    prefixes: canonicalNamespaceMap(oldPrefixes),
    classes: {}, individuals: {}, objectProperties: {}, dataProperties: {},
    annotationProperties: {}, dataTypes: {},
    allEquivalentClasses: [], allDisjointClasses: [], allDisjointProperties: [], allDifferent: [], sameAsGroups: [],
    _graphics: graphicIndex,
    _sync: root
  };

  const selected = changes.filter(change =>
    stage === 'reviewed' ? change.status === 'approved' : change.status === 'planned');
  const branchRemovals = new Map();
  for (const change of selected) {
    const { category, bucket, iri, field, operation } = change;
    root.operationIds.push(change.id);

    if (category === 'namespace') {
      const prefix = field;
      if (operation === 'add') {
        root.prefixes.add[prefix] = change.newValue;
      } else if (operation === 'remove') {
        root.prefixes.remove.push(prefix);
      } else {
        root.prefixes.set[prefix] = change.newValue;
      }
      continue;
    }

    if (!bucket && field === 'ontology.iri') {
      root.ontology.set.iri = change.newValue;
      continue;
    }
    const propertyReview = change.reviewDecision==='delete' ? change.reviewDelete?.property :
      change.reviewDecision==='replace' ? change.reviewReplace?.property : null;
    if (propertyReview) {
      root.reviewedProperties.push({...cloneSyncData(propertyReview),propertyReview:cloneSyncData(change.propertyReview)});
      continue;
    }
    if (['standaloneProperty','propertyMigration'].includes(field)) {
      root.propertyBoxes.push({field,bucket,iri,value:cloneSyncData(change.newValue)});
      continue;
    }
    if (field==='forkDefinition') {
      root.forkDefinitions.push({iri,old:cloneSyncData(change.oldValue),after:cloneSyncData(change.newValue),
        ...(change.reviewDecision==='delete' || change.reviewDecision==='replace' ?
          {reviewed:true,forkReview:cloneSyncData(change.forkReview)} : {})});
      continue;
    }
    if (field==='forkBranchRemoval') {
      const old = change.oldValue;
      if (!branchRemovals.has(old.forkId)) branchRemovals.set(old.forkId,{iri,old,changes:[]});
      branchRemovals.get(old.forkId).changes.push(change);
      continue;
    }
    const selectedAnnotation = change.reviewDecision==='delete' ? change.reviewDelete?.annotation :
      change.reviewDecision==='replace' ? change.reviewReplace?.annotation : null;
    if (selectedAnnotation) {
      root.reviewedAnnotations.push({...cloneSyncData(selectedAnnotation),
        annotationReview:cloneSyncData(change.annotationReview)});
      continue;
    }
    if (change.reviewDecision==='replace' && change.reviewReplace) {
      root.reviewedClassNameRows.push(cloneSyncData(change.reviewReplace));
      continue;
    }
    if (change.reviewDecision==='delete' && change.reviewDelete?.individualFact) {
      root.reviewedIndividualFacts.push({...cloneSyncData(change.reviewDelete.individualFact),
        factReview:cloneSyncData(change.factReview)});
      continue;
    }
    if (change.reviewDecision==='delete' && change.reviewDelete?.propertyGroup) {
      root.reviewedPropertyGroups.push({...cloneSyncData(change.reviewDelete.propertyGroup),
        groupReview:cloneSyncData(change.groupReview)});
      continue;
    }
    if (change.reviewDecision==='delete' && change.reviewDelete?.namedGroup) {
      root.reviewedGroups.push({field,value:cloneSyncData(change.groupReview.members),
        reviewedGroup:cloneSyncData(change.reviewDelete.namedGroup),groupReview:cloneSyncData(change.groupReview)});
      continue;
    }
    if (change.reviewDecision==='delete' && change.reviewDelete?.classAxiom) {
      root.reviewedClassAxioms.push({iri,field,title:change.title,...cloneSyncData(change.reviewDelete.classAxiom)});
      continue;
    }
    if ((change.reviewDecision==='delete' || change.verifiedTypeRemoval) && change.reviewDelete?.className) {
      root.reviewedClassNameRows.push(cloneSyncData(change.reviewDelete.className));
      continue;
    }
    if ((change.reviewDecision==='delete' || change.verifiedTypeRemoval) && change.reviewDelete?.relationship) {
      const lines = change.reviewDelete.representation==='InstanceOf' ? root.reviewedInstanceOfLines : root.reviewedNamedGeneralizations;
      lines.push({action:'remove',value:cloneSyncData(change.reviewDelete.relationship),
        reviewedLineId:change.reviewDelete.lineId});
      continue;
    }
    if (field==='anonymousSubclassLine' || field==='anonymousInstanceOfLine') {
      const lines = field==='anonymousSubclassLine' ? root.anonymousSubclassLines : root.anonymousInstanceOfLines;
      lines.push({action:operation,
        value:cloneSyncData(operation==='add' ? change.newValue : change.oldValue),
        ...(change.reviewDecision==='delete' ? {reviewedLineId:change.reviewDelete.lineId} : {})});
      continue;
    }
    if (field==='connectedAnnotation') {
      root.connectedAnnotations.push({action:operation,bucket,iri,
        value:cloneSyncData(operation==='remove'?change.oldValue:change.newValue),
        ...(['update','repair'].includes(operation) ? {oldValue:cloneSyncData(change.oldValue)} : {})});
      continue;
    }
    if (field === 'ontologyAnnotation' || field === 'axiomAnnotation') {
      const operations = field === 'axiomAnnotation' ? root.axiomAnnotations : (root.ontology.annotations ||= []);
      operations.push({action:operation, value:cloneSyncData(operation === 'remove' ? change.oldValue : change.newValue),
        ...(operation === 'update' ? {oldValue:cloneSyncData(change.oldValue)} : {})});
      continue;
    }
    if (!bucket && category === 'annotation') {
      root.ontology[operation].annotations ||= [];
      root.ontology[operation].annotations.push(cloneSyncData(
        operation === 'add' ? change.newValue : change.oldValue
      ));
      continue;
    }
    if (category === 'group' && GROUPS[field]) {
      const group = (root.groups[field] ||= { add: [], remove: [] });
      const value = cloneSyncData(operation === 'add' ? change.newValue : change.oldValue);
      group[operation].push(value);
      if (operation === 'add') delta[field].push(cloneSyncData(value));
      continue;
    }

    if (category==='compartment' && bucket==='classes' && iri &&
        Object.hasOwn(CLASS_EXPRESSION_ROOTS,field)) {
      root.classExpressionRows.push({iri,field,action:operation,
        value:cloneSyncData(operation==='remove' ? change.oldValue : change.newValue)});
      continue;
    }
    if (field==='objectListRow' && bucket==='classes' && iri) {
      root.objectListRows.push({classIri:iri,action:operation,
        ...(change.oldValue?{oldValue:cloneSyncData(change.oldValue)}:{}),
        ...(change.newValue?{newValue:cloneSyncData(change.newValue)}:{})});
      continue;
    }
    // Restriction lines must remain independent of Class add/delete entity payloads.
    // In particular, a newly created Class has no _sync.add field tasks.
    if (field === 'restrictionLine' && bucket === 'classes' && iri) {
      root.restrictionLines.push({ action: operation,
        ...(operation === 'update' ? { oldValue: cloneSyncData(change.oldValue),
          newValue: cloneSyncData(change.newValue) } :
          { value: cloneSyncData(operation === 'add' ? change.newValue : change.oldValue) })
      });
      continue;
    }
    // Symmetric/inverse edges have no owning entity: represent them ONCE.
    if (category === 'relationship' && !iri) {
      addRootRelationship(root, change);
      continue;
    }

    if (!bucket || !iri || !BUCKETS[bucket]) {
      // Unsupported structural change: do not turn it into a renderer action.
      root.unassigned ||= [];
      root.unassigned.push(cloneSyncData(change));
      continue;
    }
    const entries = delta[bucket];
    if (category === 'entity') {
      if (operation === 'remove' && change.deletionEvidence?.deletion)
        root.boxDeletions.push({bucket,iri,...cloneSyncData(change.deletionEvidence.deletion),
          reviewedBox:change.reviewDecision==='delete' && change.reviewDelete?.box===true,
          ...(change.boxReview ? {boxReview:cloneSyncData(change.boxReview)} : {}),
          ...(change.propertyReview ? {propertyReview:cloneSyncData(change.propertyReview)} : {})});
      entries[iri] = makeDeltaEntity(change, graphicIndex, delta.prefixes);
      if (bucket==='dataTypes' && operation==='add')
        Object.assign(entries[iri],datatypeDefinitionState(change.newValue,newPrefixes));
      if (bucket === 'classes' && operation === 'add') {
        const attrs = Object.values(objectOrEmpty(newClassAttributes[iri]));
        if (attrs.length) entries[iri]._sync.add = { attributes: cloneSyncData(attrs) };
      }
      continue;
    }
    let entity = entries[iri];
    if (!entity) {
      entity = makeDeltaEntity(change, graphicIndex, delta.prefixes);
      entries[iri] = entity;
    }
    // If a whole entity is already scheduled for creation/deletion, its
    // component-level changes are handled by that operation, not duplicated.
    if (entity._sync.action !== 'update') continue;
    if (typeof field !== 'string' || !field) {
      root.unassigned ||= [];
      root.unassigned.push(cloneSyncData(change));
      continue;
    }
    if (bucket==='individuals' && field==='types' && Object.hasOwn(individualTypeTargets,iri))
      entity._sync.desiredTypes = [...individualTypeTargets[iri]];
    appendFieldChange(entity, field, operation,
      operation === 'remove' ? change.oldValue : change.newValue);
  }
  for (const {iri,old,changes} of branchRemovals.values()) {
    const removed = new Set(changes.map(change=>change.newValue.member));
    const after = {members:old.members.filter(member=>!removed.has(member)),disjoint:false,complete:false};
    const annotations = changes.flatMap(change=>change.forkReview.annotations);
    root.forkDefinitions.push({iri,old:cloneSyncData(old),after,reviewed:true,
      forkReview:describeForkReview(old,after,cloneSyncData(annotations),
        changes.length===1 ? changes[0].newValue.member : undefined),
      reviewedBranchRemoval:true});
  }
  return delta;
}

export function hasSyncReviewAction(change) {
  return Boolean(change.reviewDelete || change.reviewReplace || change.reviewAdd);
}

/**
 * Review stage: resolve undecided or ineligible items as KEEP. This
 * includes requested deletes awaiting ownership checks, ambiguous matches,
 * changed-prefix conflicts, complex restrictions and group connectors.
 *
 * Kept proposals remain in result.changes but are absent from the approved
 * renderer delta. No database action occurs here.
 */
export function reviewSyncChanges(syncResult, decisions = new Map()) {
  if (!isRecord(syncResult) || !Array.isArray(syncResult.changes) ||
      !isRecord(syncResult.ontology?._graphics) || !isRecord(syncResult._syncContext)) {
    throw new TypeError('reviewSyncChanges expects a syncOntology() result');
  }
  const changes = syncResult.changes.map(original => {
    const review = original.status==='review';
    const deleteApproved = review && original.reviewDelete && decisions.get(original.id)==='delete';
    const replaceApproved = review && original.reviewReplace && decisions.get(original.id)==='replace';
    const addApproved = review && original.reviewAdd && decisions.get(original.id)==='add';
    const entry = {...original,approved:original.status==='planned' || !!deleteApproved || !!replaceApproved || !!addApproved};
    entry.reviewDecision = addApproved ? 'add' : replaceApproved ? 'replace' : deleteApproved ? 'delete' :
      review || original.status==='kept' ? 'keep' : 'apply';
    entry.previousStatus = original.status;
    entry.status = entry.approved ? 'approved' : 'kept';
    if (review && !entry.approved) {
      const decision = decisions.get(original.id)==='keep' ? 'Kept in Review' : 'Review defaults to Keep';
      entry.reason = [original.reason,decision].filter(Boolean).join('. ');
    }
    return entry;
  });
  const reviewed = {
    ...syncResult,
    version: 4,
    mode: 'reviewed',
    changes,
    summary: {},
    report: { title: 'Ontology synchronization - reviewed changes', sections: [] },
    warnings: [...arrayOrEmpty(syncResult.warnings)],
    metadata: { ...objectOrEmpty(syncResult.metadata),
      reviewDefault: 'keep',
      graphicalWritesAllowed: false,
      canApplyAutomatically: false
    },
    _syncContext: {
      oldPrefixes: { ...objectOrEmpty(syncResult._syncContext.oldPrefixes) },
      newPrefixes: { ...objectOrEmpty(syncResult._syncContext.newPrefixes) },
      namespaceContext: syncResult._syncContext.namespaceContext,
      newClassAttributes: objectOrEmpty(syncResult._syncContext.newClassAttributes),
      individualTypeTargets: objectOrEmpty(syncResult._syncContext.individualTypeTargets)
    }
  };
  reviewed.ontology = buildDeltaSyncOntology(changes, {
    ...reviewed._syncContext,
    graphics: syncResult.ontology._graphics,
    stage: 'reviewed', approved: true
  });
  // Carry normalized synchronization choices to the renderer. It must not
  // guess graphical placement rules from import display settings.
  reviewed.ontology._sync.syncParameters = { ...objectOrEmpty(syncResult.parameters) };
  return summarize(reviewed);
}

/**
 * Read-only, two-way semantic diff; not a reconciled graphical edit plan.
 *
 * Important limitations:
 *  - Does not decide where an OWL fact is DRAWN. visualizeOntology() still
 *    owns all importSettings checks and graphical representation decisions.
 *  - Does not identify imported vs manually-created graphical elements.
 *  - Does not infer edits from a previous baseline (no three-way merge yet).
 *  - Named Restriction line identity/flags/cardinality are supported only
 *    when they project to one uniquely identified graphical line. Ambiguous
 *    OWL blank-node groups remain deferred. Named Classes support textual Boolean
 *    axioms and restrictions with Boolean fillers.
 *  - Unsafe removal candidates remain Review and default to Keep.
 *  - A reviewed delta is still not graphical-write-ready until the renderer
 *    implements reliable element/compartment matching and dependency checks.
 */
export function syncOntology(oldOntology, newOntology, syncParameters = {}, importSettings = {}) {
  if (!isRecord(oldOntology) || !isRecord(newOntology)) {
    throw new TypeError('syncOntology expects oldOntology and newOntology objects');
  }
  const parameters = normalizeSyncParameters(syncParameters);
  newOntology = projectAnonymousDisjointUnions(newOntology);
  // The full importer derives Attribute multiplicities from Class restrictions
  // before drawing. Compare and build deltas from the same effective values.
  // This rebinds only the local parameter; the caller's ontology is untouched.
  const attributeMultiplicities = projectAttributeMultiplicities(newOntology, importSettings);
  for (const [propertyIri, placement] of attributeMultiplicities) {
    // Preserve a matching existing text row during sync. Moving it to an
    // attribute would make its deletion depend on the missing-row policy.
    const previous = collectClassExpressionSet(oldOntology.classes?.[placement.classIri],
      'superClassExpressions', newOntology);
    if ([...placement.restrictions].some(restriction => {
      const text = (restriction.redundantDataRangeText || restriction.fallbackExpression)?.trim();
      return text && (previous.unresolved.has(text) ||
        previous.accepted.has(normalizeClassExpression(text,newOntology)?.text));
    })) attributeMultiplicities.delete(propertyIri);
  }
  newOntology = withDerivedAttributeMultiplicities(newOntology, importSettings, attributeMultiplicities);
  newOntology = withDerivedAssociationMultiplicities(newOntology, importSettings);
  const disjointProjection = projectPropertyDisjointness(newOntology);
  const equivalenceProjection = projectPropertyEquivalence(disjointProjection.ontology);
  const equivalenceIndex = indexPropertyRelationRows(oldOntology,'equivalentProperties');
  const hierarchyProjection = projectPropertyHierarchy(equivalenceProjection.ontology);
  const chainProjection = projectPropertyChains(hierarchyProjection.ontology);
  const keyProjection = projectClassKeys(chainProjection.ontology);
  const inverseProjection = projectPropertyInverses(keyProjection.ontology);
  const semanticOntology = inverseProjection.ontology;
  const equivalenceTopology = comparePropertyEquivalence(equivalenceIndex,equivalenceProjection,
    arrayOrEmpty(semanticOntology.sourceRdfQuads));
  const drawableEquivalences = [...equivalenceProjection.pairs].filter(([key])=>!equivalenceTopology.keptAfter.has(key));
  newOntology = withNamedPropertyPairs(semanticOntology,'equivalentProperties',drawableEquivalences.map(([,pair])=>pair));
  const { result, add, note } = resultBuilder(oldOntology, newOntology, parameters);
  const ctx = { oldOntology, newOntology, semanticOntology, importSettings, parameters, add, note, attributeMultiplicities,
    retainedClassNames:new Map(),
    disjointProjection, equivalenceProjection, equivalenceIndex, equivalenceTopology, hierarchyProjection, chainProjection, keyProjection, inverseProjection,
    connectedProperties:new Map(), anonymousAssertions:anonymousClassAssertionIndex(newOntology),
    routedRestrictions:{before:new Set(),after:new Set()} };
  for (const issue of new Set(disjointProjection.issues))
    note('DISJOINT_PROPERTY_REVIEW','Some uploaded property disjointness axioms require Review.',issue);
  for (const issue of new Set(equivalenceProjection.issues))
    note('EQUIVALENT_PROPERTY_REVIEW','Some uploaded property equivalence axioms require Review.',issue);

  for (const issue of new Set(hierarchyProjection.issues))
    note('SUBPROPERTY_REVIEW','Some uploaded subproperty axioms require Review.',issue);

  if (chainProjection.invalid.size)
    note('PROPERTY_CHAIN_REVIEW','Some uploaded property chains have incomplete or unsupported operands.');

  if (keyProjection.invalid.size)
    note('CLASS_KEY_REVIEW','The upload contains keys with an unresolved Class or an unsupported property list.');
  if (inverseProjection.invalid.size)
    note('INVERSE_PROPERTY_REVIEW','Some uploaded inverse axioms have no supported named Association roles.');

  // Future: warn for unknown/unsupported sync parameters; do not silently
  // interpret them as import parameters.
  if (!isRecord(importSettings)) note('INVALID_IMPORT_SETTINGS',
    'importSettings should be an object. Rendering rules are evaluated later.');
  if (arrayOrEmpty(oldOntology.unprocessedAxioms).length || arrayOrEmpty(oldOntology.diagnostics?.pending).length) {
    note('INCOMPLETE_EXISTING_READER',
      'The existing diagram contains semantic data that the reader did not completely reconstruct. Removal candidates are unsafe.');
  }
  if (arrayOrEmpty(newOntology.unprocessedAxioms).length) {
    note('UNPROCESSED_NEW_AXIOMS',
      'The uploaded ontology contains unprocessed axioms; this preview cannot account for all OWL semantics.');
  }
  if (Object.keys(objectOrEmpty(oldOntology._diagramElements)).length &&
      !Object.keys(objectOrEmpty(oldOntology._semanticIndex)).length) {
    note('GRAPHIC_KEYS_UNAVAILABLE',
      'No unique semantic keys were found in the existing diagram; matching graphical IDs needs review.');
  }
  note('TWO_WAY_ONLY',
    'Sync compares the current saved diagram with the upload. The same sync settings apply to manual edits and earlier sync changes.');

  // Explicitly disclose omitted scopes when they occur, rather than making a
  // zero-change preview look like a complete statement about the diagram.
  for (const bucket of ['objectProperties', 'dataProperties', 'annotationProperties']) {
    const before = objectOrEmpty(oldOntology[bucket]);
    const after = objectOrEmpty(newOntology[bucket]);
    for (const iri of uniqueSorted([...Object.keys(before), ...Object.keys(after)])) {
      if (!same(before[iri]?.Qualifiers ?? [], after[iri]?.Qualifiers ?? [])) {
        note('QUALIFIERS_DEFERRED',
          'Qualifier differences are not compared in this version.', iri);
      }
    }
  }
  if (Object.values(objectOrEmpty(oldOntology._diagramElements)).some(
    element => element?.elementTypeName === 'Classifier'
  )) {
    note('CLASSIFIER_DEFERRED',
      'Classifier graphical compartments are not synchronized in this version.');
  }
  if (Object.values(objectOrEmpty(oldOntology._diagramElements)).some(
    element => element?.elementTypeName === 'Annotation' &&
      !arrayOrEmpty(oldOntology.ontology?._annotationBoxes).some(box => box.elementId === element.elementId) &&
      !arrayOrEmpty(oldOntology._connectedAnnotations).some(box=>box.boxId===element.elementId)
  )) {
    note('CONNECTOR_ANNOTATIONS_DEFERRED',
      'Annotation boxes outside the Class and Individual connector scope need Review.');
  }

  if (objectListEnabled(importSettings)) {
    const unrepresented=Object.entries(objectOrEmpty(newOntology.individuals)).filter(([,ind])=>
      arrayOrEmpty(ind.annotations).length || ind.label != null || ind.comment != null ||
      arrayOrEmpty(ind.objFacts).some(f=>
        [OWL+'sameAs',OWL+'differentFrom'].includes(f.p)));
    if (unrepresented.length) note('OBJECT_LIST_NONROW_AXIOMS',
      'ObjectList JSON rows do not encode individual annotations, owl:sameAs or owl:differentFrom. These require separate graphical/textual representation or export round-trip verification.',
      unrepresented.map(([iri])=>iri).join(', '));
  }
  projectInverseRestrictionRows(ctx);
  const namespaceAdds = diffPrefixes(ctx);
  diffOntologyMetadata(ctx);
  diffEquivalentClassGroups(ctx);
  diffDifferentIndividualGroups(ctx);
  diffSameIndividualGroups(ctx);
  diffAxiomAnnotations(ctx);
  diffConnectedAnnotations(ctx);
  planPropertyRepresentations(ctx);
  ctx.inverseChanges = planInversePropertyChanges(ctx);
  planAnonymousDisjointClassGroups(ctx);
  planForkDefinitions(ctx);
  diffGraphicalRestrictionLines(ctx);
  diffAnonymousSubclassLines(ctx);
  diffEntityCollections(ctx);
  reviewForkBranchRemovals(ctx, result);
  diffClassExpressionRows(ctx, namespaceAdds);
  diffClassKeys(ctx);
  diffAssociationAppearances(ctx);
  diffAssociationMultiplicities(ctx);
  diffAssociationCharacteristics(ctx);
  diffAssociationAnnotations(ctx);
  diffPropertyChains(ctx);
  diffClassAttributes(ctx);
  diffObjectListRows(ctx);
  diffSymmetric(ctx, diffDisjointClassGroups(ctx));
  diffIndividualSymmetric(ctx);
  diffGroups(ctx);
  planBoxDeletions(result, ctx);
  markClassAxiomReviews(ctx,result);
  markNamedRelationshipReviews(ctx,result);
  markIndividualFactReviews(ctx,result);
  markAnnotationReviews(ctx,result);
  combineReviewedBoxDependencies(result);

  // The concrete Review entry also covers the semantic domain/range diff.
  const reviewedEndpoints = new Set(result.changes.flatMap(change=>{
    const review = change.propertyReview;
    if (!review) return [];
    if (change.field==='associationEndpoint') return ['domain','range'].map(field=>
      JSON.stringify([change.bucket,review.iri,field]));
    if (['attributeDomain','attributeRange'].includes(change.field)) {
      const bucket = ctx.oldOntology.dataProperties?.[review.iri] ? 'dataProperties' : 'objectProperties';
      if (ctx.oldOntology.dataProperties?.[review.iri] && ctx.oldOntology.objectProperties?.[review.iri])
        return [];
      return [JSON.stringify([bucket,review.iri,review.field.toLowerCase()])];
    }
    return [];
  }));
  result.changes = result.changes.filter(change=>
    !reviewedEndpoints.has(JSON.stringify([change.bucket,change.iri,change.field])));

  explainKeepOnlyReviews(ctx,result);

  // TODO (deferred by user): interpret Classifier Values rows and Qualifiers
  //       when requested. Standalone Annotation boxes linked by Connector
  //       should be included under their target ontology entities, not
  //       reported as separate orphan graphical elements.
  // TODO: reconcile ambiguous OWL restrictions and graphical line splits/merges;
  //       normalize n-ary group axioms vs binary edges;
  //       reconcile property domain/range with Class attribute representation;
  //       identify visualization ownership and side effects per import setting;
  //       build stable per-compartment/row targets using _compartmentIndex;
  //       load last-import snapshot for three-way conflict detection.
  // The delta and human report derive from the SAME change records.
  // A changed annotation remains remove+add, never an in-place row update.
  // This is a read-only proposed plan, NOT an apply-ready renderer input.
  result._syncContext = {
    namespaceContext: oldOntology._deletionContext ? {
      diagramId: oldOntology._deletionContext.diagramId,
      projectId: oldOntology._deletionContext.projectId,
      versionId: oldOntology._deletionContext.versionId,
      diagramTypeId: oldOntology._deletionContext.diagramTypeId
    } : null,
    oldPrefixes: { ...objectOrEmpty(oldOntology.prefixes) },
    newPrefixes: { ...objectOrEmpty(newOntology.prefixes) },
    individualTypeTargets: Object.fromEntries(uniqueSorted(result.changes.filter(change=>
      change.bucket==='individuals' && change.field==='types' && change.iri).map(change=>change.iri))
      .map(iri=>[iri,uniqueSorted(arrayOrEmpty(newOntology.individuals?.[iri]?.types))])),
    newClassAttributes: Object.fromEntries(
      Object.keys(objectOrEmpty(newOntology.classes)).map(iri =>
        [iri,Object.fromEntries(Object.entries(classAttributeRecords(newOntology,iri))
          .filter(([,record])=>propertyAttributeAllowed(ctx,record,iri)))]))
  };
  result.ontology = buildDeltaSyncOntology(result.changes, {
    ...result._syncContext,
    graphics: oldGraphicIndex(oldOntology),
    stage: 'proposal', approved: false
  });
  result.ontology._sync.syncParameters = { ...parameters };
  result.version = 4;
  return summarize(result);
}

export default syncOntology;