/**
 * OWLGrEd incremental renderer - synchronization-only scaffold.
 *
 * Input: reviewSyncChanges(syncOntology(...)).ontology.
 * This is a DELTA ontology, not a full ontology. Unchanged entities are omitted.
 *
 * CURRENT STATUS: named Class boxes, direct/inverse Class Restriction lines,
 * Association Name / explicit inverse NameInv lines, both end characteristics
 * and multiplicities, Annotation/Keys rows and data-property
 * Class.Attributes add/remove, scalar updates and approved nested JSON-item updates,
 * preserving the root compartment ID. Approved
 * removal of existing Class rows uses the
 * verified OWLGrEd removeCompartment Meteor method with live row validation.
 * Direct Generalization, HorizontalFork, graphical SameAsIndivid / DifferentIndivid
 * and grouped SameAsIndivids / DifferentIndivids connectors are supported.
 * ComplementOf synchronizes binary lines between named Classes.
 * Named box deletion uses reviewed, live-validated dependency units.
 * Execution is opt-in via { execute: true }; preview is the default.
 *
 * Normal / project ontology import remains in import_OWLGrEd.js.
 */
import { Create_New_OWLGrEd_Element, Create_OWLGrEd_Element } from '../shared/OWLGrEd_Element.js';
import { Utilities } from '../../../../../platform/client/js/utilities/utils.js';
import { isBuiltInDatatype } from '../shared/qualifiersRdf12_OWLGrEd.js';
import { annotationPropertyEndpointInput, annotationPropertyEndpointIri,
  annotationPropertyEndpointName } from '../shared/annotationPropertyEndpoints_OWLGrEd.js';
import { Compartments, CompartmentTypes, Elements, ElementTypes } from '../../../../../db/platform/collections';
import { connectedAnnotationIdentity, connectedAnnotationVisible, encodeConnectedAnnotationValue }
  from '../shared/connectedAnnotation_OWLGrEd.js';
import { emptyConfiguredAxiomRow, readConfiguredAxiomRow, readExistingDiagram } from './readExistingDiagram_OWLGrEd.js';
import { classKeyIdentity, decodeClassKeyCell } from '../shared/classKeys_OWLGrEd.js';
import { decodePropertyChainCell, propertyChainIdentity } from '../shared/propertyChains_OWLGrEd.js';
import { boxDeletionTextMatcher, maximalNamedPairCliques, savedAnonymousSubclassAnnotationOwner, savedAnonymousSubclassLine,
  savedNamedSubclassLine, savedNamedInstanceOfLine, savedMixedNamedClassAssertion, savedNamedClassNameAssertion,
  savedAnonymousClassNameAssertion, savedAnonymousInstanceOfLine, matchReviewedClassAxiom, savedPropertyGroupRows,
  individualFactReviewVisible, savedIndividualFactReview, reviewedAnnotationVisible, savedReviewedAnnotation, savedAnnotationList } from './syncOntology_OWLGrEd.js';
import { Dialog } from '../../../../../platform/client/js/interpretator/Dialog';
import { computeOrthogonalLinePointsFromBoxes }
  from '../../../../../platform/client/js/editor/ajooEditor/ajoo/Elements/Lines/draw_new_line.js';

export const SYNC_RENDER_PHASES = Object.freeze([
  'prepareNamespaces',
  'createBoxes',
  'positionNewBoxes',
  'updateCompartments',
  'createOrUpdateRelationships',
  'removeRelationships',
  'removeBoxes'
]);

// These are CURRENT visualizeOntology() representation rules, not a claim
// that an ontology bucket is always represented by a dedicated box.
const ENTITY_ROUTES = Object.freeze({
  classes:              { elementType: 'Class',              route: 'box' },
  individuals:          { elementType: 'Object',             route: 'box' },
  annotationProperties: { elementType: 'AnnotationProperty', route: 'box' },
  dataTypes:            { elementType: 'DataType',           route: 'box' },
  objectProperties:     { elementType: 'Association',       route: 'relationship' },
  dataProperties:       { elementType: null,                route: 'embedded' }
});

const CLASS_RELATION_FIELDS = new Set([
  'superClasses', 'equivalentClasses', 'disjointWith', 'complementOf',
  'restrictions'
]);
const INDIVIDUAL_RELATION_FIELDS = new Set(['types', 'objFacts']);
const PROPERTY_RELATION_FIELDS = new Set([
  'domain', 'range', 'inverseOf', 'superProperties',
  'equivalentProperties', 'disjointProperties', 'propertyChains'
]);

const isObject = value => value !== null && typeof value === 'object' &&
  !Array.isArray(value);
const asObject = value => isObject(value) ? value : {};
const asArray = value => Array.isArray(value) ? value : [];
const own = (object, field) => Object.prototype.hasOwnProperty.call(object, field);

/** Same key encoding as readExistingDiagram_OWLGrEd_semantic_keys.js. */
export function graphicalSemanticKey(type, ...identity) {
  return JSON.stringify(['OWLGrEd', 1, type, ...identity]);
}

/**
 * Graphical ID registry. Does NOT fetch diagram data during construction.
 * The underlying _graphics indexes belong to the read snapshot: do not edit.
 */
export class SyncGraphRegistry {
  constructor(graphics = {}) {
    const source = asObject(graphics);
    this.semanticIndex = asObject(source.semanticIndex);
    this.elementIdsBySemanticKey = asObject(source.elementIdsBySemanticKey);
    this.diagramElements = asObject(source.diagramElements);
    this.compartmentIndex = asObject(source.compartmentIndex);
    this.created = new Map(); // Filled by supported creation handlers.
    this.createdGraphics = new Map(); // Positions and endpoints of elements created in this run.
    this.wrappers = new Map();
    this.deletedCompartmentIds = new Set(); // Prevent double deletes within one execution.
    this.deletedLineIds = new Set(); // Never remove the same line twice in this execution.
    this.forksBySuperclass = new Map(); // Stable IDs; changing children must not change identity.
    this.createdAssociations = new Map(); // Ordered property IRI + domain/range triples.
    this.mutatedAssociations = new Map(); // In-place inverse-role additions/removals this run.
    this.newLayoutElements = new Map(); // Element wrappers created by this sync, keyed by ID.
    this.addedAnonymousAssertions = new Map();
    this.serverLayoutElementIds = new Set(); // Graphics created or rerouted by sync RPCs.
    this.insertedAxiomAnnotationRows = new Map();
    this.insertedPropertyConnectors = new Map();
  }

  /** A candidate key can be ambiguous even when it looks semantically valid. */
  findByKey(key) {
    const candidates = asArray(this.elementIdsBySemanticKey[key]);
    if (candidates.length > 1) {
      return { status: 'ambiguous', semanticKey: key, elementIds: [...candidates] };
    }
    const id = this.created.get(key) ?? this.semanticIndex[key];
    if (!id) return { status: 'missing', semanticKey: key, elementId: null };
    const graphic = this.createdGraphics.get(key) ?? this.diagramElements[id] ?? null;
    if (graphic?.semanticKeyStatus && graphic.semanticKeyStatus !== 'unique') {
      return { status: 'unresolved', semanticKey: key, elementId: id };
    }
    return { status: 'unique', semanticKey: key, elementId: id, graphic };
  }

  /**
   * Resolve an existing named entity. Association lines can represent two
   * inverse properties, so their key is NOT simply ['ObjectProperty', iri].
   * For those, use the _graphics array carried by the delta entity.
   */
  findEntity(bucket, iri, entity = null) {
    const route = ENTITY_ROUTES[bucket];
    if (!route) return { status: 'unsupported', bucket, iri };
    if (route.route === 'embedded') {
      return { status: 'embedded', bucket, iri, elementId: null };
    }
    if (route.route === 'box') {
      const result = this.findByKey(graphicalSemanticKey(
        route.elementType === 'Object' ? 'Individual' : route.elementType, iri
      ));
      if (result.status !== 'missing') return result;
    }
    const candidates = asArray(entity?._graphics)
      .filter(g => g && typeof g.elementId === 'string' && g.elementId);
    const ids = [...new Set(candidates.map(g => g.elementId))];
    if (ids.length > 1) {
      return { status: 'ambiguous', bucket, iri, elementIds: ids };
    }
    if (ids.length === 1) {
      const id = ids[0];
      const graphic = this.diagramElements[id] || candidates[0];
      if (graphic.semanticKeyStatus && graphic.semanticKeyStatus !== 'unique') {
        return { status: 'unresolved', bucket, iri, elementId: id };
      }
      if (route.route === 'box' && graphic.elementTypeName &&
          graphic.elementTypeName !== route.elementType) {
        return { status: 'unresolved', bucket, iri, elementId: id,
          reason: `Expected ${route.elementType}, found ${graphic.elementTypeName}` };
      }
      return { status: 'unique', bucket, iri, elementId: id, graphic };
    }
    return { status: 'missing', bucket, iri, elementId: null };
  }

  /** Returns original root compartment documents by ID, not just their text. */
  getCompartmentRows(elementId, name) {
    const index = asObject(this.compartmentIndex[elementId]);
    const byId = asObject(index.byId);
    return asArray(asObject(index.byName)[name]).map(id => byId[id])
      .filter(Boolean);
  }

  /** An embedded subcompartment is addressed by its root ID + path. */
  getNestedCompartmentAddresses(elementId, name) {
    return this.getCompartmentRows(elementId, name).flatMap(row =>
      asArray(row.nested).map(nested => ({
        compartmentId: row.compartmentId,
        path: nested.path,
        input: nested.input,
        value: nested.value
      }))
    );
  }

  /** Read-only wrapper lookup, for future actual rendering handlers. */
  async loadExistingElement(elementId) {
    if (!elementId || !this.diagramElements[elementId]) {
      throw new Error(`Existing element not found in diagram snapshot: ${elementId}`);
    }
    if (!this.wrappers.has(elementId)) {
      const wrapper = await Create_OWLGrEd_Element(elementId);
      if (!wrapper) throw new Error(`Existing element missing in Meteor: ${elementId}`);
      this.wrappers.set(elementId, wrapper);
    }
    return this.wrappers.get(elementId);
  }

  registerCreated(type, iri, elementId, graphic = null) {
    if (!elementId) throw new TypeError('registerCreated needs an element ID');
    const key = graphicalSemanticKey(type, iri);
    if (this.findByKey(key).status !== 'missing') {
      throw new Error(`Graphical identity already exists: ${key}`);
    }
    this.created.set(key, elementId);
    if (graphic) this.createdGraphics.set(key, {...graphic,elementId});
  }
}

/**
 * Track every graphical insertion, including group boxes and connectors
 * without individual semantic keys. Layout waits for these IDs to be visible.
 */
async function createTrackedSyncElement(registry, location, type, isLine, source, target) {
  const element = await Create_New_OWLGrEd_Element(location, type, isLine, source, target);
  const id = typeof element?._id === 'function' ? element._id() : element?.obj?._id;
  if (id) registry.newLayoutElements.set(String(id), element);
  return element;
}

function syncLayoutChanges(registry, removedBoxDependencyIds) {
  const removed = new Set([...removedBoxDependencyIds, ...registry.deletedLineIds]);
  const required = [...registry.newLayoutElements.keys(), ...registry.serverLayoutElementIds]
    .filter(id => !removed.has(id));
  // Some handlers also track rollback of their own temporary insertions.
  const removedExisting = removedBoxDependencyIds.size > 0 ||
    [...registry.deletedLineIds].some(id => registry.diagramElements[id]);
  return {removed, required, changed: required.length > 0 || removedExisting};
}

/** Read all rendered boxes and lines, filtering out any confirmed deletions. */
export function collectSyncLayoutElements(registry, editor, removedBoxDependencyIds = new Set(), liveElements = []) {
  const {removed, required} = syncLayoutChanges(registry, removedBoxDependencyIds);
  const missing = new Set(required);
  for (const element of liveElements) {
    if ((element.type === 'Box' || element.type === 'Line') && element.isInVisible !== true && !removed.has(element._id))
      missing.add(element._id);
  }
  const result = {boxes: [], lines: [], boxIds: [], lineIds: [], missingIds: []};
  const elements = editor.getElements();
  const entries = elements instanceof Map ? elements : Object.entries(elements ?? {});
  for (const [id, element] of entries) {
    if (removed.has(id)) continue;
    if (element?.type === 'Box') {
      result.boxes.push(element);
      result.boxIds.push(id);
    } else if (element?.type === 'Line') {
      result.lines.push(element);
      result.lineIds.push(id);
    } else {
      continue;
    }
    missing.delete(id);
  }
  result.missingIds = [...missing];
  return result;
}

/** Run layout once after a successful sync that changed the diagram graph. */
export async function executeSyncComputeLayout(registry, layoutOptions, removedBoxDependencyIds = new Set(), context) {
  const empty = {boxIds:[],lineIds:[]};
  if (!layoutOptions || layoutOptions.enabled === false)
    return {status:'not-requested',...empty};
  if (!syncLayoutChanges(registry, removedBoxDependencyIds).changed)
    return {status:'skipped',reason:'No boxes or lines were added, removed, or rerouted',...empty};
  const {editor,execute} = layoutOptions;
  if (typeof editor?.getElements !== 'function' || typeof execute !== 'function')
    return {status:'deferred',reason:'The active editor or ComputeLayout executor is unavailable',...empty};
  const diagramChanged = () => context && !activeBoxDeletionContext(context);
  const inactive = {status:'deferred',reason:'The active diagram, project or version changed',...empty};
  // Server-confirmed elements may arrive in the editor after the method returns.
  // Wait briefly for the current graph rather than laying out only part of it.
  const wait = layoutOptions.waitForEditor ?? (typeof window !== 'undefined'
    ? () => new Promise(resolve => window.setTimeout(resolve, 25)) : null);
  const deadline = Date.now() + 1000;
  let parts;
  try {
    do {
      if (diagramChanged()) return inactive;
      const live = context ? await Elements.find({diagramId:context.diagramId}).fetchAsync() : [];
      if (diagramChanged()) return inactive;
      parts = collectSyncLayoutElements(registry, editor, removedBoxDependencyIds, live);
      if (!parts.missingIds.length || !wait || Date.now() >= deadline) break;
      await wait();
    } while (true);
  } catch (error) {
    return {status:'deferred',reason:`Unable to read current editor elements: ${error.message}`,...empty};
  }
  const {boxIds,lineIds,missingIds,boxes,lines} = parts;
  if (missingIds.length)
    return {status:'deferred',reason:'The complete diagram is not yet available in the editor',boxIds,lineIds,missingIds};
  if (diagramChanged()) return inactive;
  const x=Number.isFinite(layoutOptions.x)?layoutOptions.x:200;
  const y=Number.isFinite(layoutOptions.y)?layoutOptions.y:200;
  try {
    // To restore incremental layout, replace the ComputeLayout call below with:
    // const created = [...registry.newLayoutElements.entries()]
    //   .filter(([id]) => boxIds.includes(id) || lineIds.includes(id)).map(([, element]) => element);
    // const newBoxes = created.filter(element => element.obj.type === 'Box');
    // const newLines = created.filter(element => element.obj.type === 'Line');
    // const accepted = await layoutOptions.execute('ComputeIncrementalLayout', [
    //   null, newBoxes, newLines, Session.get('activeDiagram')
    // ]);
    const accepted = await execute('ComputeLayout',[x,y,boxes,lines]);
    if (accepted === false) return {status:'failed',reason:'ComputeLayout explicitly rejected the request',boxIds,lineIds};
    return {status:'submitted',boxIds,lineIds,origin:[x,y]};
  } catch (error) {
    return {status:'failed',reason:`ComputeLayout failed: ${error.message}`,boxIds,lineIds};
  }
}

export function validateSyncRenderInput(deltaOntology, importSettings = {}) {
  const errors = [];
  if (!isObject(deltaOntology)) errors.push('Delta ontology must be an object.');
  const delta = asObject(deltaOntology);
  const root = asObject(delta._sync);
  if (root.mode !== 'delta') errors.push('Expected a change-only ontology (_sync.mode = delta).');
  if (root.stage !== 'reviewed' || root.approved !== true) {
    errors.push('Only reviewSyncChanges() output may enter the renderer.');
  }
  if (!isObject(delta._graphics)) errors.push('Missing root _graphics lookup.');
  for (const name of ['semanticIndex', 'diagramElements', 'compartmentIndex']) {
    if (!isObject(asObject(delta._graphics)[name])) errors.push(`Missing _graphics.${name}.`);
  }
  if (!isObject(importSettings)) errors.push('importSettings must be an object.');
  for (const [bucket, entries] of Object.entries(ENTITY_ROUTES)) {
    void entries;
    if (!isObject(delta[bucket])) {
      errors.push(`Missing entity collection ${bucket}.`);
      continue;
    }
    for (const [iri, entity] of Object.entries(delta[bucket])) {
      if (!isObject(entity) || !isObject(entity._sync) ||
          !['add', 'update', 'delete'].includes(entity._sync.action)) {
        errors.push(`Unsupported _sync action for ${bucket}[${iri}].`);
      } else if (entity.iri && entity.iri !== iri) {
        errors.push(`IRI mismatch in ${bucket}[${iri}].`);
      }
    }
  }
  return { valid: errors.length === 0, errors, reviewApproved: root.approved === true,
    // Approval is not blanket graphical write safety: supported writes are limited.
    readyForWrites: false };
}

function phaseForEntity(bucket, action) {
  const route = ENTITY_ROUTES[bucket]?.route;
  if (route === 'box') return action === 'add' ? 'createBoxes' :
    action === 'delete' ? 'removeBoxes' : 'updateCompartments';
  if (action === 'delete') return 'removeRelationships';
  return route === 'relationship' ? 'createOrUpdateRelationships' : 'updateCompartments';
}

function phaseForField(bucket, field, operation) {
  if (bucket==='objectProperties' &&
      (field==='associationCharacteristic' || field==='associationPropertyRelation' ||
       field==='associationAnnotation' || field==='associationPropertyChain'))
    return 'updateCompartments';
  if (bucket==='objectProperties' && field==='associationMultiplicity')
    return 'updateCompartments'; // Update existing ends before adding NameInv roles.
  const relation = (bucket === 'classes' && CLASS_RELATION_FIELDS.has(field)) ||
    (bucket === 'individuals' && INDIVIDUAL_RELATION_FIELDS.has(field)) ||
    (bucket === 'objectProperties' && PROPERTY_RELATION_FIELDS.has(field));
  if (relation) return operation === 'remove' ?
    'removeRelationships' : 'createOrUpdateRelationships';
  return phaseForEntity(bucket, 'update') === 'createOrUpdateRelationships' ?
    'createOrUpdateRelationships' : 'updateCompartments';
}

function makeTask(phase, props, registry, entity) {
  const task = {
    phase, ...props,
    // This is a planning record, not permission to write.
    state: 'pending-implementation'
  };
  if (props.bucket && props.iri && !(props.kind === 'entity' && props.action === 'add')) {
    const match = registry.findEntity(props.bucket, props.iri, entity);
    task.target = { status: match.status, elementId: match.elementId ?? null,
      semanticKey: match.semanticKey ?? null };
    if (match.reason) task.target.reason = match.reason;
  }
  return task;
}

/** Flatten only the nested characteristic map; other objects stay intact. */
function flattenedSetOperations(set) {
  const result = [];
  for (const [field, value] of Object.entries(asObject(set))) {
    if (field === 'characteristics' && isObject(value)) {
      for (const [characteristic, setting] of Object.entries(value)) {
        result.push({ field: `characteristics.${characteristic}`, value: setting });
      }
    } else if (field === 'attributes' && Array.isArray(value)) {
      for (const attribute of value) result.push({field, value:attribute});
    } else {
      result.push({ field, value });
    }
  }
  return result;
}

/**
 * Build an ordered, read-only checklist of future rendering operations.
 * This DOES NOT replicate the full current visualizeOntology() import rules.
 * Those rules will be extracted into handlers as we implement each type.
 */
export function buildSyncRenderPlan(deltaOntology, importSettings = {}) {
  const validation = validateSyncRenderInput(deltaOntology, importSettings);
  if (!validation.valid) {
    const error = new Error(`Invalid reviewed delta:\n- ${validation.errors.join('\n- ')}`);
    error.code = 'INVALID_SYNC_RENDER_INPUT';
    throw error;
  }
  const delta = deltaOntology;
  const registry = new SyncGraphRegistry(delta._graphics);
  const tasks = [];
  const warnings = [];
  const root = delta._sync;

  // Commit namespace additions before formatting any OWL names.
  // Namespace removals and ontology-level metadata remain deferred.
  if (Object.keys(asObject(root.prefixes?.add)).length ||
      asArray(root.prefixes?.remove).length ||
      Object.keys(asObject(root.prefixes?.set)).length) {
    const target = registry.findByKey(graphicalSemanticKey('Namespaces'));
    tasks.push({ phase: 'prepareNamespaces', kind: 'namespaces',
      action: 'update', changes: root.prefixes,
      target: { status: target.status, elementId: target.elementId ?? null },
      state: 'pending-implementation' });
  }
  const {annotations: ontologyAnnotations, ...metadata} = asObject(root.ontology);
  if (Object.values(metadata).some(value => isObject(value) ? Object.keys(value).length :
      Array.isArray(value) ? value.length : !!value)) {
    warnings.push('Ontology-level annotation/metadata rendering is not implemented.');
  }

  const associationAdds = asArray(root.relationships?.objectProperties?.associationLinks?.add);
  for (const bucket of Object.keys(ENTITY_ROUTES)) {
    for (const [iri, entity] of Object.entries(delta[bucket])) {
      const { action } = entity._sync;
      if (action === 'add' || action === 'delete') {
        // An approved named Association provides the graphical route for this
        // property addition and reports any problem creating the line.
        if (action === 'add' && bucket === 'objectProperties' && associationsVisible(importSettings) &&
            associationAdds.some(appearance => appearance.propertyIri === iri &&
              asArray(entity.domain).length === 1 && entity.domain[0] === appearance.domainIri &&
              asArray(entity.range).length === 1 && entity.range[0] === appearance.rangeIri)) continue;
        if (action==='add' && bucket==='objectProperties' && classAttributeVisible(importSettings,'object')) {
          const [domain] = asArray(entity.domain);
          if (asArray(entity.domain).length===1 && asArray(entity.range).length===1 &&
              asArray(delta.classes[domain]?._sync?.add?.attributes)
                .some(attribute=>attribute.kind==='object' && attribute.iri===iri)) continue;
        }
        // A simple data-property declaration is represented by its approved
        // Class Attribute. The Attribute task reports whether the row was written.
        if (action === 'add' && bucket === 'dataProperties') {
          const [domain] = asArray(entity.domain);
          const [range] = asArray(entity.range);
          if (asArray(entity.domain).length === 1 && asArray(entity.range).length === 1 &&
              typeof range === 'string' && range && !range.startsWith('_:') &&
              !entity.rangeExpression && !entity.rangeExpressionIssue && !asArray(entity.Qualifiers).length &&
              asArray(delta.classes[domain]?._sync?.add?.attributes).some(attribute =>
                attribute.kind === 'data' && attribute.iri === iri)) continue;
        }
        const boxDeletion = asArray(root.boxDeletions).find(unit => unit.bucket === bucket && unit.iri === iri);
        if (boxDeletion) {
          const match = registry.findByKey(boxDeletion.box.graphic.semanticKey);
          tasks.push({phase: 'removeBoxes', kind: 'entity', bucket, iri, action, entity,
            boxDeletion, target: {status: match.status, elementId: match.elementId ?? null}});
        } else {
          tasks.push(makeTask(phaseForEntity(bucket, action), {kind: 'entity', bucket, iri, action, entity},
            registry, entity));
        }
        // A newly added Class has a complete superclass array, not separate
        // _sync.add.superClasses operations. Queue its lines AFTER all Class
        // boxes have been created, including a newly added superclass box.
        if (action === 'add' && bucket === 'classes' &&
            graphicalSuperClassesVisible(importSettings)) {
          for (const superclassIri of asArray(entity.superClasses)) {
            tasks.push({phase:'createOrUpdateRelationships',kind:'new-class-superclass',
              bucket:'classes',iri,field:'superClasses',action:'add',
              value:superclassIri,state:'pending-implementation'});
          }
        }
        // Newly created Objects also carry complete object-property assertions.
        // Field tasks exist only for updates to previously existing individuals.
        if (action==='add' && bucket==='individuals' &&
            linkObjectGraphicsVisible(importSettings)) {
          for (const fact of asArray(entity.objFacts)) {
            if (!linkObjectFactValid(fact)) continue;
            tasks.push({phase:'createOrUpdateRelationships',kind:'new-individual-linkobject',
              bucket:'individuals',iri,field:'objFacts',action:'add',value:fact,
              state:'pending-implementation'});
          }
        }
        // Newly created Objects have complete type arrays, not individual
        // field operations. Queue their InstanceOf edges after box creation.
        if (action==='add' && bucket==='individuals' &&
            instanceOfGraphicsVisible(importSettings)) {
          for (const classIri of asArray(entity.types)) {
            tasks.push({phase:'createOrUpdateRelationships',kind:'new-individual-instanceof',
              bucket:'individuals',iri,field:'types',action:'add',value:classIri,
              state:'pending-implementation'});
          }
        }
        continue;
      }
      // Updates are split by FIELD. This is the reason the delta carries
      // only _sync.add/remove/set and no unchanged arrays or compartments.
      for (const operation of ['add', 'remove']) {
        for (const [field, values] of Object.entries(asObject(entity._sync[operation]))) {
          for (const value of asArray(values)) {
            tasks.push(makeTask(phaseForField(bucket, field, operation), {
              kind: 'field', bucket, iri, action: operation, field, value,
              ...(bucket==='individuals' && field==='types' ? {desiredTypes:entity._sync.desiredTypes} : {})
            }, registry, entity));
          }
        }
      }
      for (const { field, value } of flattenedSetOperations(entity._sync.set)) {
        tasks.push(makeTask(phaseForField(bucket, field, 'set'), {
          kind: 'field', bucket, iri, action: 'set', field, value
        }, registry, entity));
      }
    }
  }

  // Apply expression rows before other edits to the same Class compartments.
  const expressionTasks = asArray(root.classExpressionRows)
    .filter(op=>op?.iri && Object.hasOwn(CLASS_EXPRESSION_COMPARTMENTS,op.field) &&
      ['add','update','remove'].includes(op.action) && typeof op.value?.text==='string')
    .map(op=>({...op,phase:'updateCompartments',kind:'class-expression-row',bucket:'classes',
      state:classExpressionVisible(op,importSettings) ? 'class-expression-text-supported' : 'class-expression-hidden'}));
  tasks.unshift(...expressionTasks);

  // ObjectList rows are independent of Class _sync.add, including newly
  // created Classes; their graphical parent is a distinct ObjectList box.
  for (const op of asArray(root.objectListRows)) {
    if (!op?.classIri || !['add','remove','update'].includes(op.action)) continue;
    tasks.push({phase:'updateCompartments',kind:'object-list-row',bucket:'classes',
      iri:op.classIri,field:'objectListRow',action:op.action,
      value:op.newValue || op.oldValue,oldValue:op.oldValue||null,
      state:'pending-implementation'});
  }

  // Restriction lines are root-level operations: newly added Class entities
  // have complete records, so their lines cannot be lost in a Class _sync.add.
  for (const operation of asArray(root.restrictionLines)) {
    if (!['add','remove','update'].includes(operation?.action)) continue;
    const value=operation.newValue || operation.value;
    const previous=operation.oldValue || (operation.action==='remove' ? operation.value : null);
    tasks.push({phase:operation.action==='remove' ? 'removeRelationships' :
      operation.action==='update' ? 'updateCompartments' : 'createOrUpdateRelationships',
      kind:'restriction-line',bucket:'classes',iri:value?.subjectIri || previous?.subjectIri,
      field:'restrictionLine',action:operation.action,value,oldValue:previous,
      state:'pending-implementation'});
  }

  for (const operation of [...asArray(root.anonymousSubclassLines),...asArray(root.reviewedNamedGeneralizations),
      ...asArray(root.anonymousInstanceOfLines),...asArray(root.reviewedInstanceOfLines)]) {
    const {action,value,reviewedLineId} = operation;
    tasks.push({phase:action==='remove' ? 'removeRelationships' : 'createOrUpdateRelationships',
      kind:'verified-direct-line',bucket:value.individualIri?'individuals':'classes',
      iri:value.individualIri ?? value.subclassIri ?? value.superclassIri,
      field:value.individualIri ? (value.expression?'anonymousInstanceOfLine':'types') :
        value.subclassIri?'superClasses':'anonymousSubclassLine',
      action,value,reviewedLineId});
  }
  for (const value of asArray(root.reviewedClassAxioms)) {
    tasks.push({phase:'removeRelationships',kind:'reviewed-class-axiom',bucket:'classes',
      iri:value.iri,field:value.field,action:'remove',value});
  }
  for (const value of asArray(root.reviewedClassNameRows)) {
    tasks.push({phase:'updateCompartments',kind:'reviewed-class-name',bucket:'individuals',
      iri:value.individualIri,field:value.expression?'classNameExpression':'types',action:value.replacement?'set':'remove',value});
  }

  // Symmetric links and n-ary groups are emitted once at the delta root.
  for (const [bucket, fields] of Object.entries(asObject(root.relationships))) {
    for (const [field, diff] of Object.entries(asObject(fields))) {
      for (const action of ['add', 'remove']) {
        for (const value of asArray(diff?.[action])) {
          tasks.push({ phase: action === 'remove' ? 'removeRelationships' :
            'createOrUpdateRelationships', kind: 'relationship', bucket,
            field, action, value, state: 'pending-implementation' });
        }
      }
    }
  }
  for (const operation of asArray(root.forkDefinitions)) {
    tasks.push({...operation,field:'forkDefinition',kind:'fork-definition',
      phase:'createOrUpdateRelationships',state:'fork-definition-supported'});
  }
  const reviewedLinks = new Map();
  for (const fact of asArray(root.reviewedIndividualFacts)) {
    if (fact.lineId) {
      if (!reviewedLinks.has(fact.lineId)) reviewedLinks.set(fact.lineId,[]);
      reviewedLinks.get(fact.lineId).push(fact);
    } else tasks.push({phase:'removeRelationships',kind:'reviewed-individual-fact',value:[fact]});
  }
  for (const value of reviewedLinks.values())
    tasks.push({phase:'removeRelationships',kind:'reviewed-individual-fact',value});
  for (const operation of asArray(root.reviewedPropertyGroups)) {
    tasks.push({...operation,phase:'removeRelationships',kind:'reviewed-property-group',action:'remove'});
  }
  for (const operation of asArray(root.reviewedGroups)) {
    tasks.push({...operation,phase:'removeRelationships',kind:'group',action:'remove',state:'named-group-supported'});
  }
  for (const [field, diff] of Object.entries(asObject(root.groups))) {
    for (const action of ['add', 'remove']) {
      for (const value of asArray(diff?.[action])) {
        const group = {phase:action==='remove' ? 'removeRelationships' : 'createOrUpdateRelationships',
          kind:'group',field,action,value};
        tasks.push({...group,state:isNamedGroupTask(group) ? 'named-group-supported' : 'pending-implementation'});
      }
    }
  }
  if (asArray(root.unassigned).length) {
    warnings.push(`${root.unassigned.length} approved changes have no graphical route.`);
  }

  for (const [field, operations] of [['ontologyAnnotation', ontologyAnnotations],
      ['axiomAnnotation', root.axiomAnnotations], ['connectedAnnotation', root.connectedAnnotations]]) {
    for (const operation of asArray(operations)) {
      tasks.push({...operation, phase:'removeBoxes', kind:'annotation-sync', field,
        state:'annotation-owner-checked-on-execution'});
    }
  }

  for (const operation of asArray(root.reviewedAnnotations)) {
    tasks.push({...operation,phase:'removeBoxes',kind:'reviewed-annotation',state:'annotation-owner-checked-on-execution'});
  }
  for (const operation of asArray(root.reviewedProperties)) {
    tasks.push({...operation,phase:'removeRelationships',kind:'reviewed-property',state:'property-owner-checked-on-execution',
      field:'propertyReview',reviewedKind:operation.kind});
  }
  for (const operation of asArray(root.propertyBoxes)) {
    tasks.push({...operation,action:'update',kind:'existing-property',
      phase:operation.field==='propertyMigration' ? 'removeBoxes' : 'createOrUpdateRelationships',
      state:'property-owner-checked-on-execution'});
  }

  const deletionTasks = tasks.filter(task => task.boxDeletion &&
    canRemoveSyncBox(task, importSettings, root.syncParameters));
  // An exact direct line owned by a box deletion unit is applied there.
  // Planner guards exclude surviving textual duplicates and replacements.
  const ownedRelationships = deletionTasks.flatMap(task =>
    asArray(task.boxDeletion.links).map(link => link.relationship).filter(Boolean));
  const orderedTasks = SYNC_RENDER_PHASES.flatMap(phase => tasks.filter(task =>
    task.phase === phase && !(task.action === 'remove' && ownedRelationships.some(relation =>
      task.bucket === relation.bucket && task.iri === relation.iri &&
      task.field === relation.field && task.value === relation.value))));
  for (const task of orderedTasks) {
    if (task.kind === 'namespaces' && task.target.status === 'unique' &&
        Object.keys(asObject(task.changes.add)).length) {
      task.state = 'namespace-add-supported';
    } else if (task.boxDeletion) {
      task.state = canRemoveSyncBox(task, importSettings, root.syncParameters)
        ? 'box-deletion-supported' : 'box-deletion-deferred';
    } else if (isAssociationNameTask(task)) {
      task.state = associationsVisible(importSettings) ? 'association-name-supported' : 'association-hidden';
    } else if (isAssociationMultiplicityTask(task)) {
      task.state = associationsVisible(importSettings) ? 'association-multiplicity-supported' : 'association-hidden';
    } else if (isAssociationCharacteristicTask(task)) {
      task.state = associationsVisible(importSettings) &&
        associationCharacteristicVisible(task.value?.characteristic,importSettings)
        ? 'association-characteristic-supported' : 'association-hidden';
    } else if (isAssociationPropertyRelationTask(task)) {
      task.state = associationsVisible(importSettings) &&
        associationPropertyRelationVisible(task.value?.relationField,importSettings)
        ? 'association-property-row-supported' : 'association-hidden';
    } else if (isAssociationPropertyChainTask(task)) {
      task.state = (task.value.ownerRole==='ObjectProperty' || associationsVisible(importSettings)) &&
        associationPropertyChainsVisible(importSettings)
        ? 'association-chain-supported' : 'association-hidden';
    } else if (isAssociationAnnotationTask(task)) {
      task.state = associationsVisible(importSettings) &&
        associationAnnotationsVisible(importSettings)
        ? 'association-annotation-supported' : 'association-hidden';
    } else if (isClassGraphTask(task)) {
      task.state = classGraphVisible(task.field,importSettings) ?
        'class-relation-graph-supported' : 'class-relation-graph-hidden';
    } else if (isLinkObjectTask(task)) {
      task.state = linkObjectFactVisible(task.value,importSettings)
        ? 'linkobject-line-supported' : 'linkobject-line-hidden';
    } else if (isInstanceOfTask(task)) {
      task.state = instanceOfGraphicsVisible(importSettings)
        ? 'instanceof-line-supported' : 'instanceof-line-hidden';
    } else if (isIndividualGraphTask(task)) {
      task.state = individualGraphVisible(task.field,importSettings) ?
        'individual-relation-graph-supported' : 'individual-relation-graph-hidden';
    } else if (isIndividualTextRelationTask(task)) {
      task.state = individualTextRelationVisible(task.field,importSettings)
        ? 'individual-text-relationship-supported' : 'individual-text-relationship-hidden';
    } else if (isObjectListTask(task)) {
      task.state = objectListVisible(importSettings) ? 'object-list-supported' : 'object-list-hidden';
    } else if (isIndividualClassNameTask(task)) {
      task.state = individualTextClassVisible(importSettings)
        ? 'individual-object-supported' : 'individual-object-deferred';
    } else if (isIndividualBoxTask(task)) {
      task.state = individualBoxesVisible(importSettings) && task.action!=='delete'
        ? 'individual-object-supported' : 'individual-object-deferred';
    } else if (isNamedBoxTask(task)) {
      task.state = !isBuiltInDatatypeBoxAddition(task) &&
        namedBoxVisible(task.bucket,importSettings) && task.action!=='delete'
        ? 'named-box-supported' : 'named-box-deferred';
    } else if (isRestrictionLineTask(task)) {
      task.state = restrictionLinesVisible(importSettings) ? 'restriction-line-supported' : 'restriction-line-hidden';
    } else if (isClassAddTask(task)) {
      task.state = classDisplayName(task, delta.prefixes) ? 'class-add-supported' : 'missing-class-name';
    } else if (isClassRowTask(task) && task.target?.status === 'unique') {
      task.state = 'class-row-supported';
    } else if (isGraphicalSuperclassTask(task) &&
               forkSuperClassesVisible(importSettings) &&
               (task.kind === 'new-class-superclass' || task.target?.status === 'unique')) {
      task.state = isTextSuperClassTask(task) && textSuperClassesVisible(importSettings)
        ? 'class-superclass-text-and-fork-supported' : 'class-superclass-fork-supported';
    } else if (isGraphicalSuperclassTask(task) &&
               directGeneralizationsVisible(importSettings) &&
               (task.kind === 'new-class-superclass' || task.target?.status === 'unique')) {
      task.state = isTextSuperClassTask(task) && textSuperClassesVisible(importSettings)
        ? 'class-superclass-text-and-graph-supported' : 'class-superclass-graph-supported';
    } else if (isTextSuperClassTask(task) && task.target?.status === 'unique' &&
               textSuperClassesVisible(importSettings)) {
      task.state = 'class-superclass-text-supported';
    } else if ((isClassAttributeTask(task) || isClassAttributeItemTask(task)) &&
               task.target?.status === 'unique' &&
               classAttributeVisible(importSettings,task.value?.kind)) {
      task.state = 'class-attribute-supported';
    }
  }
  // This is a preflight warning, not a silent arbitrary fallback.
  for (const task of orderedTasks) {
    if (task.target && task.target.status !== 'unique' &&
        task.target.status !== 'embedded' && task.action !== 'add') {
      warnings.push(`No safe graphical target for ${task.bucket || task.kind} ` +
        `${task.iri || ''} (${task.target.status}).`);
    }
  }
  return {
    mode: 'sync-render-preview',
    approved: true,
    readyForWrites: false,
    taskCount: orderedTasks.length,
    supportedBoxDeletionCount: orderedTasks.filter(task => task.state === 'box-deletion-supported').length,
    supportedNamedBoxCount: orderedTasks.filter(task=>task.state==='named-box-supported').length,
    supportedClassAddCount: orderedTasks.filter(task => task.state === 'class-add-supported').length,
    supportedClassRowCount: orderedTasks.filter(task => task.state === 'class-row-supported').length,
    supportedTextSuperclassCount: orderedTasks.filter(task =>
      task.state === 'class-superclass-text-supported' ||
      task.state === 'class-superclass-text-and-graph-supported' ||
      task.state === 'class-superclass-text-and-fork-supported').length,
    supportedForkSuperclassCount: orderedTasks.filter(task =>
      task.state === 'class-superclass-fork-supported' ||
      task.state === 'class-superclass-text-and-fork-supported').length,
    supportedDirectGeneralizationCount: orderedTasks.filter(task =>
      task.state === 'class-superclass-graph-supported' ||
      task.state === 'class-superclass-text-and-graph-supported').length,
    supportedClassAttributeCount: orderedTasks.filter(task => task.state === 'class-attribute-supported').length,
    supportedAssociationNameCount: orderedTasks.filter(task => task.state === 'association-name-supported').length,
    supportedAssociationMultiplicityCount: orderedTasks.filter(task => task.state === 'association-multiplicity-supported').length,
    supportedAssociationCharacteristicCount: orderedTasks.filter(task => task.state === 'association-characteristic-supported').length,
    supportedAssociationAnnotationCount: orderedTasks.filter(task => task.state === 'association-annotation-supported').length,
    supportedAssociationPropertyChainCount: orderedTasks.filter(task => task.state === 'association-chain-supported').length,
    supportedClassGraphRelationCount: orderedTasks.filter(task => task.state === 'class-relation-graph-supported').length,
    supportedIndividualGraphRelationCount: orderedTasks.filter(task => task.state==='individual-relation-graph-supported').length,
    supportedInstanceOfLineCount: orderedTasks.filter(task=>task.state==='instanceof-line-supported').length,
    supportedLinkObjectLineCount: orderedTasks.filter(task=>task.state==='linkobject-line-supported').length,
    supportedRestrictionLineCount: orderedTasks.filter(task => task.state === 'restriction-line-supported').length,
    supportedAssociationInverseCount: orderedTasks.filter(task =>
      task.state === 'association-name-supported' && task.value?.inversePartnerIri &&
      (importSettings.showObjectPropertiesMergeInverse ?? true) === true).length,
    pendingTaskCount: orderedTasks.filter(task =>
      task.state !== 'namespace-add-supported' && task.state !== 'box-deletion-supported' && task.state !== 'class-add-supported' && task.state !== 'class-row-supported' &&
        task.state !== 'instanceof-line-supported' &&
        task.state !== 'linkobject-line-supported' &&
      task.state !== 'named-box-supported' &&
      task.state !== 'individual-object-supported' &&
        task.state !== 'class-attribute-supported' &&
        task.state !== 'association-name-supported' &&
        task.state !== 'association-multiplicity-supported' &&
        task.state !== 'association-characteristic-supported' &&
        task.state !== 'association-annotation-supported' &&
        task.state !== 'association-chain-supported' &&
        task.state !== 'restriction-line-supported' &&
        task.state !== 'class-relation-graph-supported' &&
        task.state !== 'association-property-row-supported' &&
        task.state !== 'class-superclass-text-supported' &&
        task.state !== 'class-superclass-graph-supported' &&
        task.state !== 'class-superclass-text-and-graph-supported' &&
        task.state !== 'class-superclass-fork-supported' &&
        task.state !== 'class-superclass-text-and-fork-supported').length,
    phases: SYNC_RENDER_PHASES.map(phase => ({
      name: phase, count: orderedTasks.filter(task => task.phase === phase).length
    })),
    tasks: orderedTasks,
    warnings
  };
}

/** Recognize the new-Class creation task; row additions/removals are handled separately. */
function isRestrictionLineTask(task) {
  return task?.kind==='restriction-line' && task.bucket==='classes' &&
    task.field==='restrictionLine' && ['add','remove','update'].includes(task.action);
}
function restrictionLinesVisible(settings={}) {
  return (settings.showClasses ?? true)===true &&
    (settings.showPropertyRestrictions ?? true)===true &&
    (settings.showPropertyRestrictionsGraphically ?? true)===true;
}
function isAssociationAnnotationTask(task) {
  return task?.kind==='field' && task.bucket==='objectProperties' &&
    task.field==='associationAnnotation' &&
    (task.action==='add' || task.action==='remove');
}
function isAssociationPropertyChainTask(task) {
  return task?.kind==='field' && task.bucket==='objectProperties' &&
    task.field==='associationPropertyChain' &&
    (task.action==='add' || task.action==='remove');
}
function associationPropertyChainsVisible(settings={}) {
  return settings.showObjectProperties!==false && settings.showObjectPropertiesPropertyChains!==false;
}
function associationAnnotationsVisible(settings={}) {
  return (settings.showObjectPropertyAnnotations ?? true)===true;
}

function isAssociationMultiplicityTask(task) {
  return task?.kind === 'field' && task.bucket === 'objectProperties' &&
    task.field === 'associationMultiplicity' &&
    (task.action === 'set' || task.action === 'remove');
}

function isAssociationCharacteristicTask(task) {
  return task?.kind === 'field' && task.bucket === 'objectProperties' &&
    task.field === 'associationCharacteristic' &&
    (task.action === 'add' || task.action === 'remove');
}

/** Match exactly the original importer's flag names and import settings,
 * including its historical 'InverSefunctional' spelling. */
export const ASSOCIATION_CHARACTERISTIC_FIELDS = Object.freeze({
  FunctionalProperty: ['Functional','showObjectPropertiesIsFunctional'],
  InverseFunctionalProperty: ['InverseFunctional','showObjectPropertiesIsInverSefunctional'],
  TransitiveProperty: ['Transitive','showObjectPropertiesIsTransitive'],
  SymmetricProperty: ['Symmetric','showObjectPropertiesIsSymmetric'],
  AsymmetricProperty: ['Asymmetric','showObjectPropertiesIsAsymmetric'],
  ReflexiveProperty: ['Reflexive','showObjectPropertiesIsReflexive'],
  IrreflexiveProperty: ['Irreflexive','showObjectPropertiesIsIrreflexive']
});
// The checkbox input is 'true'/'false'; its graphical value is the
// OWLGrEd label including the compartment's configured {prefix}/{suffix}.
// Use the same labels on the primary and inverse Association ends.
export const ASSOCIATION_CHARACTERISTIC_DISPLAY_TOKENS = Object.freeze({
  FunctionalProperty: '{func}',
  InverseFunctionalProperty: '{invf}',
  TransitiveProperty: '{tran}',
  SymmetricProperty: '{sym}',
  AsymmetricProperty: '{asym}',
  ReflexiveProperty: '{refl}',
  IrreflexiveProperty: '{irefl}'
});
function associationCharacteristicWriteValues(characteristic,enabled) {
  // Retain empty input for cleared flags; other inverse-end safety checks
  // correctly regard an empty input as no remaining data.
  return enabled ? ['true',ASSOCIATION_CHARACTERISTIC_DISPLAY_TOKENS[characteristic]] : ['',''];
}
function associationCharacteristicVisible(characteristic,settings={}) {
  const spec=ASSOCIATION_CHARACTERISTIC_FIELDS[characteristic];
  return !!spec && (settings[spec[1]] ?? true) === true;
}

/** Each Association property relationship is a separate repeated root
 * compartment, NOT a JSON array. The inverse role uses the Inv-suffixed type.
 * These are the exact names used in the full OWLGrEd importer.
 */
export const ASSOCIATION_PROPERTY_RELATION_SPECS = Object.freeze({
  superProperties: Object.freeze({field:'SuperProperties',child:'SuperProperty',
    setting:'showObjectPropertiesSubObjectProperties'}),
  equivalentProperties: Object.freeze({field:'EquivalentProperties',child:'EquivalentProperty',
    setting:'showObjectPropertiesEquivalentObjectProperties'}),
  disjointProperties: Object.freeze({field:'DisjointProperties',child:'DisjointProperty',
    setting:'showObjectPropertiesDisjointObjectProperties'})
});
function associationPropertyRelationVisible(field,settings={}) {
  const spec=ASSOCIATION_PROPERTY_RELATION_SPECS[field];
  return !!spec && (settings[spec.setting] ?? true)===true;
}
function isAssociationPropertyRelationTask(task) {
  return task?.kind==='field' && task.bucket==='objectProperties' &&
    task.field==='associationPropertyRelation' &&
    (task.action==='add' || task.action==='remove');
}

function isAssociationNameTask(task) {
  return task?.kind === 'relationship' && task.bucket === 'objectProperties' &&
    task.field === 'associationLinks' &&
    (task.action === 'add' || task.action === 'remove');
}

function associationsVisible(settings = {}) {
  return (settings.showClasses ?? true) === true &&
    (settings.showObjectProperties ?? true) === true &&
    settings.showObjectPropertiesType_graph === true;
}

function isClassAddTask(task) {
  return task?.phase === 'createBoxes' && task.kind === 'entity' &&
    task.bucket === 'classes' && task.action === 'add';
}

/** The full importer sets both Name input and Name value to cls.prefixed. */
function classDisplayName(task, prefixes) {
  return syncDisplayName(task.entity?.prefixed, task.iri, prefixes);
}

// Defaults match the old full renderer's Class box size, but its original
// y += 20 arrangement overlaps boxes. Sync finds a free slot instead.
const CLASS_BOX_SIZE = Object.freeze({ width: 150, height: 150 });
const CLASS_BOX_GRID = Object.freeze({ x: 300, y: 300, gap: 30, columns: 5 });
// Prevent accidental repeated writes from the same reviewed delta object.
const executionAttempted = new WeakSet();

function validBoxRectangle(location) {
  return isObject(location) && ['x', 'y', 'width', 'height']
    .every(key => typeof location[key] === 'number' && Number.isFinite(location[key])) &&
    location.width > 0 && location.height > 0;
}

function collides(a, b, padding = 12) {
  return a.x < b.x + b.width + padding &&
    a.x + a.width + padding > b.x &&
    a.y < b.y + b.height + padding &&
    a.y + a.height + padding > b.y;
}

/**
 * Return a deterministic, unoccupied location for a new Class box.
 * Read old boxes from the reviewed delta's root _graphics; account for any
 * boxes created earlier in this same execution. Existing boxes never move.
 */
export function findFreeClassLocation(registry, newlyPlaced = [], options = {}) {
  const grid = { ...CLASS_BOX_GRID, ...asObject(options) };
  const occupied = [
    ...Object.values(registry.diagramElements)
      .filter(element => element?.type === 'Box' && validBoxRectangle(element.location))
      .map(element => element.location),
    ...newlyPlaced.filter(validBoxRectangle)
  ];
  const columns = Number.isInteger(grid.columns) && grid.columns > 0 ? grid.columns : 5;
  const strideX = CLASS_BOX_SIZE.width + grid.gap;
  const strideY = CLASS_BOX_SIZE.height + grid.gap;
  for (let i = 0; i < 10000; i++) {
    const location = {
      x: grid.x + (i % columns) * strideX,
      y: grid.y + Math.floor(i / columns) * strideY,
      ...CLASS_BOX_SIZE
    };
    if (!occupied.some(box => collides(box, location))) return location;
  }
  throw new Error('Unable to place a new Class box without overlapping existing boxes.');
}

/**
 * Graphical write: create ONE new Class and fill ONLY Name.
 * Deliberately uses the same OWLGrEd helper calls as the old full importer.
 * Any default compartments supplied automatically by the underlying element
 * factory are outside this helper's control; no other values are written here.
 */
export async function createClassNameOnly(task, registry, placed, options = {}) {
  if (!isClassAddTask(task)) throw new TypeError('Expected an approved Class add task.');
  const name = classDisplayName(task, options.prefixes);
  if (!name) return { status: 'skipped', reason: 'Class has no usable prefixed Name.' };
  if (options.placementPolicy === 'none') return {status:'skipped',
    reason:'newElementPlacement=none: automatic Class box placement is disabled.'};
  const key = graphicalSemanticKey('Class', task.iri);
  const found = registry.findByKey(key);
  if (found.status !== 'missing') {
    return { status: 'skipped', reason: `Class graphical key is ${found.status}; refusing duplicate creation.`,
      elementId: found.elementId ?? null };
  }
  const location = findFreeClassLocation(registry, placed, options.placement);
  const wrapper = await createTrackedSyncElement(registry, location, 'Class', false);
  const elementId = typeof wrapper?._id === 'function' ? wrapper._id() : wrapper?.obj?._id;
  if (!elementId || typeof wrapper?.setCompartmentValue !== 'function') {
    const error = new Error('Class box was created but no valid graphical wrapper/element ID returned.');
    error.elementId = elementId ?? null;
    throw error;
  }
  // The box has already been inserted. On failure we report its ID so that a
  // retry does not quietly assume the write was rolled back.
  let written;
  try {
    written = await wrapper.setCompartmentValue('Name', name, name);
  } catch (error) {
    error.elementId = elementId;
    throw error;
  }
  if (written === 0) {
    const error = new Error('Could not find Class.Name compartment type.');
    error.elementId = elementId;
    throw error;
  }
  registry.registerCreated('Class', task.iri, elementId, {type:'Box',elementTypeName:'Class',elementTypeId:wrapper.obj?.elementTypeId,location});
  registry.wrappers.set(elementId, wrapper);
  placed.push(location);
  return { status: 'created', elementId, iri: task.iri, name, location };
}

// ---------------------------------------------------------------------------
// Class.SuperClasses: named superclass relations as repeated TEXT compartments.
// Import display settings stay in this renderer; the synchronizer decides
// which relation changes are approved. Graphical lines/forks are separate.
// ---------------------------------------------------------------------------
const CLASS_EXPRESSION_COMPARTMENTS = Object.freeze({
  superClassExpressions: ['SuperClasses','SuperClass','HorizontalLine3','showSubclasses'],
  equivalentClassExpressions: ['EquivalentClasses','EquivalentClass','HorizontalLine2','showEquivalentClasses'],
  disjointClassExpressions: ['DisjointClasses','DisjointClass','HorizontalLine4','showDisjointClasses']
});

function classExpressionVisible(task, settings) {
  const [, , , family] = CLASS_EXPRESSION_COMPARTMENTS[task.field];
  if ((settings.showClasses ?? true)!==true ||
      ((task.value?.enumerationHasRestriction || task.value?.disjointUnionRestriction || task.value?.hasValueOrSelf || task.value?.inverseRestriction) &&
        settings.showPropertyRestrictions===false)) return false;
  if (task.value?.hasDataValue && settings.showDataProperties===false) return false;
  if (task.field==='superClassExpressions' && task.value?.dataRangeRestriction)
    return (settings.showDataProperties ?? true)===true && (settings.showPropertyRestrictions ?? true)===true;
  return (settings[family] ?? true)===true &&
    (task.field!=='superClassExpressions' || !task.value?.restrictionPropertyIri ||
      (settings.showPropertyRestrictions ?? true)===true);
}

async function liveExpressionRows(elementId, compartmentTypeId, root) {
  const cursor = Compartments.find({elementId,compartmentTypeId});
  const rows = typeof cursor?.fetchAsync==='function' ? await cursor.fetchAsync() : cursor?.fetch?.();
  return rows?.map(row=>storedRowSnapshot(row,root));
}

async function classExpressionNamespacesUnchanged(registry, added) {
  const match = registry.findByKey(graphicalSemanticKey('Namespaces'));
  if (match.status==='missing') return true;
  if (match.status!=='unique' || !match.graphic?.elementTypeId) return false;
  const owner = await Elements.findOneAsync({_id:match.elementId});
  if (owner?.elementTypeId!==match.graphic.elementTypeId || owner.type!=='Box' ||
      (owner.diagramId!=null && owner.diagramId!==Session.get('activeDiagram')) ||
      (owner.projectId!=null && owner.projectId!==Session.get('activeProject')) ||
      (owner.versionId!=null && owner.versionId!==Session.get('versionId'))) return false;
  return (await Promise.all([NAMESPACE_DECLARATIONS,NAMESPACE_DEFAULT].map(async root=>{
    const type = await CompartmentTypes.findOneAsync({name:root,elementTypeId:owner.elementTypeId});
    if (!type?._id) return false;
    const expected = [...registry.getCompartmentRows(match.elementId,root),
      ...added.filter(row=>row.name===root && row.elementId===match.elementId)];
    const live = await liveExpressionRows(match.elementId,type._id,root);
    return live && storedRowsMatch(expected,live);
  }))).every(Boolean);
}

// These token forms are accepted by the Class Manchester grammar. Keep
// ambiguous bare words and IRIs without a usable binding in full form.
function classExpressionDisplayText(text,prefixes,datatype=false,dataRestriction=false) {
  const localName = /^[A-Za-z0-9_\u0080-\u00D6\u00D8-\u00F6\u00F8-\u00FF][A-Za-z0-9_.\u0080-\u00D6\u00D8-\u00F6\u00F8-\u00FF-]*$/u;
  const prefixName = /^[A-Za-z\u0080-\u00D6\u00D8-\u00F6\u00F8-\u00FF](?:[A-Za-z0-9_\u0080-\u00D6\u00D8-\u00F6\u00F8-\u00FF-]|\.(?=[A-Za-z0-9_\u0080-\u00D6\u00D8-\u00F6\u00F8-\u00FF-]))*$/u;
  const reserved = /^(?:and|or|not|that|inverse|some|only|value|self|min|max|exactly|Thing|Nothing|true|false)$/i;
  const bindings = {...DEFAULT_PREFIXES,...prefixes};
  const defaultBase = bindings[''];
  const named = Object.entries(bindings)
    .filter(([prefix,base])=>prefixName.test(prefix) && typeof base==='string' && base)
    .sort(([a,aBase],[b,bBase])=>bBase.length-aBase.length || a.localeCompare(b));
  return text.replace(/"(?:\\.|[^"\\])*"|<([A-Za-z][A-Za-z0-9+.\-]*:[^\s<>]+)>/g,(full,iri)=>{
    if (!iri) return full;
    const builtin = datatype && namedBoxBuiltinDatatype(iri);
    if (builtin) return builtin;
    if (defaultBase && iri.startsWith(defaultBase)) {
      const local = iri.slice(defaultBase.length);
      // A bare numeric fragment in a restriction can be read as a count.
      if (localName.test(local) && !/^\d/.test(local) && !reserved.test(local) &&
          ((!datatype && !dataRestriction) || annotationPropertyFieldIri('range',local,prefixes)===iri)) return local;
    }
    const match = named.find(([,base])=>iri.startsWith(base) && localName.test(iri.slice(base.length)));
    return match ? `${match[0]}:${iri.slice(match[1].length)}` : full;
  });
}

function reformatClassExpressionRow(row,root,cell,storedText,text) {
  const nested = row.subCompartments?.[root];
  const cells = nested?.[root];
  const current = cells?.[cell];
  const replace = value => {
    if (typeof value!=='string') return null;
    const start = value.indexOf(storedText);
    if (start<0 || value.indexOf(storedText,start+storedText.length)!==-1) return null;
    return value.slice(0,start)+text+value.slice(start+storedText.length);
  };
  const input = replace(row.input), value = replace(row.value);
  const cellInput = replace(current?.input), cellValue = replace(current?.value);
  if ([input,value,cellInput,cellValue].includes(null)) return null;
  return {...row,input,value,subCompartments:{...row.subCompartments,
    [root]:{...nested,[root]:{...cells,[cell]:{...current,input:cellInput,value:cellValue}}}}};
}

async function applyClassExpressionRows(tasks, registry, settings, policy, prefixes, addedNamespaces,
    beforeWrite, removeCompartment) {
  const {iri,field} = tasks[0];
  const [root,cell,separator] = CLASS_EXPRESSION_COMPARTMENTS[field];
  const applied = [], deferred = [], skipped = [];
  const additionFailures = [];
  const report = (target,task,reason) => {
    target.push({field,iri,action:task.action,reason});
    if (task.action==='add') additionFailures.push(task);
  };
  const match = registry.findByKey(graphicalSemanticKey('Class',iri));
  const fresh = registry.created.get(match.semanticKey)===match.elementId && !!match.elementId;
  const allowed = tasks.filter(task=>{
    const writable = fresh
      ? task.action==='add' && task.value.newClass && policy.addNewElements!==false
      : !task.value.newClass && policy.updateExistingElements!==false &&
        ((task.action!=='remove' && !task.value.replacesExpression) ||
          (policy.missingCompartmentRows==='delete' && policy.missingRelationships==='delete'));
    if (!writable || !classExpressionVisible(task,settings)) {
      report(skipped,task,'Class expression is protected by import or sync settings');
      return false;
    }
    return true;
  });
  const withReport = () => ({applied,deferred,skipped,additionFailures});
  if (!allowed.length) return withReport();
  if (match.status!=='unique' || match.graphic?.elementTypeName!=='Class' ||
      typeof Compartments?.find!=='function' || typeof CompartmentTypes?.findOneAsync!=='function') {
    allowed.forEach(task=>report(deferred,task,'No unique live Class or compartment lookup'));
    return withReport();
  }
  await verifyClassBoxForGeneralization(match,registry);
  if (!await classExpressionNamespacesUnchanged(registry,addedNamespaces)) {
    allowed.forEach(task=>report(deferred,task,'The live namespace bindings changed after the diagram read'));
    return withReport();
  }
  const elementId = match.elementId;
  const type = await CompartmentTypes.findOneAsync({name:root,elementTypeId:match.graphic.elementTypeId});
  const readLive = () => type?._id && liveExpressionRows(elementId,type._id,root);
  let live = await readLive();
  if (!live || (!fresh && !storedRowsMatch(registry.getCompartmentRows(elementId,root),live))) {
    allowed.forEach(task=>report(deferred,task,`Live ${root} rows or their definition changed since read`));
    return withReport();
  }
  const wrapper = registry.wrappers.get(elementId) ?? await registry.loadExistingElement(elementId);
  const additions = allowed.filter(task=>task.action==='add');
  for (const task of additions) {
    const text = classExpressionDisplayText(task.value.text,prefixes,false,task.value.useDatatypeNames);
    if (live.some(row=>graphicalRowInput(row,root,cell)===text)) {
      report(deferred,task,'A matching text row already exists');
      continue;
    }
    beforeWrite();
    await wrapper.addCompartmentSubCompartments2(root,[{name:cell,value:text}]);
    const seen = new Set(live.map(row=>row.compartmentId));
    const current = await readLive();
    const inserted = current?.filter(row=>!seen.has(row.compartmentId));
    if (inserted?.length!==1 || graphicalRowInput(inserted[0],root,cell)!==text ||
        !storedRowsMatch(live,current.filter(row=>seen.has(row.compartmentId)))) {
      throw new Error(`Could not confirm the new ${root} row; read the current diagram again`);
    }
    if (!live.length) await wrapper.setHorizontalLine(separator);
    live = current;
    applied.push({status:'added',field,iri,elementId,compartmentId:inserted[0].compartmentId});
  }
  for (const task of allowed.filter(task=>task.action==='update')) {
    const {compartmentId,storedText,replacesExpression} = task.value;
    const text = classExpressionDisplayText(replacesExpression ? task.value.text : storedText,
      prefixes,false,task.value.useDatatypeNames);
    if (text===storedText) continue;
    const row = live.find(candidate=>candidate.compartmentId===compartmentId);
    const updated = row && graphicalRowInput(row,root,cell)===storedText &&
      reformatClassExpressionRow(row,root,cell,storedText,text);
    if (!updated) {
      report(deferred,task,'The existing expression row could not be verified');
      continue;
    }
    beforeWrite();
    const result = await Utilities.callMeteorMethodAsync('updateCompartment',{
      id:compartmentId,elementId,diagramId:Session.get('activeDiagram'),
      projectId:Session.get('activeProject'),versionId:Session.get('versionId'),
      input:updated.input,value:updated.value,subCompartments:updated.subCompartments
    });
    const current = await readLive();
    const expected = live.map(candidate=>candidate.compartmentId===compartmentId ? updated : candidate);
    if (result===false || result===0 || !current || !storedRowsMatch(expected,current))
      throw new Error(`Could not confirm the ${root} update; read the current diagram again`);
    live = current;
    applied.push({status:'updated',field,iri,elementId,compartmentId});
  }
  for (const task of allowed.filter(task=>task.action==='remove')) {
    const {compartmentId,storedText} = task.value;
    const row = live.find(candidate=>candidate.compartmentId===compartmentId);
    if (additionFailures.length || !row || graphicalRowInput(row,root,cell)!==storedText ||
        registry.deletedCompartmentIds.has(compartmentId)) {
      report(deferred,task,'The exact old text row or an approved replacement could not be verified');
      continue;
    }
    beforeWrite();
    const result = await removeCompartment(compartmentId,{elementId,compartmentTypeId:type._id,
      field,nestedType:root,nestedField:cell,expectedValue:storedText,expectedRow:row});
    const remaining = await readLive();
    if (result===false || result===0 || !remaining ||
        !storedRowsMatch(live.filter(candidate=>candidate.compartmentId!==compartmentId),remaining)) {
      throw new Error(`Could not confirm the ${root} row deletion; read the current diagram again`);
    }
    registry.deletedCompartmentIds.add(compartmentId);
    live = remaining;
    applied.push({status:'removed',field,iri,elementId,compartmentId});
  }
  return withReport();
}

function textSuperClassesVisible(settings = {}) {
  return (settings.showSubclasses ?? true) === true &&
    (settings.showSubclassesType_text ?? true) === true;
}
function graphicalSuperClassesVisible(settings = {}) {
  return (settings.showSubclasses ?? true) === true &&
    (settings.showSubclassesType_graph ?? true) === true;
}
/** A single subclass still uses a direct Generalization when no fork exists. */
function directGeneralizationsVisible(settings = {}) {
  return graphicalSuperClassesVisible(settings) &&
    (settings.showSubclassesGraphicsType_forks ?? true) === false;
}
function forkSuperClassesVisible(settings = {}) {
  return graphicalSuperClassesVisible(settings) &&
    (settings.showSubclassesGraphicsType_forks ?? true) === true;
}
function isNewClassSuperclassTask(task) {
  return task?.kind === 'new-class-superclass' && task.bucket === 'classes' &&
    task.field === 'superClasses' && task.action === 'add';
}
function isGraphicalSuperclassTask(task) {
  return isTextSuperClassTask(task) || isNewClassSuperclassTask(task);
}
function isTextSuperClassTask(task) {
  return task?.kind === 'field' && task.bucket === 'classes' &&
    task.field === 'superClasses' &&
    (task.action === 'add' || task.action === 'remove');
}

/** Resolve a single named Class, never a Manchester text expression. */
export function resolveSuperclassIri(raw, prefixes = {}) {
  if (typeof raw !== 'string') return null;
  const name = raw.trim();
  if (!name || name.startsWith('_:')) return null;
  if (name === 'Thing') return 'http://www.w3.org/2002/07/owl#Thing';
  if (name === 'Nothing') return 'http://www.w3.org/2002/07/owl#Nothing';
  if (/^<[^<>\s]+>$/.test(name)) return name.slice(1,-1);
  if (/^(?:https?:\/\/|urn:)[^\s]+$/i.test(name)) return name;
  if (!/^(?:(?:[a-zA-Z_][\w.-]*)?:)?[a-zA-Z_][\w.-]*$/.test(name)) return null;
  const expanded = name.startsWith(':')
    ? (prefixes[''] ?? prefixes[':']) &&
      (prefixes[''] ?? prefixes[':']) + name.slice(1)
    : resolveGraphicalName(name, prefixes);
  return typeof expanded === 'string' && expanded ? expanded : null;
}

/** Exact semantic lookup for stored SuperClasses rows, using the root Mongo ID. */
export function findExistingTextSuperClassRow(registry, elementId, superclassIri, prefixes = {}) {
  if (typeof superclassIri !== 'string' || !superclassIri || superclassIri.startsWith('_:')) {
    return {status:'invalid',reason:'Superclass is not a named IRI'};
  }
  const matches = registry.getCompartmentRows(elementId,'SuperClasses').filter(row =>
    !registry.deletedCompartmentIds.has(row.compartmentId) &&
    resolveSuperclassIri(graphicalRowInput(row,'SuperClasses','SuperClass'),prefixes) === superclassIri);
  if (matches.length === 0) return {status:'missing',reason:'Superclass text row is not present'};
  if (matches.length > 1) return {status:'ambiguous',reason:'Duplicate superclass text rows',
    compartmentIds:matches.map(row=>row.compartmentId)};
  return {status:'unique',elementId,compartmentId:matches[0].compartmentId,row:matches[0]};
}

/** Reuse an existing Class.Name representation where its IRI agrees. */
export function superclassDisplayName(superclassIri, delta, registry, prefixes = {}) {
  if (typeof superclassIri !== 'string' || !superclassIri || superclassIri.startsWith('_:')) {
    return null;
  }
  const added = delta?.classes?.[superclassIri];
  if (added?._sync?.action === 'add') {
    const name = syncDisplayName(added.prefixed, superclassIri, prefixes);
    if (resolveSuperclassIri(name, prefixes) === superclassIri) return name;
  }
  const match = registry.findByKey(graphicalSemanticKey('Class',superclassIri));
  if (match.status === 'unique') {
    const rows = registry.getCompartmentRows(match.elementId,'Name');
    if (rows.length === 1) {
      const name = rows[0].input ?? rows[0].value;
      if (resolveSuperclassIri(name,prefixes) === superclassIri) return name;
    }
  }
  const generated = graphicalNameFromIri(superclassIri,prefixes);
  return resolveSuperclassIri(generated,prefixes) === superclassIri ? generated : null;
}

/** Insert only the approved textual representation. No graphical edge. */
export async function addTextSuperClassRow(wrapper, superclassIri, delta, registry, prefixes = {}) {
  if (!wrapper || typeof wrapper.addCompartmentSubCompartments2 !== 'function') {
    throw new Error('OWLGrEd wrapper cannot add a SuperClasses compartment.');
  }
  const name = superclassDisplayName(superclassIri,delta,registry,prefixes);
  if (!name) return {status:'deferred',field:'superClasses',superclassIri,
    reason:'No safe textual representation of named superclass IRI'};
  await wrapper.addCompartmentSubCompartments2('SuperClasses', [
    {name:'SuperClass',value:name}
  ]);
  if (typeof wrapper.setHorizontalLine === 'function') {
    await wrapper.setHorizontalLine('HorizontalLine3');
  }
  return {status:'added',field:'superClasses',elementId:wrapper._id(),superclassIri,name};
}

/** Remove one uniquely matched row. The live Meteor adapter rechecks its ID. */
export async function removeTextSuperClassRow(task, registry, prefixes,
    removeCompartment = removeCompartmentViaMeteor) {
  const found = findExistingTextSuperClassRow(registry,task.target.elementId,task.value,prefixes);
  if (found.status !== 'unique') return {status:'deferred',field:'superClasses',
    elementId:task.target.elementId,reason:found.reason || found.status,
    superclassIri:task.value};
  const result = await removeCompartment(found.compartmentId,{
    elementId:task.target.elementId,compartmentTypeId:found.row.compartmentTypeId,
    field:'superClasses',expectedValue:task.value,expectedRow:found.row,prefixes
  });
  if (result === false) throw new Error('Superclass row removal rejected.');
  registry.deletedCompartmentIds.add(found.compartmentId);
  // Do not hide HorizontalLine3: it may also separate remaining Manchester
  // expressions or textual restrictions, which are outside this round.
  return {status:'removed',field:'superClasses',elementId:task.target.elementId,
    superclassIri:task.value,compartmentId:found.compartmentId};
}

// ---------------------------------------------------------------------------
// Class Annotation and Keys: use only approved delta add/remove operations.
// Never infer a rename or an in-place update from the row values.
// ---------------------------------------------------------------------------
const RDFS_IRI = 'http://www.w3.org/2000/01/rdf-schema#';
const OWL_IRI = 'http://www.w3.org/2002/07/owl#';
const DEFAULT_PREFIXES = Object.freeze({
  rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
  rdfs: RDFS_IRI, owl: OWL_IRI,
  xsd: 'http://www.w3.org/2001/XMLSchema#'
});
const ANNOTATION_SHORT_NAMES = Object.freeze({
  [RDFS_IRI+'label']: 'label', [RDFS_IRI+'comment']: 'comment',
  [RDFS_IRI+'seeAlso']: 'seeAlso', [RDFS_IRI+'isDefinedBy']: 'isDefinedBy',
  [OWL_IRI+'versionInfo']: 'versionInfo', [OWL_IRI+'versionIRI']: 'versionIRI',
  [OWL_IRI+'priorVersion']: 'priorVersion',
  [OWL_IRI+'backwardCompatibleWith']: 'backwardCompatibleWith',
  [OWL_IRI+'incompatibleWith']: 'incompatibleWith',
  [OWL_IRI+'deprecated']: 'deprecated'
});
const ANNOTATION_IRIS_BY_NAME = Object.fromEntries(
  Object.entries(ANNOTATION_SHORT_NAMES).map(([iri, display]) => [display.toLowerCase(), iri])
);
ANNOTATION_IRIS_BY_NAME.date = 'http://purl.org/dc/elements/1.1/date';

/** Converts a graphical name to an IRI without guessing unknown prefixes. */
export function resolveGraphicalName(name, prefixes = {}, { annotation = false } = {}) {
  if (typeof name !== 'string' || !name.trim()) return null;
  const n = name.trim();
  if (annotation && ANNOTATION_IRIS_BY_NAME[n.toLowerCase()]) {
    return ANNOTATION_IRIS_BY_NAME[n.toLowerCase()];
  }
  if (/^<[^<>\s]+>$/.test(n)) return n.slice(1,-1);
  if (/^(?:https?:\/\/|urn:)/i.test(n)) return n;
  const all = {...DEFAULT_PREFIXES, ...asObject(prefixes)};
  const colon = n.indexOf(':');
  if (colon >= 0) {
    const prefix = n.slice(0,colon);
    const base = all[prefix] ?? (prefix === '' ? all[':'] : null);
    return base && n.slice(colon+1) ? base + n.slice(colon+1) : null;
  }
  return all[''] ? all[''] + n : null;
}

/** The same built-in short names used by the full Class importer. */
export function graphicalNameFromIri(iri, prefixes = {}, { annotation = false } = {}) {
  if (typeof iri !== 'string' || !iri) return null;
  if (annotation && ANNOTATION_SHORT_NAMES[iri]) return ANNOTATION_SHORT_NAMES[iri];
  const all = {...DEFAULT_PREFIXES, ...asObject(prefixes)};
  const matches = Object.entries(all).filter(([prefix,base]) =>
    (prefix === '' || /^[A-Za-z_][\w.-]*$/.test(prefix)) &&
    typeof base === 'string' && base && iri.startsWith(base) &&
    /^[A-Za-z_][\w.-]*$/.test(iri.slice(base.length)) &&
    (!['Thing', 'Nothing'].includes(iri.slice(base.length)) ||
      (prefix && (prefix !== 'owl' || base === OWL_IRI))));
  matches.sort((a,b) => b[1].length - a[1].length);
  for (const [prefix, base] of matches) {
    const local = iri.slice(base.length);
    const name = prefix ? `${prefix}:${local}` : local;
    if (resolveGraphicalName(name, prefixes) === iri) return name;
  }
  // The Class parser accepts <fullIRI> for names not covered by a namespace.
  return `<${iri}>`;
}

function syncDisplayName(preferred, iri, prefixes) {
  if (typeof iri !== 'string' || !/^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/.test(iri)) return null;
  const name = typeof preferred === 'string' ? preferred.trim() : '';
  if (!['Thing', 'Nothing', 'owl:Thing', 'owl:Nothing'].includes(name) &&
      (/^(?:[A-Za-z_][\w.-]*:|:)?[A-Za-z_][\w.-]*$/.test(name) || /^<[^<>\s]+>$/.test(name)) &&
      resolveGraphicalName(name, prefixes) === iri) return name;
  return graphicalNameFromIri(iri, prefixes);
}

// Parser-produced expressions contain display names rather than individual
// IRI fields. Reusing them after an alias collision could change their meaning.
function expressionNamespacesCompatible(expression, incomingPrefixes, diagramPrefixes) {
  if (!expression || !incomingPrefixes) return true;
  const source = {...DEFAULT_PREFIXES, ...incomingPrefixes};
  const target = {...DEFAULT_PREFIXES, ...diagramPrefixes};
  if (source[''] && source[''] !== target['']) return false;
  for (const match of String(expression).matchAll(/(?:^|[^\w.:-])([A-Za-z_][\w.-]*):(?=[A-Za-z_])/g)) {
    if (!own(source, match[1]) || source[match[1]] !== target[match[1]]) return false;
  }
  return true;
}

export function classAnnotationIdentity(row) {
  if (!row || !row.p || row.v == null) return null;
  return JSON.stringify([row.p, String(row.v), String(row.lang || '').replace(/^@/,'')]);
}

export { classKeyIdentity };

function graphicalRowNode(row, type) {
  return row?.subCompartments?.[type]?.[type] ?? null;
}
function graphicalRowInput(row, type, field) {
  const node = graphicalRowNode(row,type)?.[field];
  return node?.input ?? node?.value ?? null;
}

/** Decode a stored MongoDB Annotation/Keys row into canonical OWL data. */
export function decodeClassRepeatedRow(row, field, prefixes = {}) {
  if (field === 'annotations') {
    const p = resolveGraphicalName(graphicalRowInput(row,'Annotation','AnnotationType'), prefixes, { annotation:true });
    const v = graphicalRowInput(row,'Annotation','Value');
    const lang = graphicalRowInput(row,'Annotation','Language') || null;
    if (!p || v == null) return null;
    return {p, v:String(v), lang:lang ? String(lang).replace(/^@/,''):null};
  }
  if (field === 'keys')
    return decodeClassKeyCell(graphicalRowNode(row,'Keys')?.Key,name=>resolveGraphicalName(name,prefixes));
  return null;
}

function classRowType(field) { return field === 'annotations' ? 'Annotation' : 'Keys'; }
function classRowIdentity(value, field) {
  return field === 'annotations' ? classAnnotationIdentity(value) : classKeyIdentity(value);
}

/** Locate an old repeated row by content. Never choose one of duplicate IDs. */
export function findExistingClassRow(registry, elementId, field, value, prefixes = {}) {
  const type = classRowType(field);
  const required = classRowIdentity(value,field);
  if (!required) return {status:'invalid', reason:'Missing or invalid semantic row'};
  const rows = registry.getCompartmentRows(elementId,type);
  const matches = rows.filter(row =>
    !registry.deletedCompartmentIds.has(row.compartmentId) &&
    classRowIdentity(decodeClassRepeatedRow(row,field,prefixes),field) === required);
  if (!matches.length) return {status:'missing',reason:`No matching ${type} row`};
  if (matches.length > 1) {
    return {status:'ambiguous',reason:`Multiple identical ${type} rows`,
      compartmentIds:matches.map(r=>r.compartmentId)};
  }
  return {status:'unique',compartmentId:matches[0].compartmentId,
    elementId, row:matches[0]};
}

/** Build the exact nested row arguments used by the original full renderer. */
export function serializeClassRowForOWLGrEd(field, value, prefixes = {}) {
  if (field === 'annotations') {
    if (!classAnnotationIdentity(value) || String(value.v) === '') {
      throw Error('Empty Class annotation values cannot be serialized by the existing OWLGrEd row creator.');
    }
    return [
      {name:'AnnotationType', value:graphicalNameFromIri(value.p,prefixes,{annotation:true})},
      {name:'Value', value:String(value.v)},
      {name:'Language', value:String(value.lang || '')}
    ];
  }
  if (field === 'keys') {
    if (!classKeyIdentity(value)) throw Error('Invalid Class Key');
    const parts = value.map(item => {
      const name = graphicalNameFromIri(item.iri,prefixes);
      if (!name || resolveGraphicalName(name,prefixes)!==item.iri)
        throw Error(`Cannot round-trip key member IRI ${item.iri}`);
      const inverse = item.inverse === true || item.inverse === 'true';
      const input = inverse ? `inv(${name})` : name;
      return {
        name:'Key',value:name,input,delimiter:' + ',
        subCompartments:[
          {name:'Property',value:name,input},
          {name:'Inverse',value:inverse,input:''}
        ]
      };
    });
    // The existing importer stores this JSON as the Key child value.
    return [{name:'Key', input:parts.map(p=>p.input).join(' + '), value:JSON.stringify(parts)}];
  }
  throw Error(`Unsupported Class row field: ${field}`);
}

function isClassRowTask(task) {
  return task?.kind === 'field' && task.bucket === 'classes' &&
    task.phase === 'updateCompartments' &&
    (task.field === 'annotations' || task.field === 'keys') &&
    (task.action === 'add' || task.action === 'remove');
}
function classRowVisible(field, settings) {
  return field === 'annotations' ? (settings?.showClassAnnotations ?? true) === true :
    (settings?.showKeys ?? true) === true;
}

/** Write one approved ADD row. The helper does not perform any semantic diff. */
export async function addClassRow(wrapper, field, value, prefixes = {}) {
  if (!wrapper || typeof wrapper.addCompartmentSubCompartments2 !== 'function') {
    throw new Error('OWLGrEd element has no addCompartmentSubCompartments2 method.');
  }
  const item = serializeClassRowForOWLGrEd(field,value,prefixes);
  await wrapper.addCompartmentSubCompartments2(classRowType(field),item);
  // The full OWLGrEd importer explicitly enables HorizontalLine5 when a
  // Class has Keys; its default style.visible is false. This is presentation
  // of the newly inserted Key, not a semantic comparison or Name update.
  if (field === 'keys' && typeof wrapper.setHorizontalLine === 'function') {
    await wrapper.setHorizontalLine('HorizontalLine5');
  }
  return {status:'added',field,elementId:wrapper._id(),value};
}

// Class.Attributes: one repeated root compartment per data- OR object-property IRI.
// Identical physical schema; the Type refers to a datatype or a named Class.
// The wrapper argument uses {input: readable, value: JSON.stringify(rows)}
// for the four multi-line fields. On the *persisted* nested node OWLGrEd
// stores input=JSON and value=display text (the wrapper transforms them).
const XSD_ATTR_IRI = 'http://www.w3.org/2001/XMLSchema#';
const ATTR_RELATIONS = Object.freeze([
  {field:'SuperProperties', source:'superProperties', name:'super', symbol:'⊆',
    setting:'showDataPropertiesSubDataProperties', objectSetting:'showObjectPropertiesSubObjectProperties'},
  {field:'EquivalentProperties', source:'equivalentProperties', name:'equivalent', symbol:'≡',
    setting:'showDataPropertiesEquivalentDataProperties', objectSetting:'showObjectPropertiesEquivalentObjectProperties'},
  {field:'DisjointProperties', source:'disjointProperties', name:'disjoint', symbol:'⟂',
    setting:'showDataPropertiesDisjointDataProperties', objectSetting:'showObjectPropertiesDisjointObjectProperties'}
]);
function attributeSetting(relation,kind) {
  return kind === 'object' ? relation.objectSetting : relation.setting;
}
function attributeFunctionalSetting(kind) {
  return kind === 'object' ? 'showObjectPropertiesIsFunctional' : 'showDataPropertiesIsFunctional';
}
function attributeAnnotationsSetting(kind) {
  return kind === 'object' ? 'showObjectPropertyAnnotations' : 'showDataPropertyAnnotations';
}


function isClassAttributeTask(task) {
  return task?.kind === 'field' && task.bucket === 'classes' &&
    task.field === 'attributes' && task.phase === 'updateCompartments' &&
    ['add','remove','set'].includes(task.action);
}

function isClassAttributeItemTask(task) {
  return task?.kind === 'field' && task.bucket === 'classes' &&
    task.field === 'attributeItems' && task.phase === 'updateCompartments' &&
    (task.action === 'add' || task.action === 'remove');
}

function attributePatchIri(task) {
  if (isClassAttributeItemTask(task)) return task.value?.attributeIri ?? null;
  if (isClassAttributeTask(task) && task.action === 'set') return task.value?.iri ?? null;
  return null;
}

function attributeNestedVisible(subfield, settings, kind = 'data') {
  if (subfield === 'annotations') return (settings[attributeAnnotationsSetting(kind)] ?? true) === true;
  const relation = ATTR_RELATIONS.find(rel => rel.source === subfield);
  return !!relation && (settings[attributeSetting(relation,kind)] ?? true) === true;
}

function classAttributeVisible(importSettings = {}, kind = 'data') {
  return kind === 'object'
    ? (importSettings.showObjectProperties ?? true) === true &&
      importSettings.showObjectPropertiesType_text === true
    : (importSettings.showDataProperties ?? true) === true;
}

function attributeReferenceIri(attribute) {
  return (attribute?.kind === 'data' || attribute?.kind === 'object') &&
    typeof attribute.iri === 'string' && attribute.iri &&
    isObject(attribute.property) ? attribute.iri : null;
}

/** For object rows, validate the OLD Type as a named graphical Class. Do not
 * target a DataProperty Attribute with the same property IRI (OWL punning).
 * An unknown or ambiguous Type is not sufficient for automatic updates.
 */
function existingObjectAttributeTypeSafe(registry, row, prefixes) {
  const typeName = graphicalRowInput(row,'Attributes','Type');
  const iri = typeof typeName === 'string' ? resolveGraphicalName(typeName,prefixes) : null;
  if (!iri || iri.startsWith(XSD_ATTR_IRI)) return false;
  return registry.findByKey(graphicalSemanticKey('Class',iri)).status === 'unique' &&
    registry.findByKey(graphicalSemanticKey('DataType',iri)).status === 'missing';
}

function attributeNameIri(row, prefixes) {
  const name = graphicalRowInput(row,'Attributes','Name');
  return typeof name === 'string' ? resolveGraphicalName(name,prefixes) : null;
}

export function findExistingClassAttribute(registry, elementId, attribute, prefixes = {}) {
  const iri = attributeReferenceIri(attribute);
  if (!iri) return {status:'invalid', reason:'Expected a data- or object-property Attribute with an IRI'};
  const candidates = registry.getCompartmentRows(elementId,'Attributes')
    .filter(r => !registry.deletedCompartmentIds.has(r.compartmentId) &&
      attributeNameIri(r,prefixes) === iri);
  // A property IRI should not appear as both datatyped and object-typed
  // Attributes on one Class; do not guess ownership when it does.
  const matches = attribute.kind === 'object'
    ? candidates.filter(r => existingObjectAttributeTypeSafe(registry,r,prefixes))
    : candidates;
  if (attribute.kind === 'object' && candidates.length &&
      candidates.length !== matches.length) {
    return {status:'ambiguous',reason:`Cannot safely classify existing Attribute ${iri} as an ObjectProperty`,
      compartmentIds:candidates.map(r=>r.compartmentId)};
  }
  if (!matches.length) return {status:'missing',reason:`Attribute ${iri} not found`};
  if (matches.length > 1) return {status:'ambiguous',reason:`Multiple Attributes for ${iri}`,
    compartmentIds:matches.map(r=>r.compartmentId)};
  return {status:'unique',elementId,compartmentId:matches[0].compartmentId,row:matches[0]};
}

function datatypeAttributeName(iri, prefixes) {
  if (typeof iri !== 'string' || !iri) return '';
  if (iri.startsWith(XSD_ATTR_IRI)) return iri.slice(XSD_ATTR_IRI.length);
  return graphicalNameFromIri(iri,prefixes);
}

/** Same row schema as the original DATA- and OBJECT-PROPERTY Attributes loops. */
export function serializeClassAttributeForOWLGrEd(attribute, prefixes = {}, settings = {}) {
  const iri = attributeReferenceIri(attribute);
  if (!iri) throw new Error('Class Attribute must contain a data- or object-property IRI and record.');
  const p = attribute.property;
  const name = syncDisplayName(p.prefixed, iri, prefixes);
  if (typeof name !== 'string' || !name) throw new Error(`No display name for Attribute ${iri}`);
  const type = attribute.kind === 'object'
    ? graphicalNameFromIri(asArray(p.range)[0],prefixes)
    : (p.canonicalRangeExpression ? classExpressionDisplayText(p.canonicalRangeExpression,prefixes,true) :
      p.rangeExpression || datatypeAttributeName(asArray(p.range)[0],prefixes));
  const annotationRows = [];
  if ((settings[attributeAnnotationsSetting(attribute.kind)] ?? true) === true) {
    const records = asArray(p.annotations);
    if (p.label != null && !records.some(a => a?.p === RDFS_IRI + 'label')) {
      annotationRows.push({p:RDFS_IRI + 'label',v:p.label,lang:null});
    }
    annotationRows.push(...records);
  }
  const annotations = annotationRows.map(a => ({
    name:'Annotation',
    annotationType:graphicalNameFromIri(a.p,prefixes,{annotation:true}),
    value:String(a.v ?? ''),
    language:String(a.lang || ''),
    input:String(a.v ?? '')
  })).filter(a => a.annotationType);
  const annotationInput = annotations.map(a =>
    `${a.annotationType} : ${a.value}${a.language ? '@'+a.language : ''}`).join(', ');
  const rows = [
    {name:'Name',value:name},
    {name:'Type',value:type?.trim() || ''},
    {name:'Multiplicity',value:String(p.multiplicity ?? '')},
    {name:'Annotation',input:annotationInput,value:JSON.stringify(annotations)},
    {name:'IsFunctional',value:(settings[attributeFunctionalSetting(attribute.kind)] ?? true) === true &&
      p.characteristics?.FunctionalProperty === true ? 'true' : 'false'}
  ];
  for (const relation of ATTR_RELATIONS) {
    const members = (settings[attributeSetting(relation,attribute.kind)] ?? true) === true ?
      asArray(p[relation.source]) : [];
    const values = members.map(propIri => {
      const propName = graphicalNameFromIri(propIri,prefixes);
      return propName ? {name:relation.name,value:propName,
        input:relation.symbol + propName} : null;
    }).filter(Boolean);
    rows.push({name:relation.field,input:values.map(v=>v.input).join(', '),
      value:JSON.stringify(values)});
  }
  return rows;
}

/** Add one Attribute, leaving every other Attributes compartment untouched. */
export async function addClassAttribute(wrapper, attribute, prefixes = {}, settings = {}, {showDivider = true} = {}) {
  if (!wrapper || typeof wrapper.addCompartmentSubCompartments2 !== 'function') {
    throw new Error('Missing OWLGrEd repeated-compartment API for Attributes.');
  }
  if (attribute.kind === 'object' &&
      (asArray(attribute.property.range).length !== 1 ||
       typeof attribute.property.range[0] !== 'string' ||
       !attribute.property.range[0] ||
       attribute.property.range[0].startsWith('_:') ||
       attribute.property.range[0].startsWith(XSD_ATTR_IRI) ||
       !graphicalNameFromIri(attribute.property.range[0],prefixes))) {
    return {status:'deferred',field:'attributes',propertyIri:attribute.iri,
      reason:'Textual ObjectProperty Attribute requires exactly one named Class range.'};
  }
  const cells = serializeClassAttributeForOWLGrEd(attribute,prefixes,settings);
  await wrapper.addCompartmentSubCompartments2('Attributes',cells);
  if (showDivider && typeof wrapper.setHorizontalLine === 'function') {
    await wrapper.setHorizontalLine('HorizontalLine6');
  }
  return {status:'added',field:'attributes',propertyIri:attribute.iri,propertyKind:attribute.kind,
    elementId:wrapper._id()};
}

function skippedClassAttribute(iri, action, field, attribute, settings) {
  const propertyKind = attribute?.kind === 'object' ? 'object' : 'data';
  const reason = propertyKind === 'data' ? 'Show data properties is disabled.' :
    (settings.showObjectProperties ?? true) !== true ? 'Show object properties is disabled.' :
    associationsVisible(settings) ? 'Graphical display is selected; textual Attribute rows are disabled.' :
    'Textual display of object properties is disabled.';
  return {iri, action, field, propertyKind, propertyIri: attribute?.attributeIri ?? attribute?.iri, reason};
}

/**
 * Replicate the existing AddAttribute_OWLGrEd manual-edit form. In the stored
 * row, multiline fields have input=JSON and value=the rendered string; a
 * simple field stores input and value as text (except IsFunctional, whose
 * rendered value is {func}). Do not rewrite subfields not approved in the
 * delta, and never change the Attribute Name/identity.
 */
const ATTRIBUTE_EDIT_FIELDS = Object.freeze({
  type: 'Type',
  multiplicity: 'Multiplicity',
  functional: 'IsFunctional',
  annotations: 'Annotation',
  superProperties: 'SuperProperties',
  equivalentProperties: 'EquivalentProperties',
  disjointProperties: 'DisjointProperties'
});

/** Use full-IRI identity for stored JSON list entries. Unknown legacy values
 * are retained, but cannot be selected for deletion by a guessed identity. */
export function attributeNestedItemIdentity(subfield, value, prefixes = {}, stored = false) {
  if (subfield === 'annotations') {
    const annotation = stored ? {
      p:resolveGraphicalName(value?.annotationType,prefixes,{annotation:true}),
      v:value?.value, lang:value?.language
    } : value;
    return classAnnotationIdentity(annotation);
  }
  const iri = stored ? resolveGraphicalName(typeof value==='string' &&
    ['superProperties','disjointProperties','equivalentProperties'].includes(subfield) ?
    value : value?.value,prefixes) : value;
  return typeof iri === 'string' && iri ? iri : null;
}

/** Convert one approved ontology item into the JSON record written by the
 * manual Attribute form. Do not reconstruct or overwrite unrelated entries. */
function serializeAttributeNestedItem(subfield, item, prefixes) {
  if (subfield === 'annotations') {
    if (!classAnnotationIdentity(item)) throw Error('Invalid approved Attribute annotation');
    const type = graphicalNameFromIri(item.p,prefixes,{annotation:true});
    if (!type) throw Error(`Cannot display annotation property ${item.p}`);
    return {name:'Annotation',annotationType:type,value:String(item.v),
      language:String(item.lang || ''),input:String(item.v)};
  }
  const relation = ATTR_RELATIONS.find(r=>r.source === subfield);
  if (!relation || typeof item !== 'string' || !item) {
    throw Error(`Invalid approved Attribute ${subfield} item`);
  }
  const name = graphicalNameFromIri(item,prefixes);
  if (!name) throw Error(`Cannot display Attribute property ${item}`);
  return {name:relation.name,value:name,input:relation.symbol+name};
}

/** One root Attribute compartment contains four JSON arrays. Change only the
 * approved entries, preserving existing entries (including those whose removal
 * was rejected by Review -> Keep) and their original JSON object fields. */
export function applyApprovedAttributeNestedOperations(fields, operations = [], prefixes = {}) {
  const mapping = {annotations:'Annotation',superProperties:'SuperProperties',
    equivalentProperties:'EquivalentProperties',disjointProperties:'DisjointProperties'};
  const perField = new Map();
  for (const operation of operations) {
    const name = mapping[operation?.subfield];
    if (!name || !['add','remove'].includes(operation.action)) {
      throw Error(`Unsupported approved nested Attribute operation: ${operation?.subfield}`);
    }
    if (!isObject(fields[name])) throw Error(`Missing nested Attribute field ${name}`);
    const collection = perField.get(name) || [];
    collection.push(operation);
    perField.set(name,collection);
  }
  for (const [name, edits] of perField) {
    const node = fields[name];
    // Manual edits keep JSON in input; some imported/legacy rows have JSON
    // in value. Accept either without ever parsing formatted display text.
    const candidates=[];
    for (const raw of [node.input,node.value]) {
      let parsed;
      if (Array.isArray(raw)) parsed=raw;
      else if (typeof raw === 'string') {
        try { parsed=JSON.parse(raw); } catch { /* formatted display text */ }
      }
      if (Array.isArray(parsed)) candidates.push(parsed);
    }
    if (!candidates.length && ['SuperProperties','DisjointProperties','EquivalentProperties'].includes(name) &&
        [node.input,node.value].every(raw=>raw==null || raw==='')) candidates.push([]);
    if (!candidates.length) throw Error(`Invalid stored JSON in Attribute.${name}; refusing update`);
    if (candidates.length > 1 &&
        JSON.stringify(candidates[0]) !== JSON.stringify(candidates[1])) {
      throw Error(`Conflicting stored JSON in Attribute.${name}; refusing update`);
    }
    const items=candidates[0];
    for (const edit of edits) {
      const wanted = attributeNestedItemIdentity(edit.subfield,edit.item,prefixes);
      if (!wanted) throw Error(`Cannot identify approved Attribute.${name} item`);
      if (edit.action === 'add') {
        if ((edit.disjointPair || edit.equivalentPair || edit.subPropertyPair) &&
            items.some(item=>attributeNestedItemIdentity(edit.subfield,item,prefixes,true)===wanted))
          throw Error('The Attribute already has the property relation pair');
        items.push(serializeAttributeNestedItem(edit.subfield,edit.item,prefixes));
      } else {
        const matches=[];
        items.forEach((v,i)=>{
          if (attributeNestedItemIdentity(edit.subfield,v,prefixes,true) === wanted) matches.push(i);
        });
        if (!matches.length) throw Error(`Approved Attribute.${name} item no longer exists`);
        // Identical stored JSON items are semantically interchangeable: remove
        // exactly ONE occurrence, not the whole list.
        items.splice(matches[0],1);
      }
    }
    node.input=JSON.stringify(items);
    if (name === 'Annotation') {
      node.value=items.map(a => `${a.annotationType} : "${a.value}"${a.language ? '@'+a.language : ''}`).join(', ');
    } else {
      const relation = ATTR_RELATIONS.find(item=>item.field===name);
      node.value=items.map(item=>typeof item==='string' && ['SuperProperties','DisjointProperties','EquivalentProperties'].includes(name) ?
        relation.symbol+item : String(item.input || '')).join(', ');
    }
  }
  return fields;
}

export function buildUpdatedClassAttributeRow(subCompartments, cells, changedFields, nestedOperations = [], prefixes = {}) {
  const tree = JSON.parse(JSON.stringify(subCompartments ?? {}));
  const fields = tree?.Attributes?.Attributes;
  if (!isObject(fields) || !isObject(fields.Name)) {
    throw new Error('Existing Attribute does not have the expected Attributes.Attributes.Name tree.');
  }
  if (!Array.isArray(changedFields) || !Array.isArray(nestedOperations) ||
      (!changedFields.length && !nestedOperations.length)) {
    throw new Error('An in-place Attribute update requires approved field or JSON-item changes.');
  }
  const byName = Object.fromEntries(asArray(cells).map(cell => [cell.name,cell]));
  for (const field of changedFields) {
    const name = ATTRIBUTE_EDIT_FIELDS[field];
    if (!name) throw new Error(`Unsupported Attribute field change: ${field}`);
    // Legacy untyped Attributes can omit the Type cell altogether.
    const node = name==='Type' ? (fields.Type ??= {}) : fields[name];
    const cell = byName[name];
    if (!isObject(node) || !cell) {
      throw new Error(`Cannot update missing Attribute subcompartment: ${name}`);
    }
    if (name === 'IsFunctional') {
      const enabled = cell.value === true || cell.value === 'true';
      node.input = String(enabled);
      node.value = enabled ? '{func}' : '';
    } else if (name === 'Annotation') {
      const records = JSON.parse(cell.value);
      if (!Array.isArray(records)) throw new Error('Attribute Annotation value must contain a JSON array.');
      node.input = cell.value;
      // Match add_attribute_form_OWLGrEd.js, which quotes annotation values.
      node.value = records.map(a =>
        `${a.annotationType} : "${a.value}"${a.language ? '@'+a.language : ''}`
      ).join(', ');
    } else if (name === 'SuperProperties' || name === 'EquivalentProperties' ||
               name === 'DisjointProperties') {
      if (!Array.isArray(JSON.parse(cell.value))) {
        throw new Error(`${name} must contain a JSON array.`);
      }
      node.input = cell.value;
      node.value = cell.input ?? '';
    } else {
      const text = String(cell.value ?? '');
      node.input = text === ' ' ? '' : text;
      node.value = node.input;
    }
  }
  applyApprovedAttributeNestedOperations(fields,nestedOperations,prefixes);
  const inp = (name) => String(fields[name]?.input ?? fields[name]?.value ?? '').trim();
  const display = (name) => String(fields[name]?.value ?? '').trim();
  const name = inp('Name');
  const type = inp('Type');
  const multiplicity = inp('Multiplicity');
  const annotations = display('Annotation');
  const functional = inp('IsFunctional') === 'true';
  const equivalentProperties = display('EquivalentProperties');
  const superProperties = display('SuperProperties');
  const disjointProperties = display('DisjointProperties');
  if (!name) throw new Error('Cannot rebuild Attribute text without its existing Name.');
  let fullText = name;
  if (type) fullText += ' : ' + type;
  if (multiplicity) fullText += '[' + multiplicity + ']';
  if (annotations) fullText += '{' + annotations + '}';
  if (functional) fullText += '{func}';
  if (equivalentProperties) fullText += '{' + equivalentProperties + '}';
  if (superProperties) fullText += '{' + superProperties + '}';
  if (disjointProperties) fullText += '{' + disjointProperties + '}';
  return {subCompartments:tree, fullText};
}

/**
 * Verified by add_attribute_form_OWLGrEd.js manual editing path:
 * Dialog.updateCompartmentValue(type, elementId, input, value, id,
 *   null, null, subCompartments).
 * It is deliberately called with the explicit sync element ID (not the UI
 * activeElement). The Dialog API may dispatch asynchronously internally; its
 * return value is not necessarily server confirmation.
 */
export async function updateAttributeCompartmentViaDialog(request) {
  const {compartmentId,elementId,expectedRow,cells,changedFields,nestedOperations,prefixes} = request;
  if (!compartmentId || !elementId || !expectedRow?.compartmentTypeId) {
    throw new Error('Missing root Attribute compartment ID, type, or element ID.');
  }
  if (typeof CompartmentTypes?.findOneAsync !== 'function' ||
      typeof Dialog?.buildCompartmentValue !== 'function' ||
      typeof Dialog?.updateCompartmentValue !== 'function') {
    throw new Error('Manual Attribute update APIs are unavailable.');
  }
  const type = await CompartmentTypes.findOneAsync({_id:expectedRow.compartmentTypeId});
  if (!type || type.name !== 'Attributes' ||
      (request.expectedElementTypeId && type.elementTypeId !== request.expectedElementTypeId)) {
    throw new Error(`Not an Attributes compartment type: ${expectedRow.compartmentTypeId}`);
  }
  const {subCompartments,fullText} = buildUpdatedClassAttributeRow(
    expectedRow.subCompartments,cells,changedFields,nestedOperations,prefixes);
  const value = Dialog.buildCompartmentValue(type,fullText,fullText);
  const result = await Dialog.updateCompartmentValue(
    type,elementId,fullText,value,compartmentId,null,null,subCompartments);
  if (result === false) throw new Error(`Dialog rejected Attribute update: ${compartmentId}`);
  return {submitted:true};
}

/** Update only explicitly changed subfields of an existing Attribute row. */
export async function updateClassAttribute(task, registry, prefixes, settings, updateAttributeCompartment, nestedOperations = []) {
  const found = findExistingClassAttribute(registry,task.target.elementId,task.value,prefixes);
  if (found.status !== 'unique') return {status:'deferred',field:'attributes',
    reason:found.reason || found.status,propertyIri:task.value?.iri};
  if (nestedOperations.some(op=>(op.disjointPair || op.equivalentPair || op.subPropertyPair) &&
      (op.ownerElementId!==found.elementId || op.ownerCompartmentId!==found.compartmentId)))
    return {status:'deferred',field:'attributes',reason:'The property relation pair no longer has the expected Attribute owner'};
  if (typeof updateAttributeCompartment !== 'function') return {
    status:'deferred',field:'attributes',elementId:task.target.elementId,
    propertyIri:task.value.iri,compartmentId:found.compartmentId,
    reason:'In-place Attribute editing API is unavailable.'
  };
  const live = await Compartments.findOneAsync({_id:found.compartmentId});
  if (!live || live.elementId !== task.target.elementId ||
      live.compartmentTypeId !== found.row.compartmentTypeId ||
      attributeNameIri(live,prefixes) !== task.value.iri ||
      JSON.stringify(live.subCompartments) !== JSON.stringify(found.row.subCompartments)) {
    throw new Error('Attribute changed since synchronization; refusing stale update.');
  }
  const projectId = Session.get('activeProject');
  const versionId = Session.get('versionId');
  const diagramId = Session.get('activeDiagram');
  if (projectId == null || versionId == null || diagramId == null ||
      (live.projectId != null && live.projectId !== projectId) ||
      (live.versionId != null && live.versionId !== versionId) ||
      (live.diagramId != null && live.diagramId !== diagramId)) {
    throw new Error('Attribute is not in the active project/version/diagram.');
  }
  // Scalar updates are applied only if explicitly listed in the approved
  // delta. Embedded JSON edits arrive as independent, individually approved
  // add/remove entries; never replace the entire new-ontology list.
  const scalarFields = asArray(task.value.changedFields).filter(field =>
    (field === 'type' || field === 'multiplicity' || field === 'functional') &&
    (field !== 'functional' || (settings[attributeFunctionalSetting(task.value.kind)] ?? true) === true));
  const deferredFields = asArray(task.value.changedFields).filter(field => !scalarFields.includes(field));
  const permittedNested = nestedOperations.filter(op=>attributeNestedVisible(op.subfield,settings,task.value.kind));
  const deferredNested = nestedOperations.filter(op=>!attributeNestedVisible(op.subfield,settings,task.value.kind));
  if (!scalarFields.length && !permittedNested.length) return {status:'deferred',field:'attributes',
    elementId:task.target.elementId,propertyIri:task.value.iri,
    compartmentId:found.compartmentId,deferredFields,deferredNested,
    reason:'No applicable approved Attribute subfield operations.'};
  if (task.value.kind === 'object' && scalarFields.includes('type') &&
      (asArray(task.value.property?.range).length !== 1 ||
       task.value.property.range[0]?.startsWith('_:') ||
       task.value.property.range[0]?.startsWith(XSD_ATTR_IRI) ||
       !graphicalNameFromIri(task.value.property.range[0],prefixes))) {
    return {status:'deferred',field:'attributes',propertyIri:task.value.iri,
      reason:'Cannot flatten multiple/anonymous ObjectProperty ranges into one text Type.'};
  }
  const result = await updateAttributeCompartment({
    compartmentId:found.compartmentId, elementId:task.target.elementId,
    expectedElementTypeId:registry.diagramElements[task.target.elementId]?.elementTypeId ?? null,
    attribute:task.value, cells:serializeClassAttributeForOWLGrEd(task.value,prefixes,settings),
    changedFields:scalarFields,nestedOperations:permittedNested,prefixes,expectedRow:found.row,
    projectId,versionId,diagramId
  });
  if (result === false) throw new Error(`Attribute update rejected: ${found.compartmentId}`);
  return {status:result?.submitted === true ? 'submitted' : 'updated',
    field:'attributes',propertyIri:task.value.iri,
    elementId:task.target.elementId,compartmentId:found.compartmentId,
    appliedNestedCount:permittedNested.length,
    ...(deferredFields.length ? {deferredFields} : {}),
    ...(deferredNested.length ? {deferredNested} : {})};
}

export async function removeClassAttribute(task, registry, prefixes,
    removeCompartment = removeCompartmentViaMeteor) {
  const found = findExistingClassAttribute(registry,task.target.elementId,task.value,prefixes);
  if (found.status !== 'unique') return {status:'deferred',field:'attributes',
    reason:found.reason || found.status,propertyIri:task.value?.iri};
  const result = await removeCompartment(found.compartmentId,{
    elementId:task.target.elementId,compartmentTypeId:found.row.compartmentTypeId,
    field:'attributes',expectedValue:task.value,expectedRow:found.row,prefixes
  });
  if (result === false) throw new Error('Attribute deletion rejected by Meteor.');
  registry.deletedCompartmentIds.add(found.compartmentId);
  return {status:'removed',field:'attributes',elementId:task.target.elementId,
    compartmentId:found.compartmentId,propertyIri:task.value.iri};
}

/**
 * Remove a root Annotation or Keys compartment using the actual OWLGrEd API.
 * Before sending a destructive request, verify the current document still
 * belongs to the expected Class and has the EXACT approved semantic value.
 * A stale read snapshot is not enough for deletion after a review dialog.
 *
 * The server's authorization/permission checks remain authoritative.
 */
export async function removeCompartmentViaMeteor(compartmentId, context = {}) {
  const expression = Object.hasOwn(CLASS_EXPRESSION_COMPARTMENTS,context.field);
  const endpoint = context.field === 'annotationPropertyEndpoint';
  if (!compartmentId || !context.elementId ||
      (!expression && !endpoint && !['annotations', 'keys', 'attributes', 'superClasses',
        'associationPropertyRelation','associationAnnotation','associationPropertyChain',
        'annotationPropertySuperProperties','individualDataFacts','individualTextRelation',
        'objectListIndividuals'].includes(context.field))) {
    throw new Error('Refusing compartment deletion without an ID, owning element, and supported field.');
  }
  if (typeof Compartments?.findOneAsync !== 'function') {
    throw new Error('Live Compartments collection is unavailable; deletion cannot be verified.');
  }
  const live = await Compartments.findOneAsync({ _id: compartmentId });
  if (!live) throw new Error(`Compartment ${compartmentId} is missing; diagram may have changed.`);
  if (live.elementId !== context.elementId) {
    throw new Error(`Compartment ${compartmentId} no longer belongs to ${context.elementId}.`);
  }
  if (context.compartmentTypeId && live.compartmentTypeId !== context.compartmentTypeId) {
    throw new Error(`Compartment ${compartmentId} has a different compartment type.`);
  }
  if ((expression || endpoint || context.field==='keys') && !storedRowsMatch(
      [context.expectedRow],[storedRowSnapshot(live,context.nestedType)]))
    throw new Error(`Compartment ${compartmentId} changed after snapshot.`);
  const current = expression ? graphicalRowInput(live,context.nestedType,context.nestedField)
    : endpoint ? annotationPropertyEndpointIri(
      annotationPropertyEndpointInput(live,context.nestedType),context.nestedType,context.prefixes)
    : context.field==='objectListIndividuals'
    ? objectListRowDecode(live,context.prefixes).individualIri
    : context.field==='individualTextRelation'
    ? resolveGraphicalName(graphicalRowInput(live,context.nestedType,'Individual'),context.prefixes)
    : context.field==='individualDataFacts'
    ? individualDataFactIdentity(individualDataFactRow(live,context.nestedType,context.prefixes))
    : context.field === 'associationPropertyChain'
    ? propertyChainIdentity(decodeAssociationPropertyChainRow(
      live,context.nestedType,context.prefixes))
    : context.field === 'associationAnnotation'
    ? classAnnotationIdentity(decodeAssociationAnnotationRow(live,context.nestedType,context.prefixes))
    : ['associationPropertyRelation','annotationPropertySuperProperties'].includes(context.field)
    ? resolveGraphicalName(graphicalRowInput(live,context.nestedType,context.nestedField),context.prefixes)
    : context.field === 'attributes'
      ? attributeNameIri(live,context.prefixes)
    : context.field === 'superClasses'
      ? resolveSuperclassIri(graphicalRowInput(live,'SuperClasses','SuperClass'),context.prefixes)
      : classRowIdentity(decodeClassRepeatedRow(live, context.field,context.prefixes),context.field);
  const approved = (expression || endpoint) ? context.expectedValue : context.field==='objectListIndividuals'
    ? context.expectedIndividualIri
    : context.field==='individualTextRelation'
    ? context.expectedValue
    : context.field==='individualDataFacts'
    ? individualDataFactIdentity(context.expectedValue)
    : context.field === 'associationPropertyChain'
    ? propertyChainIdentity(context.expectedValue)
    : context.field === 'associationAnnotation'
    ? classAnnotationIdentity(context.expectedValue)
    : ['associationPropertyRelation','annotationPropertySuperProperties'].includes(context.field)
    ? context.expectedValue
    : context.field === 'attributes'
      ? attributeReferenceIri(context.expectedValue)
    : context.field === 'superClasses' ? context.expectedValue
    : classRowIdentity(context.expectedValue, context.field);
  if (['attributes','associationPropertyRelation','associationAnnotation','associationPropertyChain',
      'annotationPropertySuperProperties','individualDataFacts','individualTextRelation',
      'objectListIndividuals'].includes(context.field) &&
      JSON.stringify(live.subCompartments) !== JSON.stringify(context.expectedRow?.subCompartments)) {
    throw new Error(`Compartment ${compartmentId} changed after the diagram snapshot.`);
  }
  if (context.field==='objectListIndividuals' && context.expectedRow &&
      (live.input!==context.expectedRow.input || live.value!==context.expectedRow.value ||
       JSON.stringify(live.subCompartments??null)!==JSON.stringify(context.expectedRow.subCompartments??null)))
    throw Error(`ObjectList row ${compartmentId} changed after snapshot.`);
  if (['individualDataFacts','individualTextRelation'].includes(context.field) && context.expectedRow &&
      (live.input!==context.expectedRow.input || live.value!==context.expectedRow.value))
    throw new Error(`Individual data assertion ${compartmentId} changed after snapshot.`);
  if (!current || !approved || current !== approved) {
    throw new Error(`Compartment ${compartmentId} changed since synchronization; refusing deletion.`);
  }

  const projectId = Session.get('activeProject');
  const versionId = Session.get('versionId');
  const diagramId = Session.get('activeDiagram');
  if (projectId == null || versionId == null || diagramId == null) {
    throw new Error('Active project/version/diagram is required for compartment deletion.');
  }
  if ((live.projectId != null && live.projectId !== projectId) ||
      (live.versionId != null && live.versionId !== versionId) ||
      (live.diagramId != null && live.diagramId !== diagramId)) {
    throw new Error(`Compartment ${compartmentId} belongs to another diagram or version.`);
  }

  // Signature confirmed by the OWLGrEd application (not inferred).
  return await Utilities.callMeteorMethodAsync('removeCompartment', {
    compartmentId,
    projectId,
    versionId
  });
}

// ---------------------------------------------------------------------------
// Class.SuperClasses: direct GENERALIZATION LINES (no HorizontalFork).
// A Generalization runs from subclass (startElement) to superclass
// (endElement), as in the original full importer and diagram reader.
// ---------------------------------------------------------------------------
export function directGeneralizationKey(subclassIri, superclassIri) {
  return graphicalSemanticKey('Generalization',
    graphicalSemanticKey('Class',subclassIri),
    graphicalSemanticKey('Class',superclassIri));
}

/** Never mistake a disconnected/ambiguous line for a safely absent edge. */
export function findDirectGeneralization(registry, subclassIri, superclassIri) {
  const sub = registry.findByKey(graphicalSemanticKey('Class',subclassIri));
  const sup = registry.findByKey(graphicalSemanticKey('Class',superclassIri));
  if (sub.status !== 'unique' || sup.status !== 'unique') {
    return {status:'deferred',reason:`Superclass endpoints are not unique (${sub.status}, ${sup.status})`};
  }
  if (sub.elementId === sup.elementId) {
    return {status:'deferred',reason:'Self-generalizations are not automatically drawn'};
  }
  const semanticKey = directGeneralizationKey(subclassIri,superclassIri);
  const found = registry.findByKey(semanticKey);
  if (found.status === 'ambiguous' || found.status === 'unresolved') {
    return {status:'deferred',reason:`Direct Generalization key is ${found.status}`};
  }
  // Even if the semantic index is missing a line, its endpoints reveal a
  // potential duplicate. Fork connections cannot be mixed with direct lines.
  for (const line of Object.values(registry.diagramElements)) {
    if (line?.type !== 'Line') continue;
    const connectsSub = line.startElement === sub.elementId || line.endElement === sub.elementId;
    const connectsSup = line.startElement === sup.elementId || line.endElement === sup.elementId;
    if (line.elementTypeName === 'GeneralizationToFork' && connectsSup &&
        !registry.deletedLineIds.has(line.elementId)) {
      return {status:'deferred',reason:'The superclass already has a HorizontalFork; changing its representation requires Review'};
    }
    if (line.elementTypeName === 'Generalization' && connectsSub && connectsSup &&
        (line.startElement !== sub.elementId || line.endElement !== sup.elementId ||
         found.status !== 'unique' || found.elementId !== line.elementId)) {
      return {status:'deferred',reason:'Direct Generalization is reversed, duplicate, or has no unique semantic key'};
    }
  }
  if (found.status === 'unique') {
    const line = found.graphic;
    if (!line || line.type !== 'Line' || line.elementTypeName !== 'Generalization' ||
        line.startElement !== sub.elementId || line.endElement !== sup.elementId) {
      return {status:'deferred',reason:'Generalization graphical key/endpoints mismatch'};
    }
    if (registry.deletedLineIds.has(found.elementId)) {
      return {status:'missing',sub,sup,semanticKey};
    }
    return {status:'unique',sub,sup,semanticKey,elementId:found.elementId,graphic:line};
  }
  return {status:'missing',sub,sup,semanticKey};
}

function classBoxGeometry(match) {
  const rect = match.graphic?.location;
  if (!validBoxRectangle(rect)) return null;
  return rect;
}

/** OWLGrEd insertElement wants [x1,y1,x2,y2], not a location object. */
export function generalizationPoints(source, target) {
  if (!validBoxRectangle(source) || !validBoxRectangle(target)) return null;
  const ax = source.x + source.width/2, ay = source.y + source.height/2;
  const bx = target.x + target.width/2, by = target.y + target.height/2;
  if (Math.abs(bx-ax) >= Math.abs(by-ay)) {
    return [bx >= ax ? source.x + source.width : source.x, ay,
      bx >= ax ? target.x : target.x + target.width, by];
  }
  return [ax, by >= ay ? source.y+source.height : source.y,
    bx, by >= ay ? target.y : target.y+target.height];
}

async function verifyClassBoxForGeneralization(match,registry) {
  if (match.status !== 'unique' || match.graphic?.elementTypeName !== 'Class' ||
      match.graphic?.type !== 'Box') {
    throw new Error('Cannot safely resolve a Class endpoint.');
  }
  // A newly inserted box was just persisted by Create_New_OWLGrEd_Element;
  // existing boxes are revalidated against the live Mongo record.
  if ([...registry.created.values()].includes(match.elementId)) return;
  if (typeof Elements?.findOneAsync !== 'function') {
    throw new Error('Live Elements lookup is required for Generalization endpoints.');
  }
  const live = await Elements.findOneAsync({_id:match.elementId});
  if (!live || live.type !== 'Box' || live.elementTypeId !== match.graphic.elementTypeId ||
      (live.projectId != null && live.projectId !== Session.get('activeProject')) ||
      (live.versionId != null && live.versionId !== Session.get('versionId')) ||
      (live.diagramId != null && live.diagramId !== Session.get('activeDiagram'))) {
    throw new Error(`Class endpoint ${match.elementId} changed since the diagram snapshot.`);
  }
  if (JSON.stringify(live.location) !== JSON.stringify(match.graphic.location)) {
    throw new Error(`Class endpoint ${match.elementId} has moved since synchronization.`);
  }
  // Semantic identity comes from Class.Name, not the element ID. A user may
  // rename a box after the diagram snapshot without moving or replacing it.
  const names = registry.getCompartmentRows(match.elementId,'Name');
  if (names.length !== 1 || !names[0].compartmentId ||
      typeof Compartments?.findOneAsync !== 'function') {
    throw new Error(`Class endpoint ${match.elementId} has no unique verifiable Name compartment.`);
  }
  const nameRow = names[0];
  const liveName = await Compartments.findOneAsync({_id:nameRow.compartmentId});
  if (!liveName || liveName.elementId !== match.elementId ||
      liveName.compartmentTypeId !== nameRow.compartmentTypeId ||
      (liveName.input ?? liveName.value) !== (nameRow.input ?? nameRow.value) ||
      (liveName.projectId != null && liveName.projectId !== Session.get('activeProject')) ||
      (liveName.versionId != null && liveName.versionId !== Session.get('versionId')) ||
      (liveName.diagramId != null && liveName.diagramId !== Session.get('activeDiagram'))) {
    throw new Error(`Class endpoint ${match.elementId} Name changed since synchronization.`);
  }
}

async function synchronizeVerifiedDirectLine(task, registry, context, settings, policy, beforeWrite) {
  const {action,value} = task;
  const {key,expression,subclassIri,superclassIri,individualIri,classIri,sourceId,targetId,lineId,restriction,dataValue,
    classNameCompartmentId,sharedClassName,retainedClassName} = value;
  const instance = !!individualIri;
  const anonymousInstance = instance && !!expression;
  const result = instance ? {field:task.field,action,iri:individualIri,
    representation:classNameCompartmentId?'ClassName and InstanceOf':'InstanceOf',endpointIri:classIri,
    expression:value.definition} :
    {field:task.field,action,iri:subclassIri ?? superclassIri,representation:'Generalization',expression,superclassIri};
  const deferred = reason=>({...result,status:'deferred',reason});
  if (!context?.diagramId || !activeBoxDeletionContext(context)) return deferred('The active diagram changed');
  const removal = action==='remove';
  const reviewed = removal && !!lineId && task.reviewedLineId===lineId;
  if (anonymousInstance && removal && !lineId) return deferred('The anonymous InstanceOf removal has no exact line');
  const mayRemove = policy.missingRelationships==='delete' ||
    reviewed && policy.missingRelationships==='review';
  if (!(instance ? instanceOfGraphicsVisible(settings) : graphicalSuperClassesVisible(settings)) || settings.showClasses===false ||
      classNameCompartmentId && (!reviewed || !individualTextClassVisible(settings) || policy.missingCompartmentRows==='keep') ||
      restriction && settings.showPropertyRestrictions===false || dataValue && settings.showDataProperties===false ||
      policy.updateExistingElements===false || (removal ? !mayRemove
        : policy.addNewElements===false || policy.newElementPlacement==='none' ||
          anonymousInstance && individualTextClassVisible(settings)))
    return {...result,status:'skipped',reason:`The import or sync settings preserve the existing ${result.representation} representation`};
  const live = await readExistingDiagram(context);
  const match = anonymousInstance ? savedAnonymousInstanceOfLine(live,individualIri,settings,lineId,removal?undefined:expression) :
    classNameCompartmentId ? savedMixedNamedClassAssertion(live,individualIri,classIri) :
      instance ? savedNamedInstanceOfLine(live,individualIri,classIri,retainedClassName) :
    subclassIri ? savedNamedSubclassLine(live,subclassIri,superclassIri) : savedAnonymousSubclassLine(live,key);
  if (!match || match.sourceId!==sourceId || match.targetId!==targetId || match.ambiguous || match.fork ||
      classNameCompartmentId && match.classNameCompartmentId!==classNameCompartmentId ||
      match.sharedClassName && !sharedClassName ||
      match.dependent || match.placements?.text || match.unknownRows || anonymousInstance && match.expression!==expression)
    return deferred(`An endpoint or the ${result.representation} ownership changed`);
  const retained = anonymousInstance ? [...match.retainedNamedLines,...match.retainedAnonymousLines] : [];
  // Each proposed removal starts from the same snapshot. Only subtract earlier verified removals in this sync.
  const previouslyAdded = line=>{
    const added = registry.addedAnonymousAssertions.get(line.lineId);
    return added?.sourceId===sourceId && added.targetId===line.targetId && added.expression===line.expression;
  };
  if (anonymousInstance && JSON.stringify(retained.filter(line=>removal || !previouslyAdded(line)))!==JSON.stringify([
    ...asArray(value.retainedNamedLines),
    ...asArray(value.retainedAnonymousLines).filter(line=>!registry.deletedLineIds.has(line.lineId))
  ])) return deferred('The other InstanceOf assertions changed since planning');
  if (!removal && match.lineId) return {...result,status:'preserved',elementId:match.lineId};
  if (removal && match.lineId!==lineId) return deferred(`The exact ${result.representation} changed since planning`);
  const allowAnnotations = settings[instance?'showIndividualAnnotations':'showClassAnnotations']!==false &&
    (policy.missingCompartmentRows==='delete' ||
      reviewed && value.annotated && policy.missingCompartmentRows==='review');
  if (removal && match.annotated && !allowAnnotations)
    return deferred(`The import or sync settings keep the ${result.representation} annotations`);

  const endpoints = [];
  for (const [index,id] of [sourceId,targetId,...retained.map(line=>line.targetId)].entries()) {
    const graphic = live._diagramElements[id];
    const original = registry.diagramElements[id];
    const roots = index>=2 ? (retained[index-2].expression?['Name','EquivalentClasses','Individuals']:['Name']) :
      instance && index===0 ? ['Name','ClassName'] :
      ['Name','EquivalentClasses',...(index===0 ? ['SuperClasses'] :
        anonymousInstance || classNameCompartmentId || retainedClassName ? ['Individuals'] : [])];
    const rows = live._compartmentIndex[id].all.filter(row=>roots.includes(row.name));
    if (!original || original.elementTypeId!==graphic.elementTypeId ||
        index<2 && JSON.stringify(original.location)!==JSON.stringify(graphic.location) ||
        !storedRowsMatch(roots.flatMap(root=>registry.getCompartmentRows(id,root)),rows))
      return deferred('An endpoint or its compartments changed since the diagram was read');
    endpoints.push({id,elementTypeId:graphic.elementTypeId,location:graphic.location,rows});
  }
  let payload;
  if (removal) {
    const graphic = live._diagramElements[lineId], original = registry.diagramElements[lineId];
    const rows = live._compartmentIndex[lineId].all;
    if (!original || ['type','elementTypeId','points','style','styleId','data','targetId','startElement','endElement','layoutSettings']
      .some(field=>JSON.stringify(original[field]??null)!==JSON.stringify(graphic[field]??null)) ||
        !storedRowsMatch(registry.compartmentIndex[lineId]?.all ?? [],rows))
      return deferred(`The ${result.representation} route or compartments changed since the diagram was read`);
    payload = {oldLine:{graphic,rows},allowAnnotations};
  } else {
    const points = orthogonalBoxRoute(endpoints[0].location,endpoints[1].location);
    if (!points) return deferred(`The ${result.representation} could not be routed between the existing boxes`);
    payload = {points};
    if (anonymousInstance) {
      payload.classDefinitions = Object.values(live._diagramElements).filter(graphic=>
        graphic.type==='Box' && graphic.elementTypeName==='Class').map(graphic=>({id:graphic.elementId,
        rows:live._compartmentIndex[graphic.elementId].all.filter(row=>['Name','EquivalentClasses'].includes(row.name))}));
    }
  }
  if (!activeBoxDeletionContext(context)) return deferred('The active diagram changed');
  beforeWrite();
  const method = anonymousInstance ? (removal ? 'owlgred.sync.removeReviewedAnonymousInstanceOf' :
    'owlgred.sync.addAnonymousInstanceOf') :
    sharedClassName ? 'owlgred.sync.removeReviewedMixedClassAssertionType' :
    classNameCompartmentId ? 'owlgred.sync.removeReviewedMixedClassAssertion' :
    instance ? 'owlgred.sync.removeReviewedInstanceOf' :
    subclassIri ? 'owlgred.sync.removeReviewedNamedGeneralization' : 'owlgred.sync.changeAnonymousSubclassLine';
  const outcome = await Meteor.callAsync(method,{...context,action,endpoints,...payload,
    ...(retainedClassName ? {checkTargetMembership:true} : {}),
    ...(classNameCompartmentId ? {classNameCompartmentId} : {}),
    ...(sharedClassName ? {ordinal:match.ordinal ?? 0} : {}),
    ...(anonymousInstance ? {retainedLineIds:retained.map(line=>line.lineId),
      retainedAnonymousTargetIds:match.retainedAnonymousLines.map(line=>line.targetId)} : {})});
  if (outcome?.status==='deferred') return deferred(outcome.reason);
  const {status,elementId} = outcome ?? {};
  if (status!==(removal?'removed':'added') || !elementId || removal && elementId!==lineId ||
      classNameCompartmentId && outcome.compartmentId!==classNameCompartmentId ||
      sharedClassName && typeof outcome.input!=='string')
    throw new Error(`The server did not verify the ${result.representation} edit`);
  if (removal) {
    registry.deletedLineIds.add(elementId);
    if (classNameCompartmentId) Object.assign(registry.compartmentIndex[sourceId].byId[classNameCompartmentId],
      {input:outcome.input ?? '',value:outcome.value ?? ''});
  }
  else {
    registry.serverLayoutElementIds.add(elementId);
    if (anonymousInstance) registry.addedAnonymousAssertions.set(elementId,{sourceId,targetId,expression});
  }
  return {...result,status,elementId,lineElementId:elementId,
    ...(classNameCompartmentId ? {compartmentId:classNameCompartmentId} : {})};
}

async function removeReviewedClassAxiom(task,registry,context,settings,policy,beforeWrite) {
  const {key,rows:reviewedRows,lines:reviewedLines} = task.value;
  const result = {field:task.field,iri:task.iri,action:'remove',classAxiomTitle:task.value.title};
  const defer = reason=>({...result,status:'deferred',reason});
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context)) return defer('The active diagram changed');
  const live = await readExistingDiagram(context);
  const match = matchReviewedClassAxiom(live,key,settings,policy);
  const exactIds = (expected,actual)=>JSON.stringify([...expected].sort())===JSON.stringify([...actual].sort());
  if (!match || !exactIds(reviewedRows,match.rows.map(row=>row.compartmentId)) ||
      !exactIds(reviewedLines,match.lines.map(line=>line.id)))
    return defer('A Class axiom representation changed or acquired a dependency since Review');

  const roots = ['Name','SuperClasses','EquivalentClasses','DisjointClasses'];
  const selectedRows = [];
  for (const {id,compartmentId} of match.rows) {
    const row = live._compartmentIndex[id].byId[compartmentId];
    const saved = registry.compartmentIndex[id]?.byId?.[compartmentId];
    if (!saved || !storedRowsMatch([saved],[row])) return defer('A reviewed Class compartment row changed');
    selectedRows.push({id,row});
  }
  const lines = [];
  for (const {id} of match.lines) {
    const graphic = live._diagramElements[id], saved = registry.diagramElements[id];
    const rows = live._compartmentIndex[id].all;
    if (!saved || ['type','elementTypeId','points','style','styleId','data','targetId','startElement','endElement','layoutSettings']
      .some(field=>JSON.stringify(saved[field]??null)!==JSON.stringify(graphic[field]??null)) ||
        !storedRowsMatch(registry.compartmentIndex[id]?.all ?? [],rows))
      return defer('A reviewed Class relationship or its compartments changed');
    lines.push({graphic,rows});
  }
  const endpoints = [];
  for (const id of match.endpoints) {
    const graphic = live._diagramElements[id], saved = registry.diagramElements[id];
    const rows = live._compartmentIndex[id].all.filter(row=>roots.includes(row.name));
    const identityRoots = graphic.semanticKey ? ['Name'] : ['Name','EquivalentClasses'];
    if (!saved || graphic.elementTypeId!==saved.elementTypeId || graphic.semanticKey!==saved.semanticKey ||
        !storedRowsMatch(identityRoots.flatMap(root=>registry.getCompartmentRows(id,root)),
          rows.filter(row=>identityRoots.includes(row.name))))
      return defer('A reviewed Class endpoint or its definition changed');
    endpoints.push({id,elementTypeId:graphic.elementTypeId,rows});
  }
  const adjacentTypes = ['Generalization','EquivalentClass','Disjoint','ComplementOf','Restriction',
    'AssocToFork','GeneralizationToFork','Line'];
  const adjacent = Object.values(live._diagramElements).filter(graphic=>adjacentTypes.includes(graphic.elementTypeName) &&
    [graphic.startElement,graphic.endElement,graphic.targetId].some(id=>match.endpoints.includes(id)));
  if (!activeBoxDeletionContext(context)) return defer('The active diagram changed');
  beforeWrite();
  const outcome = await Meteor.callAsync('owlgred.sync.removeReviewedClassAxiom',{
    ...context,endpoints,adjacent,selectedRows,lines,allowAnnotations:match.annotations.length>0
  });
  if (outcome?.status==='deferred') return defer(outcome.reason);
  if (outcome?.status!=='removed' || !exactIds(reviewedRows,asArray(outcome.compartmentIds)) ||
      !exactIds(reviewedLines,asArray(outcome.lineIds)))
    throw new Error('The server did not verify removal of the Class axiom');
  for (const lineId of outcome.lineIds) registry.deletedLineIds.add(lineId);
  return {...result,status:'removed',representations:match.representations,
    compartmentIds:outcome.compartmentIds,lineElementIds:outcome.lineIds};
}

async function writeReviewedClassName(task, registry, context, settings, policy, beforeWrite, prefixes) {
  const {individualIri,classIri,expression,sourceId,targetId,compartmentId,replacement,sharedClassName,retainedLines} = task.value;
  const anonymous = task.field==='classNameExpression';
  const result = {field:task.field,action:task.action,iri:individualIri,representation:'ClassName',endpointIri:classIri};
  const defer = reason=>({...result,status:'deferred',reason});
  const rules = [policy.missingRelationships,policy.missingCompartmentRows];
  if (!individualTextClassVisible(settings) || !anonymous && settings.showClasses===false || !policy.updateExistingElements ||
      !(sharedClassName || rules.includes('review')) || !rules.every(rule=>['delete','review'].includes(rule)))
    return {...result,status:'skipped',reason:'The import or sync settings keep the existing ClassName assertion'};
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context)) return defer('The active diagram changed');
  const live = await readExistingDiagram(context);
  const match = anonymous ? savedAnonymousClassNameAssertion(live,individualIri,expression,settings,!!retainedLines) :
    savedNamedClassNameAssertion(live,individualIri,classIri);
  if (!match || match.sourceId!==sourceId || match.targetId!==targetId || match.compartmentId!==compartmentId ||
      match.sharedClassName && !sharedClassName || JSON.stringify(match.retainedLines)!==JSON.stringify(retainedLines))
    return defer('The ClassName assertion or its ownership changed');
  const endpoints = [];
  const owners = [[sourceId,'ClassName']];
  if (!anonymous) owners.push([targetId,'Individuals']);
  for (const line of retainedLines ?? []) owners.push([line.targetId,'Individuals']);
  for (const [id,root] of owners) {
    const graphic = live._diagramElements[id];
    const rows = live._compartmentIndex[id].all.filter(row=>['Name',root].includes(row.name));
    if (registry.diagramElements[id]?.elementTypeId!==graphic.elementTypeId ||
        !storedRowsMatch(['Name',root].flatMap(name=>registry.getCompartmentRows(id,name)),rows))
      return defer('The ClassName assertion or its endpoint compartments changed');
    endpoints.push({id,elementTypeId:graphic.elementTypeId,location:graphic.location,rows});
  }
  if (!activeBoxDeletionContext(context)) return defer('The active diagram changed');
  const replacing = task.action==='set';
  const text = replacement && individualClassNameText(replacement,prefixes);
  if (replacing ? !text : task.action!=='remove' || replacement)
    return defer('The reviewed ClassName action or replacement expression is incomplete');
  // An older server may ignore extra arguments to the clear method.
  // Send replacement text only to a method that explicitly requires it.
  const method = replacing ? 'owlgred.sync.replaceReviewedClassName' : 'owlgred.sync.clearReviewedClassName';
  beforeWrite();
  let saved;
  try {
    saved = await Meteor.callAsync(sharedClassName?'owlgred.sync.removeReviewedClassNameType':method,
      {...context,endpoints,compartmentId,anonymous,
      ...(sharedClassName ? {ordinal:match.ordinal ?? 0} : {}),
      ...(retainedLines ? {retainedLineIds:retainedLines.map(line=>line.lineId)} : {}),
      ...(replacing ? {replacement:text} : {})});
  } catch (error) {
    if (replacing && String(error?.error)==='404')
      return defer('The ClassName Replace method is missing on the server. Install the matching server file and restart OWLGrEd.');
    throw error;
  }
  if (saved?.status==='deferred') return defer(saved.reason);
  const status = replacing?'updated':'removed';
  if (saved?.status!==status || saved.compartmentId!==compartmentId)
    throw new Error('The saved ClassName change could not be verified');
  if (sharedClassName) {
    if (typeof saved.input!=='string') throw new Error('The remaining ClassName types could not be verified');
    Object.assign(registry.compartmentIndex[sourceId].byId[compartmentId],{input:saved.input,value:saved.value});
  }
  return {...result,status,elementId:sourceId,compartmentId};
}

/** Draw one approved direct edge between existing or newly inserted Class boxes. */
export async function addDirectGeneralization(subclassIri,superclassIri,registry,
    beforeWrite = () => {}) {
  const match = findDirectGeneralization(registry,subclassIri,superclassIri);
  if (match.status === 'unique') return {status:'preserved',field:'superClasses',
    representation:'Generalization',subclassIri,superclassIri,lineElementId:match.elementId};
  if (match.status !== 'missing') return {status:'deferred',field:'superClasses',
    representation:'Generalization',subclassIri,superclassIri,reason:match.reason};
  const points = orthogonalBoxRoute(classBoxGeometry(match.sub),classBoxGeometry(match.sup));
  if (!points) return {status:'deferred',field:'superClasses',
    representation:'Generalization',subclassIri,superclassIri,
    reason:'Missing or invalid Class box geometry for new Generalization'};
  await verifyClassBoxForGeneralization(match.sub,registry);
  await verifyClassBoxForGeneralization(match.sup,registry);
  const source = registry.wrappers.get(match.sub.elementId) ||
    await registry.loadExistingElement(match.sub.elementId);
  const target = registry.wrappers.get(match.sup.elementId) ||
    await registry.loadExistingElement(match.sup.elementId);
  beforeWrite();
  const wrapper = await createTrackedSyncElement(registry, points,'Generalization',true,source,target);
  const lineElementId = wrapper?._id?.();
  if (!lineElementId) throw new Error('Generalization was inserted without a valid graphical element ID.');
  registry.created.set(match.semanticKey,lineElementId);
  registry.createdGraphics.set(match.semanticKey,{
    elementId:lineElementId,elementTypeName:'Generalization',type:'Line',
    startElement:match.sub.elementId,endElement:match.sup.elementId,points});
  registry.wrappers.set(lineElementId,wrapper);
  return {status:'added',field:'superClasses',representation:'Generalization',
    subclassIri,superclassIri,lineElementId,points};
}

// ---------------------------------------------------------------------------
// Class.SuperClasses: HORIZONTAL FORK graphics.
//
// A fork's _semanticKey includes its subclasses. We MUST NOT use that key
// to locate an existing fork after its subclass set changes. Instead match
// a UNIQUE GeneralizationToFork whose end is the named superclass, and
// validate its connected AssocToFork lines and live endpoints. AssocToFork
// is direction-independent; GeneralizationToFork remains directed.
// ---------------------------------------------------------------------------
function forkGroupOperations(tasks) {
  const groups = new Map();
  for (const task of tasks) {
    if (!isGraphicalSuperclassTask(task)) continue;
    if (typeof task.value !== 'string' || !task.value || task.value.startsWith('_:')) continue;
    let group = groups.get(task.value);
    if (!group) {
      group = {superclassIri:task.value,add:new Set(),remove:new Set()};
      groups.set(task.value,group);
    }
    if (task.action === 'add') group.add.add(task.iri);
    else if (task.action === 'remove') group.remove.add(task.iri);
  }
  return groups;
}

/** Parse the reader's Class identity, not an abbreviated visible name. */
function classIriForElementId(registry,id) {
  const g = registry.diagramElements[id];
  if (!g || g.type !== 'Box' || g.elementTypeName !== 'Class') return null;
  try {
    const parsed = JSON.parse(g.semanticKey);
    if (parsed[0] !== 'OWLGrEd' || parsed[1] !== 1 || parsed[2] !== 'Class' ||
        typeof parsed[3] !== 'string' || parsed.length !== 4) return null;
    const match = registry.findByKey(g.semanticKey);
    return match.status === 'unique' && match.elementId === id ? parsed[3] : null;
  } catch { return null; }
}

/**
 * AssocToFork is direction-independent: return the non-fork endpoint when
 * exactly one end is the specified fork, otherwise reject the connection.
 */
function forkSubclassEndpointId(line,forkId) {
  if (line.startElement === forkId && line.endElement !== forkId) return line.endElement;
  if (line.endElement === forkId && line.startElement !== forkId) return line.startElement;
  return null;
}

/** Detect existing fork by superclass attachment; return no arbitrary choices. */
export function findForkForSuperclass(registry, superclassIri) {
  if (registry.forksBySuperclass.has(superclassIri)) {
    return {status:'unique',fork:registry.forksBySuperclass.get(superclassIri)};
  }
  const sup = registry.findByKey(graphicalSemanticKey('Class',superclassIri));
  if (sup.status !== 'unique') {
    return {status:'deferred',reason:`Superclass Class box is ${sup.status}`};
  }
  const all = Object.values(registry.diagramElements);
  const attached = all.filter(e => e?.type === 'Line' &&
    e.elementTypeName === 'GeneralizationToFork' &&
    (e.startElement === sup.elementId || e.endElement === sup.elementId));
  if (attached.length > 1) {
    return {status:'deferred',reason:'Multiple GeneralizationToFork links touch this superclass'};
  }
  // A direct Generalization and a fork to the same superclass are a mixed
  // representation. Automatic migration between them is not safe.
  const direct = all.filter(e => e?.type === 'Line' &&
    e.elementTypeName === 'Generalization' && e.endElement === sup.elementId);
  if (attached.length && direct.length) {
    return {status:'deferred',reason:'Superclass has both fork and direct Generalization links'};
  }
  if (!attached.length) {
    const reversed = all.some(e => e?.type === 'Line' &&
      e.elementTypeName === 'GeneralizationToFork' && e.startElement === sup.elementId);
    if (reversed) return {status:'deferred',reason:'Reversed superclass-to-fork connection'};
    return {status:'missing',superclass:sup,direct};
  }
  const parent = attached[0];
  if (parent.endElement !== sup.elementId) {
    return {status:'deferred',reason:'GeneralizationToFork has the wrong orientation'};
  }
  const forkGraphic = registry.diagramElements[parent.startElement];
  if (!forkGraphic || forkGraphic.type !== 'Box' ||
      forkGraphic.elementTypeName !== 'HorizontalFork' ||
      !validBoxRectangle(forkGraphic.location)) {
    return {status:'deferred',reason:'GeneralizationToFork does not start at a valid HorizontalFork'};
  }
  const forkId = parent.startElement;
  const edges = all.filter(e => e?.type === 'Line' &&
    (e.startElement === forkId || e.endElement === forkId));
  // An AssocToFork is UNDIRECTED. Either Class -> fork or fork -> Class
  // encodes the same superclass membership. Its other endpoint must still
  // resolve to a unique Class; loops/extra connections are never accepted.
  if (edges.some(e => e.elementId !== parent.elementId &&
      (e.elementTypeName !== 'AssocToFork' ||
       !forkSubclassEndpointId(e,forkId)))) {
    return {status:'deferred',reason:'Fork has an unexpected or invalid connection'};
  }
  const childLines = edges.filter(e => e.elementTypeName === 'AssocToFork');
  if (!childLines.length) return {status:'deferred',reason:'Existing fork has no subclass connections'};
  const children = new Map(), lines = new Map();
  for (const e of edges) {
    if (!e.elementId || !e.elementTypeId || !Array.isArray(e.points)) {
      return {status:'deferred',reason:'Fork link lacks graphical identity, type or points'};
    }
    lines.set(e.elementId,e);
  }
  for (const line of childLines) {
    const subIri = classIriForElementId(registry,forkSubclassEndpointId(line,forkId));
    if (!subIri || subIri===superclassIri || children.has(subIri)) {
      return {status:'deferred',reason:'Fork has ambiguous or duplicate named subclass endpoints'};
    }
    children.set(subIri,line.elementId);
  }
  // Fork flags encode extra OWL axioms. Changing members can implicitly
  // change disjointness or closure; the superclass-only delta cannot approve it.
  for (const flag of ['Disjoint','Complete']) {
    const rows = registry.getCompartmentRows(parent.elementId,flag);
    if (rows.length>1 || rows.some(row=>!inactiveForkFlag(row.input) || !inactiveForkFlag(row.value))) {
      return {status:'deferred',reason:`Fork ${flag} is enabled or ambiguous; branch edits require Review`};
    }
  }
  const fork = {superclassIri,superclass:sup,elementId:forkId,
    graphic:forkGraphic,parentLineId:parent.elementId,lines,children,created:false};
  registry.forksBySuperclass.set(superclassIri,fork);
  return {status:'unique',fork};
}

async function fetchConnectedElements(elementId) {
  if (typeof Elements?.find !== 'function') {
    throw new Error('Cannot verify live connected elements for fork synchronization.');
  }
  const cursor = Elements.find({diagramId:Session.get('activeDiagram'),$or:[
    {startElement:elementId},{endElement:elementId}]});
  const records = typeof cursor?.fetchAsync === 'function' ? await cursor.fetchAsync() :
    typeof cursor?.fetch === 'function' ? cursor.fetch() : null;
  if (!Array.isArray(records)) throw new Error('Fork connected-element query returned no verifiable list.');
  return records;
}

/** Reject concurrent edits to the superclass's attachment set. */
async function verifySuperclassLinkSet(superclass,registry) {
  const id=superclass.elementId;
  const snapshot=Object.values(registry.diagramElements).filter(e=>e?.type==='Line' &&
    (e.startElement===id || e.endElement===id) &&
    !registry.deletedLineIds.has(e.elementId));
  const created=[...registry.createdGraphics.values()].filter(e=>e?.type==='Line' &&
    (e.startElement===id || e.endElement===id) &&
    !registry.deletedLineIds.has(e.elementId));
  const expected=[...snapshot,...created].map(e=>e.elementId).sort();
  const actual=(await fetchConnectedElements(id)).map(e=>e._id).sort();
  if (JSON.stringify(expected)!==JSON.stringify(actual)) {
    throw new Error(`Superclass ${id} connections changed since the diagram snapshot.`);
  }
}

function sameLocationOrPoints(live,graphic) {
  const field = graphic.type === 'Box' ? 'location' : 'points';
  return JSON.stringify(live[field]) === JSON.stringify(graphic[field]);
}

async function verifyLiveFork(fork,registry) {
  if (typeof Elements?.findOneAsync !== 'function') {
    throw new Error('Live Elements.findOneAsync is required for fork synchronization.');
  }
  const activeDiagram = Session.get('activeDiagram');
  const projectId = Session.get('activeProject');
  const versionId = Session.get('versionId');
  if (!activeDiagram || projectId == null || versionId == null) {
    throw new Error('Fork synchronization requires active diagram/project/version.');
  }
  const verify = async g => {
    const live = await Elements.findOneAsync({_id:g.elementId});
    if (!live || live.type !== g.type ||
        (g.elementTypeId && live.elementTypeId !== g.elementTypeId) ||
        (live.diagramId != null && live.diagramId !== activeDiagram) ||
        (live.projectId != null && live.projectId !== projectId) ||
        (live.versionId != null && live.versionId !== versionId) ||
        !sameLocationOrPoints(live,g) ||
        (g.type === 'Line' &&
          (g.elementTypeName === 'AssocToFork'
            ? !((live.startElement === g.startElement && live.endElement === g.endElement) ||
                (live.startElement === g.endElement && live.endElement === g.startElement))
            : (live.startElement !== g.startElement || live.endElement !== g.endElement)))) {
      throw new Error(`Fork graphical element ${g.elementId} changed since synchronization.`);
    }
  };
  await verifySuperclassLinkSet(fork.superclass,registry);
  await verify(fork.graphic);
  for (const line of fork.lines.values()) await verify(line);
  const current = await fetchConnectedElements(fork.elementId);
  const found = current.map(e=>e._id).sort();
  const expected = [...fork.lines.keys()].sort();
  if (JSON.stringify(found) !== JSON.stringify(expected)) {
    throw new Error('Fork connections changed since the snapshot or earlier sync writes.');
  }
  await verifyClassBoxForGeneralization(fork.superclass,registry);
  for (const iri of fork.children.keys()) {
    const child = registry.findByKey(graphicalSemanticKey('Class',iri));
    await verifyClassBoxForGeneralization(child,registry);
  }
}

function forkLocation(registry,subclasses,superclass,placementPolicy='near') {
  const rectangles = subclasses.map(c=>classBoxGeometry(c));
  const sup = classBoxGeometry(superclass);
  if (!sup || rectangles.some(r=>!r)) return null;
  const centers = rectangles.map(r=>({x:r.x+r.width/2,y:r.y+r.height/2}));
  const averageX = centers.reduce((n,p)=>n+p.x,0)/centers.length;
  const averageY = centers.reduce((n,p)=>n+p.y,0)/centers.length;
  const newX = placementPolicy === 'auto' ? CLASS_BOX_GRID.x + 75 :
    (averageX+sup.x+sup.width/2)/2;
  const newY = placementPolicy === 'auto' ? CLASS_BOX_GRID.y + 75 :
    (averageY+sup.y+sup.height/2)/2;
  const occupied = [
    ...Object.values(registry.diagramElements)
      .filter(e=>e?.type==='Box' && validBoxRectangle(e.location))
      .map(e=>e.location),
    ...registry.createdGraphics.values()
  ].map(g=>validBoxRectangle(g) ? g : g.location).filter(validBoxRectangle);
  // Original importer uses a 150x150 fork box. Search nearby free positions,
  // never moving any existing Class or other box.
  for (let ring=0;ring<=30;ring++) {
    for (let ix=-ring;ix<=ring;ix++) {
      for (let iy=-ring;iy<=ring;iy++) {
        if (ring && Math.max(Math.abs(ix),Math.abs(iy))!==ring) continue;
        const loc={x:Math.round(newX-75+ix*180),y:Math.round(newY-75+iy*180),
          width:150,height:150};
        if (!occupied.some(r=>collides(loc,r))) return loc;
      }
    }
  }
  return null;
}

function lineGraphic(elementId,type,startElement,endElement,points) {
  return {elementId,type:'Line',elementTypeName:type,startElement,endElement,
    points:[...points]};
}

async function createForkLink(type,source,target,registry,beforeWrite) {
  const points = orthogonalBoxRoute(source.graphic.location,target.graphic.location);
  if (!points) throw new Error(`Cannot calculate ${type} endpoints.`);
  const sourceWrapper = registry.wrappers.get(source.elementId) ||
    await registry.loadExistingElement(source.elementId);
  const targetWrapper = registry.wrappers.get(target.elementId) ||
    await registry.loadExistingElement(target.elementId);
  beforeWrite();
  const wrapper = await createTrackedSyncElement(registry, points,type,true,sourceWrapper,targetWrapper);
  const elementId = wrapper?._id?.();
  if (!elementId) throw new Error(`${type} inserted without a valid graphical ID.`);
  registry.wrappers.set(elementId,wrapper);
  const graphic = lineGraphic(elementId,type,source.elementId,target.elementId,points);
  registry.createdGraphics.set(graphicalSemanticKey(type,source.elementId,target.elementId),graphic);
  return graphic;
}

async function createNewFork(superclassIri,subIris,registry,beforeWrite,placementPolicy='near') {
  const sup = registry.findByKey(graphicalSemanticKey('Class',superclassIri));
  const subs = subIris.map(iri=>registry.findByKey(graphicalSemanticKey('Class',iri)));
  if (sup.status !== 'unique' || subs.some(c=>c.status!=='unique') ||
      subs.some(c=>c.elementId===sup.elementId) ||
      new Set(subs.map(c=>c.elementId)).size!==subs.length) {
    return {status:'deferred',reason:'New fork has missing, duplicated or self Class endpoints'};
  }
  const location = forkLocation(registry,subs,sup,placementPolicy);
  if (!location) return {status:'deferred',reason:'No safe new HorizontalFork location'};
  await verifyClassBoxForGeneralization(sup,registry);
  await verifySuperclassLinkSet(sup,registry);
  for (const child of subs) await verifyClassBoxForGeneralization(child,registry);
  beforeWrite();
  const wrapper = await createTrackedSyncElement(registry, location,'HorizontalFork',false);
  const elementId = wrapper?._id?.();
  if (!elementId) throw new Error('HorizontalFork inserted without a graphical ID.');
  const graphic={elementId,elementTypeName:'HorizontalFork',type:'Box',location};
  registry.wrappers.set(elementId,wrapper);
  const key=graphicalSemanticKey('HorizontalFork',
    graphicalSemanticKey('Class',superclassIri),
    ...subIris.map(iri=>graphicalSemanticKey('Class',iri)).sort());
  registry.created.set(key,elementId);
  registry.createdGraphics.set(key,graphic);
  const fork={superclassIri,superclass:sup,elementId,graphic,
    parentLineId:null,lines:new Map(),children:new Map(),created:true};
  registry.forksBySuperclass.set(superclassIri,fork);
  // Parent connector first, then one child connector for each approved edge.
  const parent = await createForkLink('GeneralizationToFork',{elementId,graphic},sup,registry,beforeWrite);
  fork.lines.set(parent.elementId,parent);
  fork.parentLineId=parent.elementId;
  const applied = [{status:'created',field:'superClasses',representation:'HorizontalFork',
    superclassIri,forkElementId:elementId,parentLineId:parent.elementId,location}];
  for (let i=0;i<subs.length;i++) {
    const line = await createForkLink('AssocToFork',subs[i],{elementId,graphic},registry,beforeWrite);
    fork.lines.set(line.elementId,line);
    fork.children.set(subIris[i],line.elementId);
    applied.push({status:'added',field:'superClasses',representation:'AssocToFork',
      subclassIri:subIris[i],superclassIri,forkElementId:elementId,lineElementId:line.elementId});
  }
  return {status:'created',applied};
}

const inactiveForkFlag = value => value == null || value===false || value===0 ||
  typeof value==='string' && /^(false|0)?$/i.test(value.trim());

async function readSyncNamedEndpoints(iris, registry, context, prefixes, kind='Class') {
  const endpoints = [];
  const resolveName = kind==='Individual' ? resolveGraphicalName : resolveSuperclassIri;
  let fresh;
  for (const iri of iris) {
    const {status,elementId,graphic} = registry.findByKey(graphicalSemanticKey(kind,iri));
    if (status!=='unique') return null;
    let rows = registry.getCompartmentRows(elementId,'Name');
    let endpoint = graphic;
    if (!rows.length && [...registry.created.values()].includes(elementId)) {
      fresh ??= await readExistingDiagram({...context,axiomAnnotationsOnly:true});
      endpoint = fresh._diagramElements[elementId];
      rows = asArray(fresh._compartmentIndex[elementId]?.all).filter(row=>row.name==='Name');
    }
    if (!endpoint || rows.length!==1 ||
        resolveName(rows[0].input??rows[0].value,prefixes)!==iri)
      return null;
    endpoints.push({graphic:endpoint,name:rows[0]});
  }
  return endpoints;
}

async function changeExistingForkBranch(action,fork,subclassIri,registry,beforeWrite,route,allowAnnotations=false) {
  const context = registry.axiomRemoval?.context;
  if (!activeBoxDeletionContext(context)) return {status:'deferred',reason:'The active diagram or project version changed'};
  const classIris = new Set([fork.superclassIri,...fork.children.keys(),subclassIri]);
  const classes = await readSyncNamedEndpoints(classIris,registry,context,registry.axiomRemoval.prefixes);
  if (!classes) return {status:'deferred',reason:'The fork Class endpoints are no longer uniquely named'};
  const subclassId = registry.findByKey(graphicalSemanticKey('Class',subclassIri)).elementId;
  const lineId = fork.children.get(subclassIri);
  const rows = registry.compartmentIndex[lineId]?.all ?? [];
  beforeWrite();
  return await Meteor.callAsync('owlgred.sync.changeHorizontalForkBranch',{
    ...context,action,fork:fork.graphic,parentLineId:fork.parentLineId,edges:[...fork.lines.values()],
    classes,subclassId,lineId,route,rows,allowAnnotations
  });
}

// A wide fork's nearest attachment can be far from its center. Use the
// child's centerline where it crosses the bar, with a bend outside the boxes
// if the child is beyond the end of the bar.
function forkBranchPoints(sub, fork, vertical) {
  if (!validBoxRectangle(sub) || !validBoxRectangle(fork)) return null;
  const swap = ({x,y,width,height})=>({x:y,y:x,width:height,height:width});
  const from = vertical ? swap(sub) : sub, to = vertical ? swap(fork) : fork;
  const above = from.y+from.height<to.y, below = from.y>to.y+to.height;
  if (!above && !below) return orthogonalBoxRoute(sub,fork);
  const sx=Math.round(from.x+from.width/2);
  const tx=Math.round(Math.max(to.x+2,Math.min(to.x+Math.max(2,to.width-2),sx)));
  const sy=Math.round(above ? from.y+from.height : from.y);
  const ty=Math.round(above ? to.y : to.y+to.height);
  const mid=Math.round((sy+ty)/2);
  if (sy===ty || (sx!==tx && (mid===sy || mid===ty))) return orthogonalBoxRoute(sub,fork);
  const points=sx===tx ? [sx,sy,tx,ty] : [sx,sy,sx,mid,tx,mid,tx,ty];
  return vertical ? points.map((_,i)=>points[i^1]) : points;
}

async function appendForkSubclass(fork,subclassIri,registry,beforeWrite) {
  if (fork.children.has(subclassIri)) return {status:'preserved',field:'superClasses',
    representation:'AssocToFork',subclassIri,superclassIri:fork.superclassIri,
    lineElementId:fork.children.get(subclassIri)};
  const sub = registry.findByKey(graphicalSemanticKey('Class',subclassIri));
  if (sub.status !== 'unique' || sub.elementId === fork.superclass.elementId) {
    return {status:'deferred',reason:`Subclass ${subclassIri} is not a distinct, unique Class`};
  }
  try {
    await verifyLiveFork(fork,registry);
    await verifyClassBoxForGeneralization(sub,registry);
  } catch (error) {
    return {status:'deferred',reason:error.message};
  }
  let line;
  if (fork.created) {
    line = await createForkLink('AssocToFork',sub,{elementId:fork.elementId,graphic:fork.graphic},registry,beforeWrite);
  } else {
    const elements = registry.editor?.getElements?.();
    const readElement = id => elements instanceof Map ? elements.get(id) : elements?.[id];
    const source = renderedBoxBounds(sub.graphic,readElement(sub.elementId));
    const target = renderedBoxBounds(fork.graphic,readElement(fork.elementId));
    const vertical = fork.graphic.style?.elementStyle?.shape==='VerticalLine';
    const points = forkBranchPoints(source,target,vertical);
    if (!points) return {status:'deferred',reason:'No valid orthogonal route from the Class to the HorizontalFork'};
    const outcome = await changeExistingForkBranch('add',fork,subclassIri,registry,beforeWrite,{source,target,points});
    if (outcome?.status!=='added') return outcome ?? {status:'deferred',reason:'The fork branch was not confirmed'};
    line = outcome.graphic;
    if (!line?.elementId) throw new Error('AssocToFork was inserted without a confirmed graphical ID');
    registry.serverLayoutElementIds.add(line.elementId);
    registry.createdGraphics.set(graphicalSemanticKey('AssocToFork',sub.elementId,fork.elementId),line);
  }
  fork.lines.set(line.elementId,line);
  fork.children.set(subclassIri,line.elementId);
  return {status:'added',field:'superClasses',representation:'AssocToFork',
    superclassIri:fork.superclassIri,subclassIri,forkElementId:fork.elementId,
    lineElementId:line.elementId};
}

// A relationship deletion consumes the annotation rows on that exact
// owner. A surviving LinkObject role keeps its own Annotation root.
async function annotationsForRelationshipRemoval(registry, id, roots, allowedFields, kind, key = [], reviewed = false) {
  const roleEdits = registry.linkObjectMutations?.get(id);
  const snapshot = (registry.compartmentIndex[id]?.all || [])
    .filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId))
    .map(row=>({...row,...roleEdits?.editedRoots?.get(row.compartmentId)}));
  if (roleEdits?.addedRoots) snapshot.push(...roleEdits.addedRoots.values());
  const live = await Compartments.find({elementId:id}).fetchAsync();
  const names = new Map(snapshot.map(row=>[row.compartmentId,row.name]));
  if (!storedRowsMatch(snapshot,live.map(row=>storedRowSnapshot(row,names.get(row._id)))))
    return {reason:'Relationship compartments changed since the diagram was read'};
  if (snapshot.some(row=>!allowedFields.includes(row.name) && !roots.includes(row.name)))
    return {reason:'The relationship has unrelated compartment data'};
  const rows = snapshot.filter(row=>roots.includes(row.name) && !emptyConfiguredAxiomRow(row,row.name));
  const options = registry.axiomRemoval;
  const visible = settings => kind==='SubDataPropertyOf' ? false : kind==='SameAsIndivids'
    ? individualGraphVisible(OWL_IRI+'sameAs',settings) && settings.showIndividualAnnotations!==false
    : configuredAxiomVisibility[kind](settings,key);
  if (rows.length && (!options || options.policy.missingCompartmentRows!=='delete' &&
      !(reviewed && options.policy.missingCompartmentRows==='review') || !visible(options.settings)))
    return {reason:'The import or sync parameters keep the relationship annotations'};
  if (rows.some(row=>!readConfiguredAxiomRow(row,row.name,options?.prefixes ?? {})))
    return {reason:'The relationship has unrecognized Annotation rows'};
  return {rows};
}

async function deleteForkSubclass(fork,subclassIri,registry,beforeWrite,deleteLine) {
  const lineId=fork.children.get(subclassIri);
  if (!lineId) return {status:'deferred',reason:`No unique AssocToFork for ${subclassIri}`};
  if (fork.children.size <= 2) return {status:'deferred',
    reason:'Removing this branch would leave fewer than two subclasses on the HorizontalFork; Review keeps the branch'};
  try { await verifyLiveFork(fork,registry); }
  catch (error) { return {status:'deferred',reason:error.message}; }
  const annotations = await annotationsForRelationshipRemoval(registry,lineId,
    ['Annotation'],[],'SubClassOf');
  if (annotations.reason) return {status:'deferred',reason:annotations.reason};
  const dependencies=await fetchConnectedElements(lineId);
  if (dependencies.length) return {status:'deferred',reason:'The AssocToFork branch has graphical attachments; Review keeps it'};
  if (deleteLine) {
    beforeWrite();
    const result = await deleteLine({elements:[lineId],elementNames:['AssocToFork'],diagramId:Session.get('activeDiagram')});
    if (result===false || await Elements.findOneAsync({_id:lineId}))
      return {status:'deferred',reason:'AssocToFork deletion could not be verified'};
  } else {
    const result = await changeExistingForkBranch('remove',fork,subclassIri,registry,beforeWrite,
      undefined,annotations.rows.length>0);
    if (result?.status!=='removed') return result ?? {status:'deferred',reason:'The branch removal was not confirmed'};
  }
  registry.deletedLineIds.add(lineId);
  fork.children.delete(subclassIri);
  fork.lines.delete(lineId);
  return {status:'removed',field:'superClasses',representation:'AssocToFork',
    superclassIri:fork.superclassIri,subclassIri,forkElementId:fork.elementId,
    lineElementId:lineId};
}

async function synchronizeForkDefinition(task,registry,context,settings,policy,prefixes,placed,beforeWrite) {
  const {iri,old,after,reviewed,forkReview,reviewedBranchRemoval}=task;
  const base={field:task.field,iri,members:after.members,representation:'HorizontalFork',
    ...(forkReview ? {forkReview} : {})};
  const defer=reason=>({...base,status:'deferred',reason});
  if (!context?.diagramId || !activeBoxDeletionContext(context) || !forkSuperClassesVisible(settings))
    return defer('The active diagram or fork display settings changed');
  const all=Object.values(registry.diagramElements);
  const rows=id=>registry.compartmentIndex[id]?.all ?? [];
  const snapshot=graphic=>graphic && {graphic,rows:rows(graphic.elementId)};
  const members=after.members;
  const sup=registry.findByKey(graphicalSemanticKey('Class',iri));
  if (sup.status!=='unique') return defer('The fork superclass is missing or ambiguous');
  const direct=all.filter(line=>line.elementTypeName==='Generalization' && line.endElement===sup.elementId);
  if (old && direct.length) return defer('Mixed direct and fork subclass graphics require Review');
  if (direct.length && policy.missingRelationships!=='delete')
    return defer('Converting direct lines to a fork requires Delete for missing relationships');
  const directMembers=direct.map(line=>classIriForElementId(registry,line.startElement));
  if (directMembers.some(name=>!name || !members.includes(name)) || new Set(directMembers).size!==directMembers.length)
    return defer('Existing Generalizations do not have exact retained Class endpoints');
  const iris=new Set([iri,...(old?.members ?? []),...members]);
  const endpoints=await readSyncNamedEndpoints(iris,registry,context,prefixes);
  if (!endpoints) return defer('A Class fork endpoint could not be verified');
  const byIri=new Map([...iris].map((name,index)=>[name,endpoints[index].graphic]));
  const payload={...context,superclassId:sup.elementId,classes:endpoints,members:members.map(name=>byIri.get(name).elementId),
    disjoint:after.disjoint,complete:after.complete,direct:direct.map(snapshot),
    allowRemovingAnnotations:settings.showClassAnnotations!==false &&
      (policy.missingCompartmentRows==='delete' || reviewed && policy.missingCompartmentRows==='review' &&
        forkReview?.annotations.length>0),
    allowRemovingRelationships:policy.missingRelationships==='delete' || reviewed && policy.missingRelationships==='review',
    allowClearingFlags:policy.missingCompartmentRows==='delete' || reviewed && policy.missingCompartmentRows==='review'};
  if (reviewed) {
    if (!old || !forkReview || policy.missingRelationships==='keep' || after.disjointTransfer ||
        after.retireEquivalentId || after.retireDisjointId || settings.showSubclassesType_text===true ||
        (old.complete || after.complete) && (settings.showEquivalentClasses===false || settings.showEquivalentClassesType_graph===false) ||
        (old.disjoint || after.disjoint) && (settings.showDisjointClasses===false ||
          settings.showDisjointClassesType_graph===false || settings.showDisjointClassesMarkAtForks===false))
      return defer('The import or sync parameters keep the existing fork definition');
    payload.reviewed = true;
    payload.reviewedBranchRemoval = reviewedBranchRemoval===true;
    payload.subclassRows = old.members.filter(name=>members.length<2 || !members.includes(name)).map(name=>{
      const id = byIri.get(name).elementId;
      return {id,rows:rows(id).filter(row=>row.name==='SuperClasses')};
    });
  }
  if (after.retireEquivalentId) {
    payload.retireEquivalent=rows(sup.elementId).find(row=>row.compartmentId===after.retireEquivalentId);
    if (!payload.retireEquivalent) return defer('The textual equivalent-union row changed');
  }
  if (after.retireDisjointId) {
    const graphic=registry.diagramElements[after.retireDisjointId];
    if (!graphic || graphic.semanticKeyStatus!=='unique') return defer('The standalone disjointness owner is ambiguous');
    payload.retireDisjoint={owner:snapshot(graphic),connectors:graphic.type==='Box'
      ? all.filter(line=>line.startElement===graphic.elementId || line.endElement===graphic.elementId).map(snapshot) : []};
  }
  if (after.disjointTransfer==='group') {
    const location=classGraphPosition(registry,members,placed);
    if (!location) return defer('No space for the replacement DisjointClasses group');
    payload.replacementDisjoint={location,routes:members.map(name=>({endElement:byIri.get(name).elementId,
      points:orthogonalBoxRoute(location,byIri.get(name).location)})),kind:'group'};
  } else if (after.disjointTransfer==='lines') {
    payload.replacementDisjoint={kind:'lines',routes:members.flatMap((first,index)=>members.slice(index+1).map(second=>({
      startElement:byIri.get(first).elementId,endElement:byIri.get(second).elementId,
      points:orthogonalBoxRoute(byIri.get(first).location,byIri.get(second).location)})))};
  }
  const adding=members.some(name=>!old?.members.includes(name));
  if ((old || direct.length || after.retireDisjointId || after.retireEquivalentId) && policy.updateExistingElements===false ||
      (adding || members.length===1 || after.disjointTransfer) &&
      (policy.addNewElements===false || policy.newElementPlacement==='none'))
    return defer('The sync parameters preserve the existing fork definition');
  if (old) {
    const fork=registry.diagramElements[old.forkId], parent=registry.diagramElements[old.parentLineId];
    if (!fork || !parent) return defer('The reviewed fork has no exact graphical owner');
    payload.old={fork:snapshot(fork),parent:snapshot(parent),branches:all.filter(line=>line.elementTypeName==='AssocToFork' &&
      (line.startElement===fork.elementId || line.endElement===fork.elementId)).map(snapshot),
      disjoint:old.disjoint,complete:old.complete};
  }
  if (members.length>=2) {
    const fork=payload.old?.fork.graphic;
    const slot=fork?.location ?? forkLocation(registry,members.map(name=>({graphic:byIri.get(name)})),
      {graphic:byIri.get(iri)},policy.newElementPlacement);
    if (!slot) return defer('No free HorizontalFork placement was available');
    // The default HorizontalLine shape renders at a maximum height of six pixels.
    const location=fork ? slot : {...slot,y:slot.y+(slot.height-6)/2,height:6};
    payload.location=location;
    payload.parentPoints=old ? null : orthogonalBoxRoute(location,byIri.get(iri).location);
    payload.routes=members.filter(name=>!old?.members.includes(name)).map(name=>({
      id:byIri.get(name).elementId,points:forkBranchPoints(byIri.get(name).location,location,
        fork?.style?.elementStyle?.shape==='VerticalLine')}));
    if ((!old && !payload.parentPoints) || payload.routes.some(route=>!route.points))
      return defer('An orthogonal route for the fork could not be computed');
  } else if (members.length===1) {
    payload.replacementPoints=orthogonalBoxRoute(byIri.get(members[0]).location,byIri.get(iri).location);
    if (!payload.replacementPoints) return defer('An orthogonal replacement Generalization route could not be computed');
  }
  if (!activeBoxDeletionContext(context)) return defer('The active diagram changed');
  beforeWrite();
  const result=await Meteor.callAsync('owlgred.sync.changeHorizontalForkDefinition',payload);
  if (result?.status==='deferred') return defer(result.reason);
  if (result?.status!=='updated' || !Array.isArray(result.added) || !Array.isArray(result.removed))
    throw new Error('The server did not confirm the whole fork definition');
  result.added.forEach(id=>registry.serverLayoutElementIds.add(id));
  result.removed.forEach(id=>registry.deletedLineIds.add(id));
  if (payload.replacementDisjoint?.location) placed.push(payload.replacementDisjoint.location);
  if (old) registry.forksBySuperclass.delete(iri);
  return {...base,status:reviewedBranchRemoval || reviewed && after.members.length===0 ? 'removed' : 'updated',
    disjoint:after.disjoint,complete:after.complete,
    elementId:result.elementId,addedBranches:asArray(result.branches).map(branch=>({...branch,
      iri:[...byIri].find(([,graphic])=>graphic.elementId===branch.classId)?.[0]}))};
}

/** Apply each approved superclass delta to the fork selected by the superclass. */
export async function synchronizeForkSuperclassGroup(group,action,registry,
    beforeWrite=()=>{},deleteLine=null,placementPolicy='near') {
  const applied=[],skipped=[],deferred=[];
  if (action !== 'add' && action !== 'remove') throw new TypeError('Expected fork add/remove pass');
  const result=findForkForSuperclass(registry,group.superclassIri);
  const items=[...group[action]].sort();
  if (result.status === 'deferred') {
    for (const subclassIri of items) deferred.push({status:'deferred',
      representation:'HorizontalFork',field:'superClasses',subclassIri,
      superclassIri:group.superclassIri,reason:result.reason});
    return {applied,skipped,deferred};
  }
  if (result.status === 'missing') {
    if (action === 'add' && placementPolicy === 'none') {
      for (const subclassIri of items) deferred.push({status:'deferred',
        field:'superClasses',representation:'HorizontalFork',subclassIri,
        superclassIri:group.superclassIri,
        reason:'newElementPlacement=none: no new fork or Generalization may be placed'});
      return {applied,skipped,deferred};
    }
    // A group that needs direct-to-fork migration must not apply unrelated
    // removal tasks in a later phase: we would otherwise lose the old line
    // without drawing its approved replacement.
    if (action === 'remove' && group.add.size && result.direct.length) {
      for (const subclassIri of items) deferred.push({status:'deferred',
        field:'superClasses',representation:'HorizontalFork',subclassIri,
        superclassIri:group.superclassIri,
        reason:'Removal withheld until direct-to-fork migration can be completed atomically'});
      return {applied,skipped,deferred};
    }
    // Original importer uses a direct Generalization for one child. We do not
    // silently migrate existing direct Generalizations into a fork: removing
    // and recreating lines could lose bend points, IDs, flags and history.
    if (action === 'add' && result.direct.length) {
      for (const subclassIri of items) deferred.push({status:'deferred',
        field:'superClasses',representation:'HorizontalFork',subclassIri,
        superclassIri:group.superclassIri,
        reason:'Existing direct Generalization requires explicit direct-to-fork migration'});
    } else if (action === 'add' && items.length >= 2) {
      const made=await createNewFork(group.superclassIri,items,registry,beforeWrite,placementPolicy);
      if (made.status==='created') applied.push(...made.applied);
      else for (const subclassIri of items) deferred.push({...made,
        representation:'HorizontalFork',field:'superClasses',subclassIri,
        superclassIri:group.superclassIri});
    } else {
      for (const subclassIri of items) {
        const result = action === 'add'
          ? await addDirectGeneralization(subclassIri,group.superclassIri,registry,beforeWrite)
          : await removeDirectGeneralization(subclassIri,group.superclassIri,registry,beforeWrite,deleteLine);
        if (result.status==='added' || result.status==='removed') applied.push(result);
        else if (result.status==='preserved') skipped.push(result);
        else deferred.push(result);
      }
    }
    return {applied,skipped,deferred};
  }
  const fork=result.fork;
  const policy = registry.axiomRemoval?.policy;
  const removing = action==='remove' && items.filter(iri=>fork.children.has(iri)).length;
  const reason = policy?.updateExistingElements===false ? 'Sync parameters keep existing HorizontalForks' :
    action==='add' && placementPolicy==='none' ? 'Sync parameters disable new branch placement' :
    removing && fork.children.size-removing<2 ? 'The requested removals would leave fewer than two subclasses; Review keeps the branches' : null;
  for (const subclassIri of items) {
    const item = reason ? {status:'deferred',reason} : action==='add'
      ? await appendForkSubclass(fork,subclassIri,registry,beforeWrite)
      : await deleteForkSubclass(fork,subclassIri,registry,beforeWrite,deleteLine);
    if (item.status==='added' || item.status==='removed') applied.push(item);
    else if (item.status==='preserved') skipped.push(item);
    else deferred.push({...item,field:'superClasses',representation:'HorizontalFork',
      subclassIri,superclassIri:group.superclassIri});
  }
  return {applied,skipped,deferred};
}

/**
 * Delete only one live, uniquely identified Generalization line. Never
 * delete Class boxes, attached forks, or unrelated elements. The user's
 * missingRelationships policy has already approved this exact semantic edge.
 */
export async function removeDirectGeneralization(subclassIri,superclassIri,registry,
    beforeWrite = () => {},deleteLine = null) {
  const match = findDirectGeneralization(registry,subclassIri,superclassIri);
  if (match.status !== 'unique') return {status:'deferred',field:'superClasses',
    representation:'Generalization',subclassIri,superclassIri,
    reason:match.reason || `Expected one Generalization line, found ${match.status}`};
  if (typeof Elements?.findOneAsync !== 'function' || typeof Elements?.find !== 'function') {
    throw new Error('Live Elements lookup and connected-element checks are required for line deletion.');
  }
  const live = await Elements.findOneAsync({_id:match.elementId});
  if (!live || live.type !== 'Line' || live.elementTypeId !== match.graphic.elementTypeId ||
      live.startElement !== match.sub.elementId || live.endElement !== match.sup.elementId ||
      (live.projectId != null && live.projectId !== Session.get('activeProject')) ||
      (live.versionId != null && live.versionId !== Session.get('versionId')) ||
      (live.diagramId != null && live.diagramId !== Session.get('activeDiagram')) ||
      JSON.stringify(live.points) !== JSON.stringify(match.graphic.points)) {
    throw new Error(`Generalization ${match.elementId} changed since the diagram snapshot.`);
  }
  await verifyClassBoxForGeneralization(match.sub,registry);
  await verifyClassBoxForGeneralization(match.sup,registry);
  const annotations = await annotationsForRelationshipRemoval(registry,match.elementId,
    ['Annotation'],[],'SubClassOf');
  if (annotations.reason) return {status:'deferred',field:'superClasses',reason:annotations.reason};
  const cursor = Elements.find({diagramId:Session.get('activeDiagram'),$or:[
    {startElement:match.elementId},{endElement:match.elementId}]});
  const dependent = typeof cursor?.fetchAsync === 'function' ? await cursor.fetchAsync() :
    typeof cursor?.fetch === 'function' ? cursor.fetch() : null;
  if (!Array.isArray(dependent) || dependent.length) {
    throw new Error(`Generalization ${match.elementId} has unchecked or attached graphical elements.`);
  }
  beforeWrite();
  const result = deleteLine
    ? await deleteLine({elements:[match.elementId],elementNames:['Generalization'],
        diagramId:Session.get('activeDiagram')})
    : await callDeleteElementsMethod({elements:[match.elementId],
        elementNames:['Generalization'],diagramId:Session.get('activeDiagram')});
  if (result === false) throw new Error(`Generalization deletion rejected: ${match.elementId}`);
  registry.deletedLineIds.add(match.elementId);
  return {status:'removed',field:'superClasses',representation:'Generalization',
    subclassIri,superclassIri,lineElementId:match.elementId};
}

/** Low-level access to the existing element deletion service for relation edits. */
export async function callDeleteElementsMethod({ elements, elementNames, diagramId } = {}) {
  if (!Array.isArray(elements) || !elements.length ||
      elements.some(id => typeof id !== 'string' || !id) ||
      new Set(elements).size !== elements.length ||
      !Array.isArray(elementNames) || elementNames.length !== elements.length) {
    throw new Error('deleteElements requires distinct element IDs and matching elementNames.');
  }
  const activeDiagram = Session.get('activeDiagram');
  const projectId = Session.get('activeProject');
  const versionId = Session.get('versionId');
  if (!activeDiagram || diagramId !== activeDiagram ||
      projectId == null || versionId == null) {
    throw new Error('deleteElements requires the current active diagram/project/version.');
  }
  return Utilities.callMeteorMethodAsync('deleteElements', {
    elements: [...elements],
    elementNames: [...elementNames],
    diagramId,
    projectId,
    versionId
  });
}

/** Match an approved Class row exactly, then remove its persisted root ID. */
export async function removeClassRow(task, registry, prefixes, removeCompartment = removeCompartmentViaMeteor) {
  const found = findExistingClassRow(registry,task.target.elementId,task.field,task.value,prefixes);
  if (found.status !== 'unique') return {status:'deferred',field:task.field,
    reason:found.reason || found.status,elementId:task.target.elementId};
  const result = await removeCompartment(found.compartmentId, {
    elementId:task.target.elementId, compartmentType:classRowType(task.field),
    compartmentTypeId: found.row.compartmentTypeId || null,
    field:task.field, expectedValue:task.value, prefixes, expectedRow:found.row, nestedType:classRowType(task.field)
  });
  if (result === false) throw new Error(`Deletion was rejected for ${found.compartmentId}`);
  registry.deletedCompartmentIds.add(found.compartmentId);
  return {status:'removed',field:task.field,elementId:task.target.elementId,
    compartmentId:found.compartmentId};
}

/** Apply the approved changes to one existing Class.Keys list. Confirm every
 * inserted key before deleting any old row, and leave the other rows intact. */
async function updateClassKeys(tasks,registry,prefixes,beforeWrite,removeCompartment,createdWrapper) {
  const {iri,target:{elementId}} = tasks[0];
  const base = {iri,field:'keys',elementId};
  const defer = reason=>[{...base,status:'deferred',reason}];
  const owner = registry.findByKey(graphicalSemanticKey('Class',iri));
  if (owner.status!=='unique' || owner.elementId!==elementId) return defer('The Class key owner changed');
  const scope = {diagramId:Session.get('activeDiagram'),projectId:Session.get('activeProject'),versionId:Session.get('versionId')};
  if (Object.values(scope).some(value=>value==null)) return defer('No active diagram for the Class key');
  const active = ()=>scope.diagramId===Session.get('activeDiagram') && scope.projectId===Session.get('activeProject') &&
    scope.versionId===Session.get('versionId');
  try { await verifyClassBoxForGeneralization(owner,registry); }
  catch (error) { return defer(error.message); }
  const live = await Elements.findOneAsync({_id:elementId});
  if (!live || live.type!=='Box') return defer('The Class box could not be verified');
  if (!createdWrapper) {
    const names = await verifyNamedBoxCompartmentRoots(registry,elementId,['Name']);
    if (names.status!=='ok') return defer(names.reason);
  }
  const type = await CompartmentTypes.findOneAsync({name:'Keys',elementTypeId:live.elementTypeId});
  if (!type?._id) return defer('This Class box has no Keys compartment');
  const readRows = async () => {
    const rows = await Compartments.find({elementId,compartmentTypeId:type._id}).fetchAsync();
    if (rows.some(row=>Object.entries(scope).some(([key,value])=>row[key]!=null && row[key]!==value)))
      throw Error('A key row is outside the active project version');
    return rows.map(row=>storedRowSnapshot(row,'Keys'));
  };
  const current = await readRows();
  const expected = createdWrapper ? current : [...registry.getCompartmentRows(elementId,'Keys')];
  if (!storedRowsMatch(expected,current)) return defer('The Keys rows changed since the diagram was read');
  for (const task of tasks) {
    const found = findExistingClassRow(registry,elementId,'keys',task.value,prefixes);
    if (found.status!==(task.action==='remove'?'unique':'missing'))
      return defer(found.reason || 'The approved key row no longer matches');
  }
  const additions = tasks.filter(task=>task.action==='add');
  // Validate all property names before the first write.
  const cells = additions.map(task=>serializeClassRowForOWLGrEd('keys',task.value,prefixes));
  const outcomes = [];
  if (additions.length) {
    const wrapper = createdWrapper ?? await registry.loadExistingElement(elementId);
    for (const [index,task] of additions.entries()) {
      if (!active()) throw Error('The active diagram changed');
      beforeWrite();
      await wrapper.addCompartmentSubCompartments2('Keys',cells[index]);
      const rows = await readRows();
      const ids = new Set(expected.map(row=>row.compartmentId));
      const inserted = rows.filter(row=>!ids.has(row.compartmentId));
      if (inserted.length!==1 || !storedRowsMatch(expected,rows.filter(row=>ids.has(row.compartmentId))) ||
          classKeyIdentity(decodeClassRepeatedRow(inserted[0],'keys',prefixes))!==classKeyIdentity(task.value))
        throw Error('The new key could not be verified. Existing keys were kept.');
      expected.push(inserted[0]);
      outcomes.push({...base,status:'added',compartmentId:inserted[0].compartmentId,value:task.value});
    }
    await wrapper.setHorizontalLine?.('HorizontalLine5');
  }
  const removals = tasks.filter(task=>task.action==='remove');
  if (removals.length) {
    await verifyClassBoxForGeneralization(owner,registry);
    if (!storedRowsMatch(expected,await readRows())) throw Error('The Keys rows changed before removal');
  }
  for (const task of removals) {
    if (!active()) throw Error('The active diagram changed');
    beforeWrite();
    const outcome = await removeClassRow(task,registry,prefixes,removeCompartment);
    if (outcome.status!=='removed' || await Compartments.findOneAsync({_id:outcome.compartmentId}))
      throw Error('The old key removal could not be verified');
    outcomes.push({...base,...outcome});
  }
  return outcomes;
}

// ---------------------------------------------------------------------------
// Object properties as Association lines - Name and explicit inverse NameInv.
// Identity is (FULL property IRI, ORDERED domain Class, ORDERED range Class),
// NEVER property IRI alone or an unordered endpoint pair. Only one existing
// Association line with exact Name/endpoints may be matched for a write.
// Explicit inverse pairs may share a line when both Class pairings are reversed;
// two separately drawn existing lines are NOT automatically merged.
// ---------------------------------------------------------------------------
export function associationOccurrenceKey(propertyIri,domainIri,rangeIri) {
  return graphicalSemanticKey('Association',propertyIri,null,
    graphicalSemanticKey('Class',domainIri),graphicalSemanticKey('Class',rangeIri));
}

function associationOccurrenceId({propertyIri,domainIri,rangeIri}) {
  return JSON.stringify([propertyIri,domainIri,rangeIri]);
}

function associationSnapshotField(registry,elementId,field) {
  const rows=registry.getCompartmentRows(elementId,field);
  if (rows.length>1) return {status:'ambiguous',row:null,name:null};
  if (!rows.length) return {status:'missing',row:null,name:null};
  const row=rows[0];
  return {status:'unique',row,name:row.input ?? row.value ?? ''};
}

/** Use the exact same full-IRI expansion rule as Class and Attribute names. */
function associationFieldIri(registry,elementId,field,prefixes) {
  const result=associationSnapshotField(registry,elementId,field);
  if (result.status!=='unique') return result;
  return {...result,iri:result.name?.trim()
    ? resolveGraphicalName(result.name,prefixes) : null};
}

/** Find forward and inverse roles by graphical endpoint orientation. */
export function findAssociationOccurrence(registry,appearance,prefixes={}) {
  const {propertyIri,domainIri,rangeIri}=asObject(appearance);
  if (![propertyIri,domainIri,rangeIri].every(s=>typeof s==='string' && !!s)) {
    return {status:'deferred',reason:'Association appearance needs propertyIri, domainIri and rangeIri'};
  }
  const source=registry.findByKey(graphicalSemanticKey('Class',domainIri));
  const target=registry.findByKey(graphicalSemanticKey('Class',rangeIri));
  if (source.status!=='unique' || target.status!=='unique') return {status:'deferred',
    reason:`Association Class endpoints are not unique (${source.status}, ${target.status})`};
  const key=associationOccurrenceId(appearance);
  const created=registry.createdAssociations.get(key) || registry.mutatedAssociations.get(key);
  if (created) return {status:'unique',elementId:created.elementId,graphic:created.graphic,
    source,target,representation:created.representation || 'Name',created:!!created.created,
    otherRole:created.otherRole ?? null};
  const candidates=[];
  for (const graphic of Object.values(registry.diagramElements)) {
    if (graphic?.type!=='Line' || graphic.elementTypeName!=='Association' ||
        registry.deletedLineIds.has(graphic.elementId)) continue;
    const direct=graphic.startElement===source.elementId && graphic.endElement===target.elementId;
    const reversed=graphic.startElement===target.elementId && graphic.endElement===source.elementId;
    if (!direct && !reversed) continue;
    const fwd=associationFieldIri(registry,graphic.elementId,'Name',prefixes);
    const inv=associationFieldIri(registry,graphic.elementId,'NameInv',prefixes);
    if (fwd.status==='ambiguous' || inv.status==='ambiguous') return {status:'deferred',
      reason:`Association ${graphic.elementId} has ambiguous Name / NameInv compartments`};
    // An unresolved role can hide the exact property being added/removed;
    // never invent a second line in that situation.
    if ((fwd.status==='unique' && fwd.name && !fwd.iri) ||
        (inv.status==='unique' && inv.name && !inv.iri) ||
        (fwd.status==='missing' && inv.status==='missing')) return {status:'deferred',
      reason:`Association ${graphic.elementId} has an unverifiable role Name`};
    if (direct && fwd.iri===propertyIri) candidates.push({graphic,side:'Name',nameRow:fwd.row,otherRole:inv});
    if (reversed && inv.iri===propertyIri) candidates.push({graphic,side:'NameInv',nameRow:inv.row,otherRole:fwd});
  }
  if (candidates.length>1) return {status:'deferred',
    reason:'Multiple Association lines represent the same property IRI and ordered Class pair'};
  if (!candidates.length) return {status:'missing',source,target};
  const candidate=candidates[0];
  if (candidate.graphic.semanticKeyStatus && candidate.graphic.semanticKeyStatus!=='unique') {
    return {status:'deferred',reason:'Existing Association semantic key is ambiguous or unresolved'};
  }
  return {status:'unique',elementId:candidate.graphic.elementId,graphic:candidate.graphic,
    source,target,representation:candidate.side,nameRow:candidate.nameRow,
    otherRole:candidate.otherRole};
}

function flattenAssociationStyle(style,prefix='') {
  const result=[];
  for (const [key,value] of Object.entries(asObject(style))) {
    if (key==='id' || key==='name') continue;
    const path=prefix ? `${prefix}.${key}` : key;
    if (isObject(value)) result.push(...flattenAssociationStyle(value,path));
    else result.push({attrName:path,attrValue:value});
  }
  return result;
}

/** Preflight style BEFORE writing, so an absent theme doesn't create a half-ready line. */
async function associationStyle(name='Association_direct',selector={}) {
  if (typeof ElementTypes?.findOneAsync!=='function') return null;
  const type=await ElementTypes.findOneAsync({name:'Association',...selector});
  return asArray(type?.styles).find(s=>s.name===name) ?? null;
}

async function associationDirectStyle(selector) { return associationStyle('Association_direct',selector); }

function inverseAppearanceOf(appearance) {
  return {propertyIri:appearance.inversePartnerIri,
    domainIri:appearance.rangeIri,rangeIri:appearance.domainIri,
    inversePartnerIri:appearance.propertyIri};
}

/** New Association or newly attached inverse end: populate ONLY true flags
 * allowed by import settings; absent flags are never synthesized. */
async function setInitialAssociationCharacteristics(wrapper,characteristics={},suffix='',settings={}) {
  for (const [characteristic,[compartment]] of Object.entries(ASSOCIATION_CHARACTERISTIC_FIELDS)) {
    if (characteristics?.[characteristic]!==true ||
        !associationCharacteristicVisible(characteristic,settings)) continue;
    const [input,value]=associationCharacteristicWriteValues(characteristic,true);
    if (await wrapper.setCompartmentValue(compartment+suffix,input,value)===0)
      throw new Error(`Association characteristic compartment ${compartment+suffix} is unavailable`);
  }
}

/** The original importer creates a distinct nested root compartment per
 * referenced property, even on the inverse end. This helper is used ONLY
 * during new line creation or approved attachment of a new inverse role.
 */
export async function setInitialAssociationPropertyRelations(wrapper,appearance,
    suffix='',settings={},prefixes={}) {
  const inverse=suffix==='Inv';
  for (const [relationField,spec] of Object.entries(ASSOCIATION_PROPERTY_RELATION_SPECS)) {
    if (!associationPropertyRelationVisible(relationField,settings)) continue;
    const sourceField=inverse ? 'inverse'+relationField[0].toUpperCase()+relationField.slice(1) : relationField;
    for (const referencedPropertyIri of [...new Set(asArray(appearance?.[sourceField]))].sort()) {
      const display=graphicalNameFromIri(referencedPropertyIri,prefixes);
      if (!display || resolveGraphicalName(display,prefixes)!==referencedPropertyIri)
        throw new Error(`Cannot format referenced Association property ${referencedPropertyIri}`);
      if (typeof wrapper?.addCompartmentSubCompartments2!=='function')
        throw new Error('Association repeated-compartment creation API unavailable.');
      await wrapper.addCompartmentSubCompartments2(spec.field+suffix,
        [{name:spec.child,value:display}]);
    }
  }
}

/** Populate a new Association Name / NameInv role using the importer's
 * Annotation and AnnotationInv multi-field compartments. All annotations are
 * full OWL {p,v,lang} records; 'label' is already folded into the list.
 */
function validateInitialAssociationAnnotations(annotations=[],settings={},prefixes={}) {
  if (!associationAnnotationsVisible(settings)) return [];
  return asArray(annotations).map(item=>{
    const cells=serializeClassRowForOWLGrEd('annotations',item,prefixes);
    if (!cells[0]?.value ||
        resolveGraphicalName(cells[0].value,prefixes,{annotation:true})!==item.p)
      throw new Error(`Cannot format Association annotation property ${item?.p}`);
    return cells;
  });
}

export async function setInitialAssociationAnnotations(wrapper,annotations=[],suffix='',
    settings={},prefixes={}) {
  const rows=validateInitialAssociationAnnotations(annotations,settings,prefixes);
  if (!rows.length) return;
  if (typeof wrapper?.addCompartmentSubCompartments2!=='function')
    throw new Error('Association annotation insertion API unavailable.');
  for (const cells of rows)
    await wrapper.addCompartmentSubCompartments2('Annotation'+suffix,cells);
}

/** Full-IRI ordered chain identity. Unlike Class Keys, property-chain item
 * order is OWL semantics; repeated items also remain significant.
 */
export { propertyChainIdentity as associationPropertyChainIdentity };

/** Importer-compatible PropertyChains/PropertyChainsInv JSON.
 * The outer child is PropertyChain for BOTH roots. In the inverse JSON array,
 * the importer names each inner entry PropertyChainInv (not the outer child).
 */
export function serializeAssociationPropertyChain(chain,suffix='',prefixes={}) {
  if (!['','Inv'].includes(suffix) || !propertyChainIdentity(chain))
    throw Error('Invalid Association property chain or inverse end');
  const parts=chain.map(member=>{
    const name=graphicalNameFromIri(member.iri,prefixes);
    if (!name || resolveGraphicalName(name,prefixes)!==member.iri)
      throw Error(`Cannot round-trip chain member IRI ${member.iri}`);
    const inverse=member.inverse===true || member.inverse==='true';
    const input=inverse ? `inv(${name})` : name;
    return {name:'PropertyChain'+suffix,value:name,input,delimiter:' o ',
      subCompartments:[
        {name:'Property',value:name,input},
        {name:'Inverse',value:inverse,input:''}
      ]};
  });
  return [{name:'PropertyChain',input:parts.map(p=>p.input).join(' o '),
    value:JSON.stringify(parts)}];
}

export function decodeAssociationPropertyChainRow(row,field='PropertyChains',prefixes={}) {
  if (!['PropertyChains','PropertyChainsInv'].includes(field)) return null;
  return decodePropertyChainCell(graphicalRowNode(row,field)?.PropertyChain,name=>resolveGraphicalName(name,prefixes));
}

export function findAssociationPropertyChainRow(registry,elementId,field,chain,prefixes={}) {
  const expected=propertyChainIdentity(chain);
  if (!expected || !['PropertyChains','PropertyChainsInv'].includes(field))
    return {status:'invalid',reason:'Invalid Association property chain or field'};
  const decoded=registry.getCompartmentRows(elementId,field)
    .filter(row=>{
      const cell=graphicalRowNode(row,field)?.PropertyChain;
      return !registry.deletedCompartmentIds.has(row.compartmentId) &&
        (cell?.input || cell?.value || String(row.input || row.value || '').trim());
    }).map(row=>({row,identity:propertyChainIdentity(
      decodeAssociationPropertyChainRow(row,field,prefixes))}));
  if (decoded.some(item=>!item.identity))
    return {status:'deferred',reason:`Unresolvable ${field} JSON row`};
  const found=decoded.filter(item=>item.identity===expected);
  if (found.length>1) return {status:'multiple',reason:`Duplicate ${field} chains`,
    matches:found.map(item=>({elementId,compartmentId:item.row.compartmentId,row:item.row}))};
  if (!found.length) return {status:'missing'};
  return {status:'unique',elementId,compartmentId:found[0].row.compartmentId,
    row:found[0].row};
}

/** New Name or NameInv: initialize the complete ordered chains once, with
 * exactly the same JSON envelope used by the full importer.
 */
function validateInitialAssociationPropertyChains(chains=[],suffix='',settings={},prefixes={}) {
  if (!associationPropertyChainsVisible(settings)) return [];
  return asArray(chains).map(chain=>serializeAssociationPropertyChain(chain,suffix,prefixes));
}
export async function setInitialAssociationPropertyChains(wrapper,chains=[],suffix='',
    settings={},prefixes={}) {
  const rows=validateInitialAssociationPropertyChains(chains,suffix,settings,prefixes);
  if (!rows.length) return;
  if (typeof wrapper?.addCompartmentSubCompartments2!=='function')
    throw Error('Association property-chain row creator unavailable.');
  for (const cells of rows)
    await wrapper.addCompartmentSubCompartments2('PropertyChains'+suffix,cells);
}

/** Update the verified role of a saved Association or standalone property box.
 * Preflight every row and confirm replacements before removing saved chains.
 */
export async function updateAssociationPropertyChainGroup(tasks,registry,prefixes={},
    settings={},beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor) {
  if (!Array.isArray(tasks) || !tasks.length) return [];
  const first=asObject(tasks[0].value);
  const {propertyIri,domainIri,rangeIri,ownerRole,ownerElementId}=first;
  const standalone=ownerRole==='ObjectProperty';
  const base={field:'associationPropertyChain',iri:propertyIri,elementId:ownerElementId};
  const defer=reason=>[{...base,status:'deferred',reason}];
  if (!propertyIri || !ownerElementId || !['ObjectProperty','Name','NameInv'].includes(ownerRole) ||
      tasks.some(task=>!['add','remove'].includes(task.action) ||
        ['propertyIri','domainIri','rangeIri','ownerRole','ownerElementId'].some(key=>task.value?.[key]!==first[key]) ||
        !propertyChainIdentity(task.value?.chain)))
    return defer('Invalid or mixed property chain owners or operations');
  if (!associationPropertyChainsVisible(settings))
    return [{...base,status:'skipped',reason:'Import settings disable object-property chains'}];
  const match=standalone ? await verifyNamedBoxLive(registry,'objectProperties',propertyIri,prefixes) :
    findAssociationOccurrence(registry,{propertyIri,domainIri,rangeIri},prefixes);
  if (match.status!=='unique' || match.created || match.elementId!==ownerElementId ||
      !standalone && match.representation!==ownerRole)
    return defer(match.reason || 'The property chain owner or Association end changed');
  const suffix=ownerRole==='NameInv' ? 'Inv':'';
  const field='PropertyChains'+suffix;
  const identities=tasks.map(task=>propertyChainIdentity(task.value.chain));
  if (new Set(identities).size!==identities.length) return defer('Repeated approved chain identity');
  if (standalone) {
    const names=await verifyNamedBoxCompartmentRoots(registry,ownerElementId,['Name']);
    if (names.status!=='ok') return defer(names.reason);
  } else await verifyAssociationRolesLive(match,registry,prefixes);
  const type=await CompartmentTypes.findOneAsync({name:field,elementTypeId:match.graphic.elementTypeId});
  if (!type?._id) return defer(`Missing ${field} compartment type`);
  const scope={diagramId:Session.get('activeDiagram'),projectId:Session.get('activeProject'),versionId:Session.get('versionId')};
  if (Object.values(scope).some(value=>value==null)) return defer('No active diagram for the property chain');
  const active=()=>scope.diagramId===Session.get('activeDiagram') && scope.projectId===Session.get('activeProject') &&
    scope.versionId===Session.get('versionId');
  const readRows=async()=> {
    const live=await Compartments.find({elementId:ownerElementId,compartmentTypeId:type._id}).fetchAsync();
    if (live.some(row=>Object.entries(scope).some(([key,value])=>row[key]!=null && row[key]!==value)))
      throw Error('A property chain row is outside the active project version');
    return live.map(row=>storedRowSnapshot(row,field));
  };
  const expected=registry.getCompartmentRows(ownerElementId,field);
  if (!storedRowsMatch(expected,await readRows())) return defer(`The ${field} rows changed since the diagram was read`);
  const pending=tasks.map(task=>({task,found:findAssociationPropertyChainRow(registry,ownerElementId,
    field,task.value.chain,prefixes)}));
  const bad=pending.find(({task,found})=>task.action==='remove'
    ? !['unique','multiple'].includes(found.status) : found.status!=='missing');
  if (bad) return defer(bad.found.reason || 'The approved property chain row no longer matches');

  const additions=[];
  for (const {task} of pending.filter(item=>item.task.action==='add')) {
    try {additions.push({chain:task.value.chain,cells:serializeAssociationPropertyChain(task.value.chain,suffix,prefixes)});}
    catch (error) {return defer(error.message);}
  }
  const wrapper=additions.length ? await registry.loadExistingElement(ownerElementId):null;
  if (additions.length && typeof wrapper?.addCompartmentSubCompartments2!=='function')
    return defer('Property chain row creation is unavailable');
  const outcomes=[], verifiedRows=[...expected];
  const receipt={...base,representation:field,...(!standalone ? {lineElementId:ownerElementId} : {})};
  for (const {chain,cells} of additions) {
    if (!active()) throw Error('The active diagram changed');
    beforeWrite();
    await wrapper.addCompartmentSubCompartments2(field,cells);
    const live=await readRows();
    const ids=new Set(verifiedRows.map(row=>row.compartmentId));
    const inserted=live.filter(row=>!ids.has(row.compartmentId));
    if (inserted.length!==1 || !storedRowsMatch(verifiedRows,live.filter(row=>ids.has(row.compartmentId))) ||
        propertyChainIdentity(decodeAssociationPropertyChainRow(inserted[0],field,prefixes))!==propertyChainIdentity(chain))
      throw Error('The new property chain could not be verified. Existing chains were kept.');
    verifiedRows.push(inserted[0]);
    outcomes.push({...receipt,status:'added',compartmentId:inserted[0].compartmentId,chain});
  }
  const removals=pending.filter(item=>item.task.action==='remove');
  if (removals.length) {
    if (standalone) {
      const current=await verifyNamedBoxLive(registry,'objectProperties',propertyIri,prefixes);
      const names=await verifyNamedBoxCompartmentRoots(registry,ownerElementId,['Name']);
      if (current.status!=='unique' || current.elementId!==ownerElementId || names.status!=='ok')
        throw Error('The standalone property owner changed before removal');
    } else await verifyAssociationRolesLive(match,registry,prefixes);
    if (!storedRowsMatch(verifiedRows,await readRows())) throw Error('Property chain rows changed before removal');
  }
  for (const {task,found} of removals) {
    const roots=found.status==='multiple' ? found.matches:[found];
    for (const root of roots) {
      if (!active()) throw Error('The active diagram changed');
      beforeWrite();
      const ok=await removeCompartment(root.compartmentId,{field:'associationPropertyChain',
        elementId:ownerElementId,compartmentTypeId:type._id,expectedRow:root.row,
        nestedType:field,expectedValue:task.value.chain,prefixes});
      if (ok===false || await Compartments.findOneAsync({_id:root.compartmentId}))
        throw Error(`The ${field} chain deletion could not be verified`);
      registry.deletedCompartmentIds.add(root.compartmentId);
      outcomes.push({...receipt,status:'removed',compartmentId:root.compartmentId,chain:task.value.chain});
    }
  }
  return outcomes;
}

/** Read only a specific Association role's Annotation or AnnotationInv root. */
export function decodeAssociationAnnotationRow(row,compartment='Annotation',prefixes={}) {
  if (!['Annotation','AnnotationInv'].includes(compartment)) return null;
  const p=resolveGraphicalName(graphicalRowInput(row,compartment,'AnnotationType'),
    prefixes,{annotation:true});
  const v=graphicalRowInput(row,compartment,'Value');
  const language=graphicalRowInput(row,compartment,'Language');
  if (!p || v==null) return null;
  return {p,v:String(v),lang:language ? String(language).trim().replace(/^@/,'') : null};
}

/** Find a single exact graphical row; never guess among duplicates. */
export function findAssociationAnnotationRow(registry,elementId,field,annotation,prefixes={}) {
  const expected=classAnnotationIdentity(annotation);
  if (!['Annotation','AnnotationInv'].includes(field) || !expected)
    return {status:'invalid',reason:'Invalid Association annotation identity or field'};
  const parsed=registry.getCompartmentRows(elementId,field)
    .filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId))
    .map(row=>({row,identity:classAnnotationIdentity(
      decodeAssociationAnnotationRow(row,field,prefixes))}));
  if (parsed.some(item=>!item.identity))
    return {status:'deferred',reason:`Unresolvable ${field} row: cannot compare complete annotation set`};
  const matching=parsed.filter(item=>item.identity===expected);
  if (matching.length>1) return {status:'multiple',reason:`Duplicate matching ${field} rows`,
    matches:matching.map(item=>({elementId,compartmentId:item.row.compartmentId,row:item.row}))};
  if (!matching.length) return {status:'missing'};
  return {status:'unique',elementId,compartmentId:matching[0].row.compartmentId,
    row:matching[0].row};
}

/** Batch add/remove of one existing Association role's annotations, including
 * a remove+add replacement. Preflight the whole root row set before any write.
 * An unrelated Association end and every other compartment remain untouched.
 */
export async function updateAssociationAnnotationGroup(tasks,registry,prefixes={},
    settings={},beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor) {
  if (!Array.isArray(tasks) || !tasks.length) return [];
  const first=asObject(tasks[0].value);
  const {propertyIri,domainIri,rangeIri}=first;
  if (![propertyIri,domainIri,rangeIri].every(v=>typeof v==='string' && !!v) ||
      tasks.some(t=>!['add','remove'].includes(t.action) ||
        ['propertyIri','domainIri','rangeIri'].some(k=>t.value?.[k]!==first[k]) ||
        !classAnnotationIdentity(t.value?.annotation)))
    return [{status:'deferred',field:'associationAnnotation',
      reason:'Invalid or mixed Association annotation operations'}];
  if (!associationAnnotationsVisible(settings))
    return [{status:'skipped',field:'associationAnnotation',
      reason:'Import settings disable object-property annotations'}];
  const appearance={propertyIri,domainIri,rangeIri};
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status!=='unique' || match.created)
    return [{status:'deferred',field:'associationAnnotation',appearance,
      reason:match.reason || `Existing Association end not uniquely matched (${match.status})`}];
  const field=match.representation==='NameInv' ? 'AnnotationInv' : 'Annotation';
  // A duplicate approved identity is not enough to distinguish count-specific
  // row changes; refuse rather than accidentally removing another row.
  const identities=tasks.map(t=>classAnnotationIdentity(t.value.annotation));
  if (new Set(identities).size!==identities.length)
    return [{status:'deferred',field:'associationAnnotation',appearance,
      reason:'Duplicate approved annotation identity for one Association end'}];
  const pending=tasks.map(task=>({task,found:findAssociationAnnotationRow(
    registry,match.elementId,field,task.value.annotation,prefixes)}));
  const bad=pending.find(x=>['invalid','deferred'].includes(x.found.status) ||
    (x.found.status==='multiple' &&
      !(x.task.action==='remove' && x.task.value.removeAll===true)));
  if (bad) return [{status:'deferred',field:'associationAnnotation',appearance,
    reason:bad.found.reason}];
  await verifyAssociationRolesLive(match,registry,prefixes);
  const type=await CompartmentTypes.findOneAsync({name:field,
    elementTypeId:match.graphic.elementTypeId});
  if (!type?._id) return [{status:'deferred',field:'associationAnnotation',appearance,
    reason:`Missing ${field} compartment type`}];
  const cursor=typeof Compartments?.find==='function' ? Compartments.find({
    elementId:match.elementId,compartmentTypeId:type._id}) : null;
  const liveRows=typeof cursor?.fetchAsync==='function' ? await cursor.fetchAsync() :
    typeof cursor?.fetch==='function' ? cursor.fetch() : null;
  if (!Array.isArray(liveRows)) return [{status:'deferred',field:'associationAnnotation',appearance,
    reason:`Cannot enumerate live ${field} rows`}];
  const snapshot=registry.getCompartmentRows(match.elementId,field);
  const originalIds=new Set(snapshot.map(row=>row.compartmentId));
  const liveIds=new Set(liveRows.map(row=>row._id));
  if (originalIds.size!==snapshot.length || liveIds.size!==liveRows.length ||
      originalIds.size!==liveIds.size || [...originalIds].some(id=>!liveIds.has(id)))
    throw new Error(`Association ${field} row set changed after snapshot.`);
  const projectId=Session.get('activeProject'),versionId=Session.get('versionId'),
    diagramId=Session.get('activeDiagram');
  if (projectId==null || versionId==null || diagramId==null)
    throw new Error('No active project/version/diagram for Association annotation update.');
  for (const row of snapshot) {
    const live=liveRows.find(candidate=>candidate._id===row.compartmentId);
    if (!live || live.elementId!==match.elementId || live.compartmentTypeId!==type._id ||
        JSON.stringify(live.subCompartments)!==JSON.stringify(row.subCompartments) ||
        (live.projectId!=null && live.projectId!==projectId) ||
        (live.versionId!=null && live.versionId!==versionId) ||
        (live.diagramId!=null && live.diagramId!==diagramId))
      throw new Error(`Association ${field} row ${row.compartmentId} changed since snapshot.`);
  }
  const removals=pending.filter(x=>x.task.action==='remove');
  const additions=pending.filter(x=>x.task.action==='add');
  const missing=removals.find(x=>!['unique','multiple'].includes(x.found.status));
  if (missing) return [{status:'deferred',field:'associationAnnotation',appearance,
    reason:`Approved ${field} removal has no unique row (${missing.found.status})`}];
  // Guard against an unexpected already-present row; the planner promises a
  // new semantic row, not permission to duplicate one.
  const exists=additions.find(x=>x.found.status!=='missing');
  if (exists) return [{status:'deferred',field:'associationAnnotation',appearance,
    reason:`Approved ${field} addition already exists in diagram`}];
  const prepared=[];
  for (const x of additions) {
    let cells;
    try {cells=serializeClassRowForOWLGrEd('annotations',x.task.value.annotation,prefixes);} 
    catch (error) {return [{status:'deferred',field:'associationAnnotation',appearance,
      reason:error.message}];}
    if (resolveGraphicalName(cells[0].value,prefixes,{annotation:true})!==x.task.value.annotation.p)
      return [{status:'deferred',field:'associationAnnotation',appearance,
        reason:'Cannot round-trip annotation property IRI with current prefixes'}];
    prepared.push({x,cells});
  }
  const wrapper=prepared.length ? await registry.loadExistingElement(match.elementId) : null;
  if (prepared.length && typeof wrapper?.addCompartmentSubCompartments2!=='function')
    throw new Error('Association annotation insertion API unavailable.');
  const outcomes=[];
  for (const x of removals) {
    const roots=x.found.status==='multiple' ? x.found.matches : [x.found];
    for (const root of roots) {
      beforeWrite();
      const result=await removeCompartment(root.compartmentId,{
        field:'associationAnnotation',elementId:match.elementId,
        compartmentTypeId:type._id,expectedRow:root.row,
        nestedType:field,expectedValue:x.task.value.annotation,prefixes});
      if (result===false) throw new Error(`Association ${field} annotation deletion rejected.`);
      registry.deletedCompartmentIds.add(root.compartmentId);
      outcomes.push({status:'removed',field:'associationAnnotation',
        representation:field,lineElementId:match.elementId,
        compartmentId:root.compartmentId,annotation:x.task.value.annotation});
    }
  }
  for (const {x,cells} of prepared) {
    beforeWrite();
    await wrapper.addCompartmentSubCompartments2(field,cells);
    outcomes.push({status:'submitted',field:'associationAnnotation',
      representation:field,lineElementId:match.elementId,
      annotation:x.task.value.annotation});
  }
  return outcomes;
}

/** Only the root compartment ID is removed. Exact full IRI matching, diagram
 * ownership, and snapshot/live equality are verified before the write.
 */
export function findAssociationPropertyRelationRow(registry,elementId,field,
    referencedPropertyIri,prefixes={}) {
  const spec=Object.values(ASSOCIATION_PROPERTY_RELATION_SPECS).find(
    candidate=>candidate.field===field.replace(/Inv$/,''));
  if (!spec || typeof referencedPropertyIri!=='string' || !referencedPropertyIri)
    return {status:'invalid',reason:'Invalid property relation field or IRI'};
  const rows=registry.getCompartmentRows(elementId,field)
    .filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId));
  const parsed=rows.map(row=>({row,iri:resolveGraphicalName(
    graphicalRowInput(row,field,spec.child),prefixes)}));
  if (parsed.some(item=>!item.iri))
    return {status:'deferred',reason:`Unresolved ${field} row; cannot safely compare all property references`};
  const matching=parsed.filter(item=>item.iri===referencedPropertyIri);
  if (matching.length>1) return {status:'deferred',reason:`Duplicate ${field} rows for this property`};
  if (!matching.length) return {status:'missing'};
  const row=matching[0].row;
  return {status:'unique',elementId,compartmentId:row.compartmentId,row};
}

/** Exact per-entry update for an EXISTING Association Name / NameInv end.
 * Any ambiguity or stale live compartment fails closed. The writer never
 * touches line geometry, other rows, or the opposite role.
 */
/** Apply all approved operations for one Association end and relation field
 * in one validated batch. This allows e.g. remove relatedTo + add connectedTo
 * without mistaking our first write for a concurrent edit before the second.
 */
export async function updateAssociationPropertyRelationGroup(tasks,registry,prefixes={},
    settings={},beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor) {
  if (!Array.isArray(tasks) || !tasks.length) return [];
  const first=asObject(tasks[0].value);
  const {propertyIri,domainIri,rangeIri,relationField}=first;
  const spec=ASSOCIATION_PROPERTY_RELATION_SPECS[relationField];
  if (!spec || ![propertyIri,domainIri,rangeIri].every(v=>typeof v==='string' && !!v) ||
      tasks.some(task=>!['add','remove'].includes(task.action) ||
        ['propertyIri','domainIri','rangeIri','relationField'].some(key=>
          task.value?.[key]!==first[key]) ||
        typeof task.value?.referencedPropertyIri!=='string' ||
        !task.value.referencedPropertyIri))
    return [{status:'deferred',field:'associationPropertyRelation',
      reason:'Invalid or mixed Association property-relation operations'}];
  if (!associationPropertyRelationVisible(relationField,settings))
    return [{status:'skipped',field:'associationPropertyRelation',
      reason:'Import settings disable this property relationship'}];
  const appearance={propertyIri,domainIri,rangeIri};
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status!=='unique' || match.created)
    return [{status:'deferred',field:'associationPropertyRelation',appearance,
      reason:match.reason || `Existing Association end not uniquely matched (${match.status})`}];
  if (tasks.some(task=>(task.value.disjointPair || task.value.equivalentPair || task.value.subPropertyPair) &&
      (task.value.ownerElementId!==match.elementId || task.value.ownerRole!==match.representation)))
    return [{status:'deferred',field:'associationPropertyRelation',appearance,
      reason:'The property relation pair no longer has the expected Association end'}];
  const field=spec.field+(match.representation==='NameInv'?'Inv':'');
  const pending=tasks.map(task=>({task,found:findAssociationPropertyRelationRow(
    registry,match.elementId,field,task.value.referencedPropertyIri,prefixes)}));
  const bad=pending.find(x=>x.found.status==='invalid' || x.found.status==='deferred');
  if (bad) return [{status:'deferred',field:'associationPropertyRelation',
    appearance,reason:bad.found.reason}];
  // Prevent a duplicate or contradictory operation for the same item.
  const seen=new Set();
  if (pending.some(x=>{
    const id=x.task.value.referencedPropertyIri;
    if (seen.has(id)) return true;
    seen.add(id);return false;
  })) return [{status:'deferred',field:'associationPropertyRelation',appearance,
    reason:'Duplicate approved operation for one referenced property IRI'}];
  await verifyAssociationRolesLive(match,registry,prefixes);
  const type=await CompartmentTypes.findOneAsync({name:field,
    elementTypeId:match.graphic.elementTypeId});
  if (!type?._id) return [{status:'deferred',field:'associationPropertyRelation',appearance,
    reason:`Missing ${field} compartment type`}];
  // Enumerate the COMPLETE live row set. Checking only a target ID could
  // miss a newly inserted duplicate or a concurrent sibling-row edit.
  const cursor=typeof Compartments?.find==='function' ? Compartments.find({
    elementId:match.elementId,compartmentTypeId:type._id}) : null;
  const liveRows=typeof cursor?.fetchAsync==='function' ? await cursor.fetchAsync() :
    typeof cursor?.fetch==='function' ? cursor.fetch() : null;
  if (!Array.isArray(liveRows)) return [{status:'deferred',field:'associationPropertyRelation',
    appearance,reason:'Cannot enumerate live Association relation rows safely'}];
  const snapshot=registry.getCompartmentRows(match.elementId,field);
  const originalIds=new Set(snapshot.map(row=>row.compartmentId));
  const liveIds=new Set(liveRows.map(row=>row._id));
  if (originalIds.size!==snapshot.length || liveIds.size!==liveRows.length ||
      originalIds.size!==liveIds.size || [...originalIds].some(id=>!liveIds.has(id)))
    throw new Error(`Association ${field} row set changed after snapshot.`);
  const projectId=Session.get('activeProject'),versionId=Session.get('versionId'),
    diagramId=Session.get('activeDiagram');
  if (projectId==null || versionId==null || diagramId==null)
    throw new Error('No active project/version/diagram for Association update.');
  for (const row of snapshot) {
    const live=liveRows.find(candidate=>candidate._id===row.compartmentId);
    if (!live || live.elementId!==match.elementId ||
        live.compartmentTypeId!==type._id ||
        JSON.stringify(live.subCompartments)!==JSON.stringify(row.subCompartments) ||
        (live.projectId!=null && live.projectId!==projectId) ||
        (live.versionId!=null && live.versionId!==versionId) ||
        (live.diagramId!=null && live.diagramId!==diagramId))
      throw new Error(`Association ${field} row ${row.compartmentId} changed since snapshot.`);
  }
  // Validate every removal before performing ANY write. A missing target is
  // a deferred operation, not a permit to delete the next matching sibling.
  const removals=pending.filter(x=>x.task.action==='remove');
  const additions=pending.filter(x=>x.task.action==='add');
  const missing=removals.find(x=>x.found.status!=='unique');
  if (missing) return [{status:'deferred',field:'associationPropertyRelation',appearance,
    reason:`Approved removal has no unique ${field} row (${missing.found.status})`}];
  const insertions=[];
  for (const x of additions) {
    if (x.found.status==='unique') continue;
    const iri=x.task.value.referencedPropertyIri;
    const display=graphicalNameFromIri(iri,prefixes);
    if (!display || resolveGraphicalName(display,prefixes)!==iri)
      return [{status:'deferred',field:'associationPropertyRelation',appearance,
        reason:`Cannot format referenced property ${iri}`}];
    insertions.push({...x,display});
  }
  const wrapper=insertions.length ? await registry.loadExistingElement(match.elementId) : null;
  if (insertions.length && typeof wrapper?.addCompartmentSubCompartments2!=='function')
    throw new Error('Association repeated-compartment insertion API unavailable.');
  const outcomes=[];
  for (const x of removals) {
    beforeWrite();
    const result=await removeCompartment(x.found.compartmentId,{
      field:'associationPropertyRelation',elementId:match.elementId,
      compartmentTypeId:type._id,expectedRow:x.found.row,
      nestedType:field,nestedField:spec.child,
      expectedValue:x.task.value.referencedPropertyIri,prefixes});
    if (result===false) throw new Error(`Association ${field} deletion rejected.`);
    registry.deletedCompartmentIds.add(x.found.compartmentId);
    outcomes.push({status:'removed',field:'associationPropertyRelation',relationField,
      representation:field,lineElementId:match.elementId,
      compartmentId:x.found.compartmentId,
      referencedPropertyIri:x.task.value.referencedPropertyIri});
  }
  for (const x of additions) {
    const iri=x.task.value.referencedPropertyIri;
    if (x.found.status==='unique') {
      outcomes.push({status:'preserved',field:'associationPropertyRelation',
        relationField,representation:field,lineElementId:match.elementId,
        referencedPropertyIri:iri});
      continue;
    }
    const entry=insertions.find(y=>y.task===x.task);
    beforeWrite();
    await wrapper.addCompartmentSubCompartments2(field,[{name:spec.child,value:entry.display}]);
    outcomes.push({status:'submitted',field:'associationPropertyRelation',relationField,
      representation:field,lineElementId:match.elementId,referencedPropertyIri:iri});
  }
  return outcomes;
}

export async function updateAssociationPropertyRelation(task,registry,prefixes={},
    settings={},beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor) {
  const result=await updateAssociationPropertyRelationGroup([task],registry,prefixes,
    settings,beforeWrite,removeCompartment);
  return result[0];
}

function associationLiveValue(row) { return row?.input ?? row?.value ?? ''; }

function inverseEndContent(value) {
  if (value==null || value===false || value==='') return false;
  if (typeof value==='string') return !!value.trim();
  if (typeof value!=='object') return true;
  return Object.entries(value).some(([field,cell])=>
    !['_id','style','styleId'].includes(field) && inverseEndContent(cell));
}

/** The saved NameInv compartment is the only row this write can replace.
 * Compare the rest of the inverse end with the live diagram before writing. */
async function verifyFreeInverseEnd(match,registry) {
  const snapshot = registry.compartmentIndex[match.elementId]?.all ?? [];
  const expected = snapshot.filter(row=>row.name?.endsWith('Inv'));
  const reserved = expected.some(row=>inverseEndContent(row.subCompartments) ||
    row.name!=='NameInv' && (inverseEndContent(row.input) || inverseEndContent(row.value)));
  if (reserved) return 'The inverse end contains other compartment data';
  const types = await CompartmentTypes.find({elementTypeId:match.graphic.elementTypeId}).fetchAsync();
  const names = new Map(types.filter(type=>type.name?.endsWith('Inv')).map(type=>[type._id,type.name]));
  const rows = await Compartments.find({elementId:match.elementId}).fetchAsync();
  const live = rows.filter(row=>names.has(row.compartmentTypeId))
    .map(row=>storedRowSnapshot(row,names.get(row.compartmentTypeId)));
  if (!storedRowsMatch(expected,live)) return 'The inverse-end compartments changed since the diagram was read';
}

async function liveInverseNames(registry,prefixes,iris) {
  const context = registry.axiomRemoval?.context;
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context)) throw Error('The active diagram changed');
  const association = await ElementTypes.findOneAsync({name:'Association',diagramTypeId:context.diagramTypeId});
  if (!association) throw Error('The Association type is unavailable');
  const types = await CompartmentTypes.find({elementTypeId:association._id,
    name:{$in:['Name','NameInv']}}).fetchAsync();
  if (types.length!==2) throw Error('The Association role compartments are unavailable or ambiguous');
  const rows = await Compartments.find({diagramId:Session.get('activeDiagram'),
    compartmentTypeId:{$in:types.map(type=>type._id)}}).fetchAsync();
  return rows.filter(row=>iris.includes(resolveGraphicalName(associationLiveValue(row),prefixes)));
}

async function writeAssociationInverseName(registry,id,liveRole,name,beforeWrite) {
  if (!activeBoxDeletionContext(registry.axiomRemoval.context)) throw Error('The active diagram changed');
  const current = await Compartments.find({elementId:id,compartmentTypeId:liveRole.type._id}).fetchAsync();
  const expected = liveRole.current ? [storedRowSnapshot(liveRole.current,'NameInv')] : [];
  if (!storedRowsMatch(expected,current.map(row=>storedRowSnapshot(row,'NameInv'))))
    throw Error('The NameInv compartment changed before writing');
  beforeWrite();
  const write = liveRole.current
    ? await Utilities.callMeteorMethodAsync('updateCompartment',{id:liveRole.current._id,input:name,value:name,
      projectId:Session.get('activeProject'),versionId:Session.get('versionId')})
    : await (await registry.loadExistingElement(id)).setCompartmentValue('NameInv',name,name);
  if (write===false || write===0) throw Error('Could not edit NameInv');
  const rows = await Compartments.find({elementId:id,compartmentTypeId:liveRole.type._id}).fetchAsync();
  const verified = name === ''
    ? await verifyClearedScalarCompartment(rows,liveRole.current?._id)
    : rows.length===1 && (!liveRole.current || rows[0]._id===liveRole.current._id) &&
      associationLiveValue(rows[0])===name;
  if (!verified) throw Error('The NameInv change could not be verified');
  if (name==='' && !rows.length) registry.deletedCompartmentIds.add(liveRole.current._id);
}

/** Validate existing line/roles before editing one end, including absent rows. */
async function verifyAssociationRolesLive(match,registry,prefixes) {
  if (match?.status!=='unique' || match.created || !match.graphic?.elementTypeId)
    throw new Error('Cannot edit an unresolved or newly created Association.');
  if (typeof Elements?.findOneAsync!=='function' ||
      typeof Compartments?.findOneAsync!=='function' ||
      typeof CompartmentTypes?.findOneAsync!=='function') {
    throw new Error('Live Association, compartment and type queries are required.');
  }
  const graphic=match.graphic;
  const live=await Elements.findOneAsync({_id:match.elementId});
  if (!live || live.type!=='Line' || live.elementTypeId!==graphic.elementTypeId ||
      live.startElement!==graphic.startElement || live.endElement!==graphic.endElement ||
      JSON.stringify(live.points)!==JSON.stringify(graphic.points) ||
      (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
      (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
      (live.versionId!=null && live.versionId!==Session.get('versionId'))) {
    throw new Error(`Association ${match.elementId} changed since synchronization.`);
  }
  const result={};
  for (const field of ['Name','NameInv']) {
    const snapshot=registry.getCompartmentRows(match.elementId,field);
    if (snapshot.length>1) throw new Error(`Ambiguous ${field} compartments.`);
    const type=await CompartmentTypes.findOneAsync({name:field,elementTypeId:graphic.elementTypeId});
    if (!type?._id) throw new Error(`Association ${field} compartment type unavailable.`);
    const rows=await Compartments.find({elementId:match.elementId,compartmentTypeId:type._id}).fetchAsync();
    if (rows.length>1) throw Error(`Ambiguous live ${field} compartments.`);
    const current=rows[0];
    const old=snapshot[0];
    if ((old && (!current || old.compartmentId!==current._id ||
          old.compartmentTypeId!==current.compartmentTypeId ||
          associationLiveValue(old)!==associationLiveValue(current))) ||
        (!old && current && String(associationLiveValue(current)).trim())) {
      throw new Error(`Association ${match.elementId} ${field} changed since synchronization.`);
    }
    if (current && ((current.diagramId!=null && current.diagramId!==Session.get('activeDiagram')) ||
        (current.projectId!=null && current.projectId!==Session.get('activeProject')) ||
        (current.versionId!=null && current.versionId!==Session.get('versionId')))) {
      throw new Error(`Association ${field} belongs to another diagram/project/version.`);
    }
    result[field]={snapshot:old,current,type,
      iri:old && String(associationLiveValue(old)).trim() ?
        resolveGraphicalName(associationLiveValue(old),prefixes) : null};
    if (old && String(associationLiveValue(old)).trim() && !result[field].iri)
      throw new Error(`Association ${field} has an unresolved property name.`);
  }
  await verifyClassBoxForGeneralization({status:'unique',elementId:graphic.startElement,
    graphic:registry.diagramElements[graphic.startElement] ||
      [...registry.createdGraphics.values()].find(g=>g.elementId===graphic.startElement)},registry);
  await verifyClassBoxForGeneralization({status:'unique',elementId:graphic.endElement,
    graphic:registry.diagramElements[graphic.endElement] ||
      [...registry.createdGraphics.values()].find(g=>g.elementId===graphic.endElement)},registry);
  return result;
}

function associationApprovedId(appearance) {
  return associationOccurrenceId(appearance);
}

/** New explicit pair: one line, two roles, original Association_both_end style. */
async function createInverseAssociation(appearance,registry,prefixes,beforeWrite,placementPolicy,settings={}) {
  if (placementPolicy==='none') return {status:'deferred',field:'associationLinks',appearance,
    reason:'newElementPlacement=none: new Association placement disabled'};
  if (appearance.domainIri===appearance.rangeIri) return {status:'deferred',
    field:'associationLinks',appearance,
    reason:'Self-Association loop geometry needs separate handling'};
  const primaryIri=[appearance.propertyIri,appearance.inversePartnerIri].sort()[0];
  const forward=primaryIri===appearance.propertyIri ? appearance : inverseAppearanceOf(appearance);
  const inverseIri=primaryIri===appearance.propertyIri ?
    appearance.inversePartnerIri : appearance.propertyIri;
  const match=findAssociationOccurrence(registry,forward,prefixes);
  if (match.status!=='missing') return {status:'deferred',field:'associationLinks',appearance,
    reason:'Inverse Association creation requires two missing roles'};
  if ((await liveInverseNames(registry,prefixes,[primaryIri,inverseIri])).length)
    return {status:'deferred',field:'associationLinks',appearance,reason:'An inverse property already has a live Association role'};
  const bothStyle=await associationStyle('Association_both_end',
    {diagramTypeId:registry.axiomRemoval.context.diagramTypeId});
  if (!bothStyle) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Association_both_end style unavailable; refusing incorrect inverse ends'};
  const points=generalizationPoints(classBoxGeometry(match.source),classBoxGeometry(match.target));
  if (!points) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Invalid Class positions for inverse Association'};
  const forwardName=graphicalNameFromIri(primaryIri,prefixes);
  const inverseName=graphicalNameFromIri(inverseIri,prefixes);
  if (!forwardName || !inverseName) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Unresolvable inverse role Name or NameInv'};
  try {
    validateInitialAssociationAnnotations(appearance.annotations,settings,prefixes);
    validateInitialAssociationAnnotations(appearance.inverseAnnotations,settings,prefixes);
    validateInitialAssociationPropertyChains(appearance.propertyChains,'',settings,prefixes);
    validateInitialAssociationPropertyChains(appearance.inversePropertyChains,'Inv',settings,prefixes);
  } catch (error) {
    return {status:'deferred',field:'associationLinks',appearance,reason:error.message};
  }
  await verifyClassBoxForGeneralization(match.source,registry);
  await verifyClassBoxForGeneralization(match.target,registry);
  const src=registry.wrappers.get(match.source.elementId) ||
    await registry.loadExistingElement(match.source.elementId);
  const dst=registry.wrappers.get(match.target.elementId) ||
    await registry.loadExistingElement(match.target.elementId);
  beforeWrite();
  const wrapper=await createTrackedSyncElement(registry, points,'Association',true,src,dst);
  const id=wrapper?._id?.();
  if (!id || typeof wrapper.setCompartmentValue!=='function' ||
      typeof wrapper.setCustomStyle!=='function')
    throw new Error('Inverse Association created without Name/NameInv/style methods.');
  if (await wrapper.setCompartmentValue('Name',forwardName,forwardName)===0 ||
      await wrapper.setCompartmentValue('NameInv',inverseName,inverseName)===0)
    throw new Error('Inverse Association Name or NameInv type missing.');
  // Each value belongs to the role's direction. NameInv uses the partner
  // property, not the forward property's cardinality.
  const inverseMultiplicity=primaryIri===appearance.propertyIri ?
    appearance.inverseMultiplicity : appearance.multiplicity;
  const forwardMultiplicity=primaryIri===appearance.propertyIri ?
    appearance.multiplicity : appearance.inverseMultiplicity;
  for (const [field,value] of [['Multiplicity',forwardMultiplicity],
      ['MultiplicityInv',inverseMultiplicity]]) {
    if (value != null && String(value)!=='') {
      if (await wrapper.setCompartmentValue(field,String(value),String(value))===0)
        throw new Error(`Association ${field} compartment type unavailable.`);
    }
  }
  await setInitialAssociationCharacteristics(wrapper,
    primaryIri===appearance.propertyIri ? appearance.characteristics : appearance.inverseCharacteristics,
    '',settings);
  await setInitialAssociationCharacteristics(wrapper,
    primaryIri===appearance.propertyIri ? appearance.inverseCharacteristics : appearance.characteristics,
    'Inv',settings);
  // Forward and inverse role references belong on their respective ends.
  // When creating in the opposite lexicographic orientation, swap the arrays.
  const fullForward=primaryIri===appearance.propertyIri ? appearance :
    Object.fromEntries(Object.entries(ASSOCIATION_PROPERTY_RELATION_SPECS).map(([field])=>
      [field,appearance['inverse'+field[0].toUpperCase()+field.slice(1)] ?? []]));
  const fullInverse=primaryIri===appearance.propertyIri ? appearance :
    Object.fromEntries(Object.entries(ASSOCIATION_PROPERTY_RELATION_SPECS).map(([field])=>
      ['inverse'+field[0].toUpperCase()+field.slice(1),appearance[field] ?? []]));
  await setInitialAssociationPropertyRelations(wrapper,fullForward,'',settings,prefixes);
  await setInitialAssociationPropertyRelations(wrapper,fullInverse,'Inv',settings,prefixes);
  await setInitialAssociationAnnotations(wrapper,
    primaryIri===appearance.propertyIri ? appearance.annotations : appearance.inverseAnnotations,
    '',settings,prefixes);
  await setInitialAssociationAnnotations(wrapper,
    primaryIri===appearance.propertyIri ? appearance.inverseAnnotations : appearance.annotations,
    'Inv',settings,prefixes);
  await setInitialAssociationPropertyChains(wrapper,
    primaryIri===appearance.propertyIri ? appearance.propertyChains : appearance.inversePropertyChains,
    '',settings,prefixes);
  await setInitialAssociationPropertyChains(wrapper,
    primaryIri===appearance.propertyIri ? appearance.inversePropertyChains : appearance.propertyChains,
    'Inv',settings,prefixes);
  await wrapper.setCustomStyle(flattenAssociationStyle(bothStyle));
  const graphic={elementId:id,elementTypeName:'Association' ,type:'Line',
    startElement:match.source.elementId,endElement:match.target.elementId,points,
    semanticKey:graphicalSemanticKey('Association',primaryIri,inverseIri,
      graphicalSemanticKey('Class',forward.domainIri),graphicalSemanticKey('Class',forward.rangeIri)),
    semanticKeyStatus:'unique'};
  registry.created.set(graphic.semanticKey,id);
  registry.createdGraphics.set(graphic.semanticKey,graphic);
  registry.wrappers.set(id,wrapper);
  const ids=[[forward,'Name'],[inverseAppearanceOf(forward),'NameInv']];
  for (const [part,representation] of ids)
    registry.createdAssociations.set(associationOccurrenceId(part),
      {elementId:id,graphic,created:true,representation});
  return {status:'added',field:'associationLinks',representation:'Name+NameInv',appearance,
    lineElementId:id,points,name:forwardName,nameInv:inverseName};
}

/** Add the missing inverse role onto a single existing one-ended line. */
async function addInverseToExisting(appearance,partnerMatch,registry,prefixes,beforeWrite,
    updateExistingElements,settings={}) {
  if (updateExistingElements===false) return {status:'deferred',field:'associationLinks',appearance,
    reason:'updateExistingElements=false: cannot modify existing Association'};
  if (partnerMatch.status!=='unique' || partnerMatch.created ||
      partnerMatch.representation!=='Name') return {status:'deferred',field:'associationLinks',appearance,
      reason:'Existing inverse partner is not an unambiguous forward Name role'};
  if (appearance.inverseRoleOwnerId!==partnerMatch.elementId)
    return {status:'deferred',field:'associationLinks',appearance,reason:'The approved inverse Association owner changed'};
  const reserved=await verifyFreeInverseEnd(partnerMatch,registry);
  if (reserved) return {status:'deferred',field:'associationLinks',appearance,reason:reserved};
  if ((await liveInverseNames(registry,prefixes,[appearance.propertyIri])).length)
    return {status:'deferred',field:'associationLinks',appearance,reason:'The inverse property already has a live Association role'};
  const nameInv=registry.getCompartmentRows(partnerMatch.elementId,'NameInv');
  if (nameInv.length>1 || (nameInv.length && String(associationLiveValue(nameInv[0])).trim()))
    return {status:'deferred',field:'associationLinks',appearance,
      reason:'Existing Association already has an inverse role'};
  const style=await associationStyle('Association_both_end',{_id:partnerMatch.graphic.elementTypeId});
  if (!style || !style.startShapeStyle?.shape) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Association_both_end start arrow style unavailable'};
  const newName=graphicalNameFromIri(appearance.propertyIri,prefixes);
  if (!newName) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Cannot format NameInv of inverse property'};
  try {
    validateInitialAssociationAnnotations(appearance.annotations,settings,prefixes);
    validateInitialAssociationPropertyChains(appearance.propertyChains,'Inv',settings,prefixes);
  }
  catch (error) {return {status:'deferred',field:'associationLinks',appearance,reason:error.message};}
  const live=await verifyAssociationRolesLive(partnerMatch,registry,prefixes);
  if (live.Name.iri!==appearance.inversePartnerIri || live.NameInv.iri)
    throw new Error('Existing Association inverse role changed or partner Name mismatched.');
  const wrapper=await registry.loadExistingElement(partnerMatch.elementId);
  if (typeof wrapper.setCompartmentValue!=='function' ||
      typeof wrapper.setCustomStyle!=='function') throw new Error('Association editor methods missing.');
  await writeAssociationInverseName(registry,partnerMatch.elementId,live.NameInv,newName,beforeWrite);
  // The inverse role may carry a cardinality derived from Class restrictions.
  // Only write its end; preserve forward Multiplicity and all other fields.
  if (appearance.multiplicity != null && String(appearance.multiplicity)!=='') {
    if (await wrapper.setCompartmentValue('MultiplicityInv',
        String(appearance.multiplicity),String(appearance.multiplicity))===0)
      throw new Error('MultiplicityInv compartment type was not available.');
  }
  await setInitialAssociationCharacteristics(wrapper,appearance.characteristics,'Inv',settings);
  await setInitialAssociationPropertyRelations(wrapper,
    Object.fromEntries(Object.keys(ASSOCIATION_PROPERTY_RELATION_SPECS).map(field=>
      ['inverse'+field[0].toUpperCase()+field.slice(1),appearance[field] ?? []])),
    'Inv',settings,prefixes);
  await setInitialAssociationAnnotations(wrapper,appearance.annotations,'Inv',settings,prefixes);
  await setInitialAssociationPropertyChains(wrapper,appearance.propertyChains,
    'Inv',settings,prefixes);
  // Only the changed endpoint arrow is touched. Preserve line geometry,
  // stroke, colors and other user-customized style settings.
  await wrapper.setCustomStyle([{attrName:'startShapeStyle.shape',
    attrValue:style.startShapeStyle.shape}]);
  registry.mutatedAssociations.set(associationOccurrenceId(appearance),{
    elementId:partnerMatch.elementId,graphic:partnerMatch.graphic,
    representation:'NameInv',otherRole:{iri:appearance.inversePartnerIri}});
  return {status:'submitted',field:'associationLinks',representation:'NameInv',appearance,
    lineElementId:partnerMatch.elementId,reason:'Existing Association inverse role update submitted'};
}

/** Explicit inverse pair handler. Never merge two existing independent lines. */
async function addAssociationInverse(appearance,registry,prefixes,beforeWrite,placementPolicy,
    approvedAppearanceIds,updateExistingElements,settings={}) {
  const partner=inverseAppearanceOf(appearance);
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  const counterpart=findAssociationOccurrence(registry,partner,prefixes);
  if (match.status==='deferred' || counterpart.status==='deferred')
    return {status:'deferred',field:'associationLinks',appearance,
      reason:match.reason || counterpart.reason};
  if (match.status==='unique' && counterpart.status==='unique') {
    if (match.elementId!==counterpart.elementId ||
        match.representation===counterpart.representation) return {status:'deferred',
      field:'associationLinks',appearance,
      reason:'Two existing separate Associations cannot be merged without migration'};
    return {status:'preserved',field:'associationLinks',representation:'Name+NameInv',
      appearance,lineElementId:match.elementId};
  }
  if (match.status==='missing' && counterpart.status==='unique')
    return addInverseToExisting(appearance,counterpart,registry,prefixes,beforeWrite,
      updateExistingElements,settings);
  if (match.status==='unique' && counterpart.status==='missing') {
    // This role already exists; only its separately approved inverse add task
    // may fill NameInv. Avoid modifying a property that was not approved.
    return {status:'preserved',field:'associationLinks',appearance,
      lineElementId:match.elementId};
  }
  if (!approvedAppearanceIds.has(associationApprovedId(partner)))
    return {status:'deferred',field:'associationLinks',appearance,
      reason:'Inverse partner Association addition was not separately approved'};
  return createInverseAssociation(appearance,registry,prefixes,beforeWrite,placementPolicy,settings);
}

/** Approved inverse-role removal: keep Name / line, clear only NameInv. */
async function removeAssociationInverseRole(appearance,registry,prefixes,beforeWrite,settings) {
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status!=='unique' || match.created || match.representation!=='NameInv' ||
      !match.otherRole?.iri) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Only a unique existing NameInv can be removed without deleting its Association'};
  const counterpart=inverseAppearanceOf(appearance);
  if (settings.removedAppearanceIds?.has(associationApprovedId(counterpart)))
    return {status:'deferred',field:'associationLinks',appearance,
      reason:'Both roles are being removed; shared Association deletion requires coordinated handling'};
  const approved=appearance.inverseRoleRetirement;
  if (settings.updateExistingElements===false || settings.missingRelationships!=='delete' ||
      settings.missingCompartmentRows!=='delete' || approved?.elementId!==match.elementId ||
      approved?.partnerIri!==appearance.inversePartnerIri)
    return {status:'deferred',field:'associationLinks',appearance,
      reason:'Clearing NameInv requires an approved obsolete inverse role and both Delete settings'};
  const reserved=await verifyFreeInverseEnd(match,registry);
  if (reserved) return {status:'deferred',field:'associationLinks',appearance,reason:reserved};
  if ((await classGraphConnectedIds(match.elementId)).length)
    return {status:'deferred',field:'associationLinks',appearance,reason:'The Association has an attached element'};
  const directStyle=await associationDirectStyle({_id:match.graphic.elementTypeId});
  if (!directStyle?.startShapeStyle?.shape) return {status:'deferred',field:'associationLinks',appearance,
    reason:'Association_direct style unavailable'};
  const live=await verifyAssociationRolesLive(match,registry,prefixes);
  if (live.NameInv.iri!==appearance.propertyIri ||
      live.Name.iri!==match.otherRole.iri ||
      live.Name.iri!==appearance.inversePartnerIri)
    throw new Error('Shared Association roles changed before inverse role removal.');
  const wrapper=await registry.loadExistingElement(match.elementId);
  if (typeof wrapper.setCompartmentValue!=='function' ||
      typeof wrapper.setCustomStyle!=='function') throw new Error('Association editor methods missing.');
  const matches=boxDeletionTextMatcher(appearance.propertyIri,prefixes,'ObjectProperty');
  const types=await CompartmentTypes.find({diagramTypeId:live.NameInv.type.diagramTypeId}).fetchAsync();
  const names=new Map(types.map(type=>[type._id,type.name]));
  const rows=await Compartments.find({diagramId:Session.get('activeDiagram')}).fetchAsync();
  if (rows.some(row=>row._id!==live.NameInv.current?._id &&
      matches(registry.diagramElements[row.elementId],{...row,name:names.get(row.compartmentTypeId)})))
    return {status:'deferred',field:'associationLinks',appearance,reason:'A live diagram row still references the inverse property'};
  await writeAssociationInverseName(registry,match.elementId,live.NameInv,'',beforeWrite);
  await wrapper.setCustomStyle([{attrName:'startShapeStyle.shape',
    attrValue:directStyle.startShapeStyle.shape}]);
  registry.mutatedAssociations.set(associationOccurrenceId(appearance),{
    elementId:match.elementId,graphic:match.graphic,representation:'removed'});
  return {status:'submitted',field:'associationLinks',representation:'NameInv',appearance,
    lineElementId:match.elementId,reason:'Existing Association inverse role removal submitted'};
}

export async function addAssociationName(appearance,registry,prefixes={},
    beforeWrite=()=>{},placementPolicy='near',settings={}) {
  if ((settings.mergeInverse ?? true) && appearance.inversePartnerIri)
    return addAssociationInverse(appearance,registry,prefixes,beforeWrite,
      placementPolicy,settings.approvedAppearanceIds ?? new Set(),
      settings.updateExistingElements ?? true,settings.importSettings ?? {});
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status==='unique') return {status:'preserved',field:'associationLinks',
    representation:match.representation,appearance,lineElementId:match.elementId};
  if (match.status!=='missing') return {status:'deferred',field:'associationLinks',
    appearance,reason:match.reason};
  if (placementPolicy==='none') return {status:'deferred',appearance,field:'associationLinks',
    reason:'newElementPlacement=none: new Association line placement disabled'};
  const points=generalizationPoints(classBoxGeometry(match.source),classBoxGeometry(match.target));
  if (!points) return {status:'deferred',appearance,field:'associationLinks',
    reason:'Invalid Class positions for Association endpoints'};
  const directStyle=await associationDirectStyle();
  if (!directStyle) return {status:'deferred',appearance,field:'associationLinks',
    reason:'Association_direct style is missing from ElementTypes; refusing incorrect arrow style'};
  await verifyClassBoxForGeneralization(match.source,registry);
  await verifyClassBoxForGeneralization(match.target,registry);
  const src=registry.wrappers.get(match.source.elementId) ||
    await registry.loadExistingElement(match.source.elementId);
  const dst=registry.wrappers.get(match.target.elementId) ||
    await registry.loadExistingElement(match.target.elementId);
  const name=graphicalNameFromIri(appearance.propertyIri,prefixes);
  if (!name) return {status:'deferred',appearance,field:'associationLinks',reason:'Unresolvable property Name'};
  // Validate annotation serialization before inserting a new line: a failed
  // value must not leave behind a partially created Association.
  try {
    validateInitialAssociationPropertyChains(appearance.propertyChains,'',
      settings.importSettings ?? {},prefixes);
    validateInitialAssociationAnnotations(appearance.annotations,
    settings.importSettings ?? {},prefixes);} catch (error) {
    return {status:'deferred',appearance,field:'associationLinks',reason:error.message};
  }
  beforeWrite();
  const wrapper=await createTrackedSyncElement(registry, points,'Association',true,src,dst);
  const id=wrapper?._id?.();
  if (!id || typeof wrapper.setCompartmentValue!=='function' ||
      typeof wrapper.setCustomStyle!=='function') {
    throw new Error('Association inserted without usable element wrapper/compartment/style methods.');
  }
  await wrapper.setCompartmentValue('Name',name,name);
  if (appearance.multiplicity != null && String(appearance.multiplicity)!=='') {
    if (await wrapper.setCompartmentValue('Multiplicity',
        String(appearance.multiplicity),String(appearance.multiplicity))===0)
      throw new Error('Association Multiplicity compartment type unavailable.');
  }
  await setInitialAssociationCharacteristics(wrapper,appearance.characteristics,
    '',settings.importSettings ?? {});
  await setInitialAssociationPropertyRelations(wrapper,appearance,'',
    settings.importSettings ?? {},prefixes);
  await setInitialAssociationAnnotations(wrapper,appearance.annotations,'',
    settings.importSettings ?? {},prefixes);
  await setInitialAssociationPropertyChains(wrapper,appearance.propertyChains,'',
    settings.importSettings ?? {},prefixes);
  await wrapper.setCustomStyle(flattenAssociationStyle(directStyle));
  const semanticKey=associationOccurrenceKey(appearance.propertyIri,
    appearance.domainIri,appearance.rangeIri);
  const graphic={elementId:id,elementTypeName:'Association',type:'Line',
    startElement:match.source.elementId,endElement:match.target.elementId,points,
    semanticKey,semanticKeyStatus:'unique'};
  registry.created.set(semanticKey,id);
  registry.createdGraphics.set(semanticKey,graphic);
  registry.createdAssociations.set(associationOccurrenceId(appearance),{elementId:id,graphic});
  registry.wrappers.set(id,wrapper);
  return {status:'added',field:'associationLinks',representation:'Name',appearance,
    lineElementId:id,points,name};
}

/** Change exactly one Association end's Multiplicity. Keep the existing
 * line/compartment IDs and all unrelated compartments and bend points.
 * This is not a replacement of an entire Association or OWL property record.
 */
export async function updateAssociationMultiplicity(task,registry,prefixes={},
    beforeWrite=()=>{}) {
  const patch=asObject(task?.value);
  const {propertyIri,domainIri,rangeIri}=patch;
  if (![propertyIri,domainIri,rangeIri].every(x=>typeof x==='string' && x))
    return {status:'deferred',field:'associationMultiplicity',
      reason:'Missing unique property IRI / domain / range for Multiplicity'};
  const appearance={propertyIri,domainIri,rangeIri};
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status!=='unique' || match.created || match.representation==='removed')
    return {status:'deferred',field:'associationMultiplicity',appearance,
      reason:match.reason || `Expected an existing Association, found ${match.status}`};
  const field=match.representation==='NameInv' ? 'MultiplicityInv' : 'Multiplicity';
  const next=task.action==='remove' ? '' : String(patch.multiplicity ?? '');
  // Refuse a write if the line, endpoint Class boxes, Name or NameInv
  // changed since readExistingDiagram().
  await verifyAssociationRolesLive(match,registry,prefixes);
  const rows=registry.getCompartmentRows(match.elementId,field);
  if (rows.length>1) return {status:'deferred',field:'associationMultiplicity',appearance,
    reason:`Multiple ${field} compartments on Association`};
  const compartmentType=await CompartmentTypes.findOneAsync({
    name:field,elementTypeId:match.graphic.elementTypeId});
  if (!compartmentType?._id) return {status:'deferred',field:'associationMultiplicity',appearance,
    reason:`${field} compartment type not found`};
  const current=await Compartments.findOneAsync({elementId:match.elementId,
    compartmentTypeId:compartmentType._id});
  const previous=rows[0] ?? null;
  if ((previous && (!current || current._id!==previous.compartmentId ||
          current.compartmentTypeId!==previous.compartmentTypeId ||
          String(associationLiveValue(current))!==String(associationLiveValue(previous)))) ||
      (!previous && current && String(associationLiveValue(current)).trim())) {
    throw new Error(`Association ${field} changed since diagram snapshot.`);
  }
  if (current && ((current.diagramId!=null && current.diagramId!==Session.get('activeDiagram')) ||
      (current.projectId!=null && current.projectId!==Session.get('activeProject')) ||
      (current.versionId!=null && current.versionId!==Session.get('versionId')))) {
    throw new Error(`Association ${field} belongs to a different diagram/project/version.`);
  }
  const old=String(associationLiveValue(current) ?? '');
  if (old===next) return {status:'preserved',field:'associationMultiplicity',
    representation:field,appearance,lineElementId:match.elementId};
  // A remove operation must correspond to the approved, originally-read row.
  if (task.action==='remove' && !old) return {status:'deferred',
    field:'associationMultiplicity',appearance,reason:`Missing ${field} to remove`};
  if (task.action==='remove' && old!==String(patch.multiplicity ?? '')) {
    throw new Error(`Association ${field} removal does not match approved old value.`);
  }
  const wrapper=await registry.loadExistingElement(match.elementId);
  if (typeof wrapper.setCompartmentValue!=='function')
    throw new Error('Association compartment editing method is unavailable.');
  beforeWrite();
  if (await wrapper.setCompartmentValue(field,next,next)===0)
    throw new Error(`${field} write failed: compartment type unavailable`);
  return {status:'submitted',field:'associationMultiplicity',representation:field,
    appearance,lineElementId:match.elementId,previous:old,value:next};
}

/** One Association characteristic, on the selected Name or NameInv end.
 * A flag addition is an edit of an existing Association. A flag removal is a
 * missing compartment/row decision, already approved by syncOntology.
 * Do not modify the other end or unrelated flags. Recheck IDs and values
 * against the live MongoDB record before submitting a compartment write.
 */
export async function updateAssociationCharacteristic(task,registry,prefixes={},
    importSettings={},beforeWrite=()=>{}) {
  const patch=asObject(task?.value);
  const {propertyIri,domainIri,rangeIri,characteristic}=patch;
  if (![propertyIri,domainIri,rangeIri].every(s=>typeof s==='string' && s) ||
      !ASSOCIATION_CHARACTERISTIC_FIELDS[characteristic])
    return {status:'deferred',field:'associationCharacteristic',
      reason:'Unresolved property/domain/range or unsupported characteristic'};
  if (!associationCharacteristicVisible(characteristic,importSettings))
    return {status:'skipped',field:'associationCharacteristic',
      reason:`Import settings disable ${characteristic}`};
  const appearance={propertyIri,domainIri,rangeIri};
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status!=='unique' || match.created || match.representation==='removed')
    return {status:'deferred',field:'associationCharacteristic',appearance,
      reason:match.reason || `Expected existing Association, found ${match.status}`};
  const suffix=match.representation==='NameInv' ? 'Inv' : '';
  const field=ASSOCIATION_CHARACTERISTIC_FIELDS[characteristic][0]+suffix;
  await verifyAssociationRolesLive(match,registry,prefixes);
  const snapshot=registry.getCompartmentRows(match.elementId,field);
  if (snapshot.length>1) return {status:'deferred',field:'associationCharacteristic',
    appearance,reason:`Multiple ${field} compartments found`};
  const type=await CompartmentTypes.findOneAsync({name:field,
    elementTypeId:match.graphic.elementTypeId});
  if (!type?._id) return {status:'deferred',field:'associationCharacteristic',
    appearance,reason:`Compartment type ${field} unavailable`};
  const current=await Compartments.findOneAsync({elementId:match.elementId,
    compartmentTypeId:type._id});
  const previous=snapshot[0] ?? null;
  if (previous && (!current || current._id!==previous.compartmentId ||
      current.compartmentTypeId!==previous.compartmentTypeId ||
      String(associationLiveValue(current))!==String(associationLiveValue(previous))))
    throw new Error(`Association ${field} changed since diagram snapshot.`);
  if (!previous && current && String(associationLiveValue(current)).trim())
    throw new Error(`Association ${field} appeared after diagram snapshot.`);
  if (current && ((current.diagramId!=null && current.diagramId!==Session.get('activeDiagram')) ||
      (current.projectId!=null && current.projectId!==Session.get('activeProject')) ||
      (current.versionId!=null && current.versionId!==Session.get('versionId'))))
    throw new Error(`Association ${field} belongs to another diagram/project/version.`);
  const oldValue=String(associationLiveValue(current) ?? '').trim().toLowerCase();
  const wasTrue=oldValue==='true' || oldValue==='1';
  const enabled=task.action==='add';
  if (enabled===wasTrue) return {status:'preserved',field:'associationCharacteristic',
    representation:field,appearance,lineElementId:match.elementId};
  if (!enabled && !wasTrue) return {status:'deferred',field:'associationCharacteristic',
    appearance,reason:`Cannot remove ${field}: original flag was not enabled`};
  const wrapper=await registry.loadExistingElement(match.elementId);
  if (typeof wrapper.setCompartmentValue!=='function')
    throw new Error('Association characteristic editing method is unavailable.');
  beforeWrite();
  const [nextInput,nextValue]=associationCharacteristicWriteValues(characteristic,enabled);
  if (await wrapper.setCompartmentValue(field,nextInput,nextValue)===0)
    throw new Error(`Cannot update Association ${field}: compartment type unavailable`);
  return {status:'submitted',field:'associationCharacteristic',characteristic,
    representation:field,appearance,lineElementId:match.elementId,
    previous:oldValue,input:nextInput,value:nextValue};
}

export async function removeAssociationName(appearance,registry,prefixes={},
    beforeWrite=()=>{},deleteLine=null,settings={}) {
  if ((settings.mergeInverse ?? true) && appearance.inversePartnerIri) {
    const selected=findAssociationOccurrence(registry,appearance,prefixes);
    if (selected.status==='unique' && selected.representation==='NameInv')
      return removeAssociationInverseRole(appearance,registry,prefixes,beforeWrite,settings);
  }
  const match=findAssociationOccurrence(registry,appearance,prefixes);
  if (match.status!=='unique') return {status:'deferred',field:'associationLinks',
    appearance,reason:match.reason || `Expected one matching Association, found ${match.status}`};
  if (match.created || match.representation!=='Name' ||
      (match.otherRole?.iri && match.otherRole?.name?.trim())) {
    return {status:'deferred',field:'associationLinks',appearance,
      reason:'Shared inverse Association or new line cannot be removed as a Name-only occurrence'};
  }
  const graphic=match.graphic;
  if (typeof Elements?.findOneAsync!=='function' || typeof Elements?.find!=='function' ||
      typeof Compartments?.findOneAsync!=='function') {
    throw new Error('Live Elements/Compartments queries are required for Association deletion.');
  }
  const [live,nameRow]=await Promise.all([
    Elements.findOneAsync({_id:match.elementId}),
    Compartments.findOneAsync({_id:match.nameRow?.compartmentId})
  ]);
  if (!live || live.type!=='Line' || live.elementTypeId!==graphic.elementTypeId ||
      live.startElement!==match.source.elementId || live.endElement!==match.target.elementId ||
      JSON.stringify(live.points)!==JSON.stringify(graphic.points) ||
      (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
      (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
      (live.versionId!=null && live.versionId!==Session.get('versionId'))) {
    throw new Error(`Association ${match.elementId} changed since synchronization.`);
  }
  if (!match.nameRow?.compartmentId || !nameRow ||
      nameRow.elementId!==match.elementId ||
      nameRow.compartmentTypeId!==match.nameRow.compartmentTypeId ||
      (nameRow.input ?? nameRow.value)!==(match.nameRow.input ?? match.nameRow.value) ||
      (nameRow.diagramId!=null && nameRow.diagramId!==Session.get('activeDiagram')) ||
      (nameRow.projectId!=null && nameRow.projectId!==Session.get('activeProject')) ||
      (nameRow.versionId!=null && nameRow.versionId!==Session.get('versionId'))) {
    throw new Error(`Association ${match.elementId} Name changed since synchronization.`);
  }
  // Other endpoint remains empty in the SNAPSHOT; re-read it live as well.
  const inverseRows=registry.getCompartmentRows(match.elementId,'NameInv');
  if (inverseRows.length>1) throw new Error('Ambiguous inverse Name compartments.');
  if (inverseRows.length===1) {
    const snapshot=inverseRows[0];
    const inverseLive=await Compartments.findOneAsync({_id:snapshot.compartmentId});
    if (!inverseLive || inverseLive.elementId!==match.elementId ||
        inverseLive.compartmentTypeId!==snapshot.compartmentTypeId ||
        (inverseLive.input ?? inverseLive.value)!==(snapshot.input ?? snapshot.value) ||
        (inverseLive.input ?? inverseLive.value ?? '').trim()) {
      throw new Error('Association acquired or changed its inverse Name since synchronization.');
    }
  }
  // A NameInv row created after the snapshot must also block deletion.
  // Re-query by its actual CompartmentType rather than only the old row ID.
  if (typeof CompartmentTypes?.findOneAsync!=='function') {
    throw new Error('Cannot verify the live NameInv compartment type.');
  }
  const inverseType=await CompartmentTypes.findOneAsync({
    name:'NameInv',elementTypeId:graphic.elementTypeId});
  if (!inverseType?._id) throw new Error('Association NameInv type unavailable; refusing deletion.');
  const currentInverse=await Compartments.findOneAsync({
    elementId:match.elementId,compartmentTypeId:inverseType._id});
  const expectedInverse=inverseRows[0];
  if (currentInverse && (!expectedInverse || currentInverse._id!==expectedInverse.compartmentId ||
      currentInverse.elementId!==match.elementId ||
      (currentInverse.input ?? currentInverse.value ?? '').trim())) {
    throw new Error('Association NameInv was added or changed after synchronization.');
  }
  if (expectedInverse && !currentInverse) {
    throw new Error('Association NameInv disappeared after synchronization.');
  }
  await verifyClassBoxForGeneralization(match.source,registry);
  await verifyClassBoxForGeneralization(match.target,registry);
  const cursor=Elements.find({diagramId:Session.get('activeDiagram'),$or:[
    {startElement:match.elementId},{endElement:match.elementId}]});
  const dependencies=typeof cursor?.fetchAsync==='function' ? await cursor.fetchAsync() :
    typeof cursor?.fetch==='function' ? cursor.fetch() : null;
  if (!Array.isArray(dependencies) || dependencies.length) {
    throw new Error('Association has unchecked connected graphics.');
  }
  beforeWrite();
  const payload={elements:[match.elementId],elementNames:['Association'],
    diagramId:Session.get('activeDiagram')};
  const outcome=deleteLine ? await deleteLine(payload) : await callDeleteElementsMethod(payload);
  if (outcome===false) throw new Error(`Association deletion rejected: ${match.elementId}`);
  registry.deletedLineIds.add(match.elementId);
  return {status:'removed',field:'associationLinks',representation:'Name',appearance,
    lineElementId:match.elementId};
}


// ---------------------------------------------------------------------------
// Class Restriction lines: ordered Class endpoints + property IRI + inverse.
// Unlike a Class.Keys row, a Restriction is its OWN graphical Line. An OWL
// file may contain several restrictions that collapse onto the same line;
// the planner emits only uniquely matchable graphical outcomes.
// ---------------------------------------------------------------------------
export function restrictionLineKey({subjectIri,fillerIri,propertyIri,inverse=false}={}) {
  return graphicalSemanticKey('Restriction',
    graphicalSemanticKey('Class',subjectIri),
    graphicalSemanticKey('Class',fillerIri),propertyIri,inverse===true);
}
export function findRestrictionLine(registry,restriction) {
  const r=asObject(restriction);
  const {subjectIri,fillerIri,propertyIri}=r;
  if (![subjectIri,fillerIri,propertyIri].every(x=>typeof x==='string' && x))
    return {status:'unresolved',reason:'Restriction has no named Class/Class/Role identity'};
  const source=registry.findByKey(graphicalSemanticKey('Class',subjectIri));
  const target=registry.findByKey(graphicalSemanticKey('Class',fillerIri));
  if (source.status!=='unique' || target.status!=='unique') return {
    status:'unresolved',reason:'Restriction Class endpoints cannot be resolved uniquely',
    source,target};
  const semanticKey=restrictionLineKey(r);
  const found=registry.findByKey(semanticKey);
  // Checking all graphical lines prevents creating a duplicate if the reader
  // failed to assign a unique semantic key to an existing Restriction.
  const candidates=Object.values(registry.diagramElements).filter(g=>
    g?.elementTypeName==='Restriction' && g?.type==='Line' &&
    g.startElement===source.elementId && g.endElement===target.elementId);
  if (found.status==='ambiguous' || found.status==='unresolved') return {
    status:'ambiguous',reason:'Restriction semantic key is ambiguous',source,target};
  if (found.status==='unique') {
    if (!found.graphic || found.graphic.type!=='Line' ||
        found.graphic.elementTypeName!=='Restriction' ||
        found.graphic.startElement!==source.elementId ||
        found.graphic.endElement!==target.elementId ||
        candidates.some(g=>g.elementId!==found.elementId &&
          (g.semanticKey===semanticKey || g.semanticKeyStatus!=='unique'))) return {
      status:'ambiguous',reason:'Restriction key/endpoints or duplicate graphical line mismatch',source,target};
    return {...found,source,target,semanticKey,created:registry.created.has(semanticKey)};
  }
  if (candidates.some(g=>g.semanticKeyStatus!=='unique' ||
      !g.semanticKey)) return {status:'ambiguous',
    reason:'Existing Restriction with unresolved identity at the same endpoints',source,target};
  return {status:'missing',source,target,semanticKey};
}
function restrictionFieldInputs(r,prefixes={}) {
  const role=graphicalNameFromIri(r.propertyIri,prefixes);
  return {Role:role,IsInverse:r.inverse===true?'true':'false',
    Only:r.only===true?'true':'false',Some:r.some===true?'true':'false',
    Multiplicity:r.multiplicity==null?'':String(r.multiplicity)};
}
function restrictionFieldDisplay(name,input,role) {
  if (name==='Role') return role.inverse===true ? `inverse(${input})` : input;
  if (name==='IsInverse') return '';
  if (name==='Some') return input==='true'?'some':'';
  if (name==='Only') return input==='true'?'only':'';
  if (name==='Multiplicity') return input ? `[${input}]` : '';
  return input;
}
function restrictionSnapshotRoot(registry,id,field) {
  const rows=registry.getCompartmentRows(id,field);
  if (rows.length>1) throw new Error(`Restriction has duplicate ${field} roots.`);
  return rows[0] || null;
}
async function restrictionLiveRows(elementId) {
  if (typeof Compartments?.find!=='function')
    throw new Error('Live Compartment cursor is unavailable for Restriction validation.');
  const cur=Compartments.find({elementId});
  if (typeof cur?.fetchAsync==='function') return await cur.fetchAsync();
  if (typeof cur?.fetch==='function') return cur.fetch();
  throw new Error('Live Restriction compartments could not be enumerated.');
}
/** Complete snapshot/live check BEFORE any update or removal. No stale ID,
 * position, value or unexpected new compartment may be silently overwritten.
 */
export async function verifyRestrictionLineLive(match,registry) {
  if (match.status!=='unique' || match.created)
    throw new Error('Only existing uniquely identified Restriction lines can be verified.');
  await verifyClassBoxForGeneralization(match.source,registry);
  await verifyClassBoxForGeneralization(match.target,registry);
  if (typeof Elements?.findOneAsync!=='function')
    throw new Error('Elements live lookup is required for Restriction lines.');
  const live=await Elements.findOneAsync({_id:match.elementId});
  const g=match.graphic;
  if (!live || live.type!=='Line' || live.elementTypeId!==g.elementTypeId ||
      live.startElement!==g.startElement || live.endElement!==g.endElement ||
      JSON.stringify(live.points)!==JSON.stringify(g.points) ||
      (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
      (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
      (live.versionId!=null && live.versionId!==Session.get('versionId')))
    throw new Error(`Restriction ${match.elementId} changed since diagram snapshot.`);
  const snapshot=asObject(registry.compartmentIndex[match.elementId]);
  const oldRoots=Object.values(asObject(snapshot.byId));
  const current=await restrictionLiveRows(match.elementId);
  if (current.length!==oldRoots.length || oldRoots.some(row=>{
    const actual=current.find(c=>c._id===row.compartmentId);
    return !actual || actual.elementId!==match.elementId ||
      actual.compartmentTypeId!==row.compartmentTypeId ||
      JSON.stringify(actual.input ?? null)!==JSON.stringify(row.input ?? null) ||
      JSON.stringify(actual.value ?? null)!==JSON.stringify(row.value ?? null) ||
      (actual.diagramId!=null && actual.diagramId!==Session.get('activeDiagram')) ||
      (actual.projectId!=null && actual.projectId!==Session.get('activeProject')) ||
      (actual.versionId!=null && actual.versionId!==Session.get('versionId'));
  })) throw new Error(`Restriction ${match.elementId} compartments changed since diagram snapshot.`);
  for (const field of ['Role','IsInverse','Only','Some','Multiplicity'])
    restrictionSnapshotRoot(registry,match.elementId,field);
  return current;
}
/** Create a new line only; never recreate an existing line or reposition Class. */
export async function addRestrictionLine(r,registry,prefixes={},beforeWrite=()=>{}) {
  const found=findRestrictionLine(registry,r);
  if (found.status==='unique') return {status:'preserved',field:'restrictionLine',
    lineElementId:found.elementId,restriction:r};
  if (found.status!=='missing') return {status:'deferred',field:'restrictionLine',
    reason:found.reason||found.status,restriction:r};
  const points=generalizationPoints(found.source.graphic?.location,found.target.graphic?.location);
  if (!points) return {status:'deferred',field:'restrictionLine',
    reason:'Restriction endpoints have no usable box coordinates',restriction:r};
  if (!r.some && !r.only && !r.multiplicity) return {status:'deferred',
    field:'restrictionLine',reason:'A Restriction must have a quantifier or cardinality',restriction:r};
  await verifyClassBoxForGeneralization(found.source,registry);
  await verifyClassBoxForGeneralization(found.target,registry);
  const source=registry.wrappers.get(found.source.elementId) ||
    await registry.loadExistingElement(found.source.elementId);
  const target=registry.wrappers.get(found.target.elementId) ||
    await registry.loadExistingElement(found.target.elementId);
  beforeWrite();
  const wrapper=await createTrackedSyncElement(registry, points,'Restriction',true,source,target);
  const id=wrapper?._id?.();
  if (!id || typeof wrapper.setCompartmentValue!=='function' ||
      typeof wrapper.setCompartmentValueAuto!=='function' || !wrapper.obj?.elementTypeId)
    throw new Error('Restriction line wrapper is incomplete after insertion.');
  const fields=restrictionFieldInputs(r,prefixes);
  // setCompartmentValueAuto() returns undefined even when the compartment type
  // is MISSING. Explicitly require all fields we intend to write, rather
  // than misreporting a half-initialized line as successfully synchronized.
  const required=['Role',...['IsInverse','Only','Some','Multiplicity'].filter(name=>
    name==='Multiplicity' ? !!fields[name] : fields[name]==='true')];
  for (const name of required) {
    const type=await CompartmentTypes.findOneAsync({name,
      elementTypeId:wrapper.obj.elementTypeId});
    if (!type?._id) throw new Error(`New Restriction ${name} compartment type unavailable (line ${id}).`);
  }
  if (!fields.Role) throw new Error('Restriction role has no graphical name.');
  if (await wrapper.setCompartmentValue('Role',fields.Role,
    restrictionFieldDisplay('Role',fields.Role,r))===0)
    throw new Error('Restriction Role compartment type is unavailable.');
  for (const name of ['IsInverse','Only','Some','Multiplicity']) {
    if ((name==='Multiplicity' && !fields[name]) ||
        (name!=='Multiplicity' && fields[name]!=='true')) continue;
    if (await wrapper.setCompartmentValueAuto(name,fields[name])===0)
      throw new Error(`Restriction ${name} compartment type is unavailable.`);
  }
  const graphic={elementId:id,elementTypeName:'Restriction',type:'Line',
    startElement:found.source.elementId,endElement:found.target.elementId,
    points,semanticKey:found.semanticKey,semanticKeyStatus:'unique'};
  registry.created.set(found.semanticKey,id);
  registry.createdGraphics.set(found.semanticKey,graphic);
  registry.wrappers.set(id,wrapper);
  return {status:'added',field:'restrictionLine',lineElementId:id,restriction:r,points};
}
/** Update only changed compartment ROOTS; line ID, endpoints and geometry stay. */
export async function updateRestrictionLine(oldLine,newLine,registry,prefixes={},beforeWrite=()=>{}) {
  if (restrictionLineKey(oldLine)!==restrictionLineKey(newLine))
    return {status:'deferred',field:'restrictionLine',reason:'Restriction identity changed; cannot patch a different line'};
  const found=findRestrictionLine(registry,oldLine);
  if (found.status!=='unique' || found.created) return {status:'deferred',
    field:'restrictionLine',reason:found.reason||`Restriction line is ${found.status}`};
  const actual=await verifyRestrictionLineLive(found,registry);
  const before=restrictionFieldInputs(oldLine,prefixes);
  const after=restrictionFieldInputs(newLine,prefixes);
  const changes=['Only','Some','Multiplicity'].filter(name=>before[name]!==after[name]);
  if (!changes.length) return {status:'preserved',field:'restrictionLine',lineElementId:found.elementId};
  // A semantic match is not sufficient if a user has manually changed any
  // checkbox or multiplicity value before the read snapshot; validate both.
  for (const name of ['Role','IsInverse','Only','Some','Multiplicity']) {
    const row=restrictionSnapshotRoot(registry,found.elementId,name);
    const current=row ? actual.find(v=>v._id===row.compartmentId) : null;
    if (!current) {
      if (name==='Role' || before[name] && before[name]!=='false')
        throw new Error(`Restriction expected ${name} compartment is missing.`);
      continue;
    }
    if (String(current.input ?? '')!==before[name])
      throw new Error(`Restriction ${name} does not match the expected OWL value.`);
  }
  const elementTypeId=found.graphic.elementTypeId;
  const planned=[];
  for (const name of changes) {
    const ct=await CompartmentTypes.findOneAsync({name,elementTypeId});
    if (!ct?._id) return {status:'deferred',field:'restrictionLine',
      reason:`Restriction ${name} CompartmentType is unavailable`};
    const row=restrictionSnapshotRoot(registry,found.elementId,name);
    planned.push({name,ct,row,input:after[name]});
  }
  for (const change of planned) {
    beforeWrite();
    if (!change.row) {
      const wrapper=await registry.loadExistingElement(found.elementId);
      if (await wrapper.setCompartmentValueAuto(change.name,change.input)===0)
        throw new Error(`Restriction ${change.name} insertion failed.`);
    } else {
      const mapped=asArray(change.ct.inputType?.values).find(v=>v.input===change.input)?.value;
      const computed=typeof Dialog.buildCompartmentValue==='function'
        ? Dialog.buildCompartmentValue(change.ct,change.input,mapped)
        : restrictionFieldDisplay(change.name,change.input,newLine);
      const outcome=await Utilities.callMeteorMethodAsync('updateCompartment',{
        id:change.row.compartmentId,projectId:Session.get('activeProject'),
        versionId:Session.get('versionId'),input:change.input,value:computed
      });
      if (outcome===false) throw new Error(`Restriction ${change.name} update rejected.`);
    }
  }
  return {status:'submitted',field:'restrictionLine',lineElementId:found.elementId,
    changedCompartments:changes,oldLine,newLine};
}
/** Only delete an approved missing Restriction with no connected dependents. */
export async function removeRestrictionLine(r,registry,beforeWrite=()=>{},deleteLine=null) {
  const found=findRestrictionLine(registry,r);
  if (found.status!=='unique' || found.created) return {status:'deferred',
    field:'restrictionLine',reason:found.reason||`Cannot remove ${found.status} Restriction`};
  if (registry.deletedLineIds.has(found.elementId)) return {status:'preserved',
    field:'restrictionLine',lineElementId:found.elementId};
  await verifyRestrictionLineLive(found,registry);
  if (typeof Elements?.find!=='function')
    throw new Error('Cannot verify connected lines before Restriction deletion.');
  const cur=Elements.find({diagramId:Session.get('activeDiagram'),$or:[
    {startElement:found.elementId},{endElement:found.elementId}]});
  const dependent=typeof cur?.fetchAsync==='function' ? await cur.fetchAsync() :
    typeof cur?.fetch==='function' ? cur.fetch() : null;
  if (!Array.isArray(dependent) || dependent.length) return {status:'deferred',
    field:'restrictionLine',reason:'Restriction has connected elements or dependencies'};
  beforeWrite();
  const payload={elements:[found.elementId],elementNames:['Restriction'],
    diagramId:Session.get('activeDiagram')};
  const outcome=deleteLine ? await deleteLine(payload) : await callDeleteElementsMethod(payload);
  if (outcome===false) throw new Error('Restriction deletion rejected by Meteor.');
  registry.deletedLineIds.add(found.elementId);
  return {status:'removed',field:'restrictionLine',lineElementId:found.elementId,restriction:r};
}

// ---------------------------------------------------------------------------
// Graphical named-Class equivalence/disjointness (binary lines and n-ary boxes).
// Equivalence/disjointness is an unordered pair in the planner. The renderer
// reconciles the accepted pair deltas against the *actual* graphical snapshot,
// selecting the same maximal-clique representation as the normal importer.
// Existing group boxes and their unmodified Line connectors retain their IDs.
// ---------------------------------------------------------------------------
const CLASS_GRAPH_RELATIONS = Object.freeze({
  equivalentClasses: {lineType:'EquivalentClass',groupType:'EquivalentClasses',
    show:'showEquivalentClasses',graph:'showEquivalentClassesType_graph',
    grouping:'showEquivalentClassesGraphicsGroupAsBoxes'},
  disjointWith: {lineType:'Disjoint',groupType:'DisjointClasses',
    show:'showDisjointClasses',graph:'showDisjointClassesType_graph',
    grouping:'showDisjointClassesGraphicsGroupAsBoxes'},
  complementOf: {lineType:'ComplementOf'}
});
const NAMED_GROUP_FIELDS = {
  allDisjointClasses:{relation:'disjointWith',method:'owlgred.sync.changeDisjointClassGroup'},
  allEquivalentClasses:{relation:'equivalentClasses',method:'owlgred.sync.changeEquivalentClassGroup'},
  allDifferent:{relation:OWL_IRI+'differentFrom',method:'owlgred.sync.changeDifferentIndividualsGroup'},
  sameAsGroups:{relation:OWL_IRI+'sameAs',method:'owlgred.sync.changeSameIndividualsGroup'}
};
function isNamedGroupTask(task) {
  return task?.kind==='group' && Object.hasOwn(NAMED_GROUP_FIELDS,task.field) &&
    ['add','remove'].includes(task.action);
}
function isClassGraphTask(t) {
  return t?.kind==='relationship' && t.bucket==='classes' &&
    !!CLASS_GRAPH_RELATIONS[t.field] && ['add','remove'].includes(t.action);
}
function classGraphVisible(field,settings={}) {
  const spec=CLASS_GRAPH_RELATIONS[field];
  return !!spec && (settings.showClasses ?? true)===true &&
    (!spec.show || (settings[spec.show] ?? true)===true) &&
    (!spec.graph || (settings[spec.graph] ?? true)===true);
}
function classPair(a,b) {
  if (typeof a!=='string' || typeof b!=='string' || !a || !b || a===b ||
      a.startsWith('_:') || b.startsWith('_:')) return null;
  return [a,b].sort();
}
function classPairKey(a,b) {const pair=classPair(a,b);return pair?JSON.stringify(pair):null;}
function classGroupKey(members) {return JSON.stringify([...new Set(members)].sort());}

function classGroupMembersFromSnapshot(group,registry) {
  const members=[],connectors=[];
  if (group.semanticKeyStatus!=='unique') return null;
  for (const line of Object.values(registry.diagramElements)) {
    if (line?.startElement!==group.elementId && line?.endElement!==group.elementId) continue;
    if (line.type!=='Line' || line.elementTypeName!=='Line' ||
        line.semanticKeyStatus!=='unique') return null;
    const otherId=line.startElement===group.elementId?line.endElement:line.startElement;
    const member=classIriForElementId(registry,otherId);
    if (!member || members.includes(member)) return null;
    members.push(member);connectors.push({line,member});
  }
  return members.length>=2 ? {members:members.sort(),connectors} : null;
}
function classGraphSnapshot(registry,field) {
  const spec=CLASS_GRAPH_RELATIONS[field],items=[],pairs=new Set(),failures=[];
  for (const g of Object.values(registry.diagramElements)) {
    if (!g || g.elementTypeName!==spec.lineType) continue;
    if (g.semanticKeyStatus!=='unique') {failures.push(`Ambiguous ${g.elementTypeName} ${g.elementId}`);continue;}
    const a=classIriForElementId(registry,g.startElement);
    const b=classIriForElementId(registry,g.endElement);
    const key=classPairKey(a,b);
    if (!key || g.type!=='Line') {failures.push(`Unresolved ${spec.lineType} ${g.elementId}`);continue;}
    items.push({kind:'pair',members:JSON.parse(key),element:g,connectors:[]});
    pairs.add(key);
  }
  return {items,pairs,failures};
}
function classGraphTargets(edges,useGroups) {
  const groups=useGroups?maximalNamedPairCliques(edges):[];
  const covered=new Set();
  for(const members of groups)for(let i=0;i<members.length;i++)
    for(let j=i+1;j<members.length;j++)covered.add(classPairKey(members[i],members[j]));
  return [...groups.map(members=>({kind:'group',members})),
    ...[...edges].filter(key=>!covered.has(key)).sort()
      .map(key=>({kind:'pair',members:JSON.parse(key)}))];
}
function classGraphTaskEdges(tasks) {
  const added=new Set(),removed=new Set();
  for(const task of tasks){
    if(!isClassGraphTask(task))continue;
    const value=task.value;
    const key=Array.isArray(value)&&value.length===2?classPairKey(...value):null;
    if(!key)return {error:'Expected two distinct named Class IRIs in a symmetric relation'};
    if(task.action==='add')added.add(key);else removed.add(key);
  }
  for(const key of added)if(removed.has(key))return {error:`Contradictory add/remove of ${key}`};
  return {added,removed};
}
function classGraphAxiomContent(registry,item) {
  const filled = value => value!=null &&
    typeof value!=='object' && !['','[]','{}'].includes(String(value).trim());
  const nestedFilled = (node,depth=0) => {
    if(!node || typeof node!=='object' || depth>12)return false;
    if(Array.isArray(node))return node.some(child=>nestedFilled(child,depth+1));
    if(Object.prototype.hasOwnProperty.call(node,'Value')) {
      const v=node.Value;
      if(filled(v?.input ?? v?.value ?? v))return true;
    }
    return Object.values(node).some(child=>nestedFilled(child,depth+1));
  };
  return registry.getCompartmentRows(item.element.elementId,'Annotation').some(row=>
    filled(row.input)||filled(row.value)||nestedFilled(row.subCompartments));
}
async function verifyClassGraphElementLive(g) {
  if (typeof Elements?.findOneAsync!=='function') throw new Error('Live Elements lookup is required');
  const live=await Elements.findOneAsync({_id:g.elementId});
  if(!live || live.type!==g.type || live.elementTypeId!==g.elementTypeId ||
     (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
     (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
     (live.versionId!=null && live.versionId!==Session.get('versionId'))) {
    throw new Error(`${g.elementTypeName} ${g.elementId} changed or disappeared`);
  }
  if (g.type==='Line' && (live.startElement!==g.startElement ||
      live.endElement!==g.endElement ||
      JSON.stringify(live.points)!==JSON.stringify(g.points)))
    throw new Error(`${g.elementTypeName} ${g.elementId} endpoints or route changed`);
  if (g.type==='Box' && JSON.stringify(live.location)!==JSON.stringify(g.location))
    throw new Error(`${g.elementTypeName} ${g.elementId} position changed`);
  return live;
}
async function classGraphConnectedIds(id) {
  if(typeof Elements?.find!=='function')throw new Error('Live connected-element lookup required');
  const cursor=Elements.find({diagramId:Session.get('activeDiagram'),$or:[
    {startElement:id},{endElement:id}]});
  const records=typeof cursor?.fetchAsync==='function'?await cursor.fetchAsync():
    typeof cursor?.fetch==='function'?cursor.fetch():null;
  if(!Array.isArray(records))throw new Error('Cannot enumerate live graphical dependencies');
  return records.map(e=>e._id).sort();
}
const COMPLEMENT_LABEL = '<<complementOf>>';

async function verifyLiveComplementPair(left, right, expectedId) {
  const cursor = Elements?.find?.({diagramId: Session.get('activeDiagram'), $or: [
    {startElement: left, endElement: right}, {startElement: right, endElement: left}
  ]});
  const pairs = cursor?.fetchAsync ? await cursor.fetchAsync() : cursor?.fetch?.();
  if (!Array.isArray(pairs)) throw new Error('Cannot verify the live ComplementOf pair');
  const complementIds = [];
  for (const line of pairs) {
    if (line.type !== 'Line') continue;
    const type = await ElementTypes?.findOneAsync?.({_id: line.elementTypeId});
    if (!type?.name) throw new Error('Cannot verify the element type of a line between these Classes');
    if (type.name === 'ComplementOf') complementIds.push(line._id);
  }
  const expected = expectedId ? [expectedId] : [];
  if (JSON.stringify(complementIds) !== JSON.stringify(expected))
    throw new Error('The live ComplementOf pair is duplicated or changed');
}

async function verifyComplementLineContents(graphic, live, registry) {
  const id = graphic.elementId;
  if (live.targetId || live.data || ['style', 'styleId', 'layoutSettings'].some(field =>
      JSON.stringify(live[field] ?? null) !== JSON.stringify(graphic[field] ?? null)))
    throw new Error(`ComplementOf ${id} styling or linked data changed`);
  const index = registry.compartmentIndex[id];
  const expected = index?.all ?? Object.values(asObject(index?.byId));
  if (!index || expected.length > 1 || expected.some(row =>
      row.name !== 'Label' || row.subCompartments != null ||
      !['', COMPLEMENT_LABEL].includes(String(row.input ?? '')) ||
      !['', COMPLEMENT_LABEL].includes(String(row.value ?? ''))))
    throw new Error(`ComplementOf ${id} contains custom or unsupported compartment data`);
  const cursor = Compartments?.find?.({elementId: id});
  const liveRows = cursor?.fetchAsync ? await cursor.fetchAsync() : cursor?.fetch?.();
  // Compare all rows, including any label or annotation added after planning.
  if (!Array.isArray(liveRows) || !storedRowsMatch(expected, liveRows.map(row => storedRowSnapshot(row, 'Label'))))
    throw new Error(`ComplementOf ${id} compartments changed since synchronization`);
}

async function verifyClassGraphItemLive(item,registry) {
  if(classGraphAxiomContent(registry,item))
    throw new Error(`${item.element.elementId} has axiom annotations; manual review required`);
  const live = await verifyClassGraphElementLive(item.element);
  if (item.element.elementTypeName === 'ComplementOf') {
    await verifyLiveComplementPair(live.startElement, live.endElement, item.element.elementId);
    await verifyComplementLineContents(item.element, live, registry);
  }
  const connected=await classGraphConnectedIds(item.element.elementId);
  const expected=item.connectors.map(c=>c.line.elementId).sort();
  if(JSON.stringify(connected)!==JSON.stringify(expected))
    throw new Error(`${item.element.elementId} has unexpected graphical dependencies`);
  for(const connector of item.connectors) {
    await verifyClassGraphElementLive(connector.line);
    const deps=await classGraphConnectedIds(connector.line.elementId);
    if(deps.length)throw new Error(`Connector ${connector.line.elementId} has dependencies`);
  }
  for(const iri of item.members) {
    const cls=registry.findByKey(graphicalSemanticKey('Class',iri));
    await verifyClassBoxForGeneralization(cls,registry);
  }
}
function classGraphPoints(a,b) {return generalizationPoints(a,b);}
function classGraphPosition(registry,members,placed) {
  const centers=[];
  for(const iri of members){
    const match=registry.findByKey(graphicalSemanticKey('Class',iri));
    if(match.status!=='unique' || !validBoxRectangle(match.graphic?.location))return null;
    centers.push(match.graphic.location);
  }
  const x=Math.round(centers.reduce((v,c)=>v+c.x,0)/centers.length);
  const y=Math.round(centers.reduce((v,c)=>v+c.y,0)/centers.length);
  return findFreeClassLocation(registry,placed,{x:x+45,y:y+45,columns:4,gap:25});
}
async function createClassGraphLine(type,a,b,registry,beforeWrite) {
  const left=registry.findByKey(graphicalSemanticKey('Class',a));
  const right=registry.findByKey(graphicalSemanticKey('Class',b));
  if(left.status!=='unique'||right.status!=='unique')
    throw new Error(`Cannot resolve Class line endpoints ${a}, ${b}`);
  await verifyClassBoxForGeneralization(left,registry);
  await verifyClassBoxForGeneralization(right,registry);
  const points=classGraphPoints(left.graphic.location,right.graphic.location);
  if(!points)throw new Error('Cannot route new Class relation line');
  const source=registry.wrappers.get(left.elementId)||await registry.loadExistingElement(left.elementId);
  const target=registry.wrappers.get(right.elementId)||await registry.loadExistingElement(right.elementId);
  beforeWrite();
  const line=await createTrackedSyncElement(registry, points,type,true,source,target);
  if(!line?._id?.())throw new Error(`${type} insertion did not return an element ID`);
  if (type === 'ComplementOf') {
    const result = await line.setCompartmentValue('Label', COMPLEMENT_LABEL, COMPLEMENT_LABEL);
    if (result === false || result === 0) throw new Error('ComplementOf Label could not be written');
  }
  return {status:'added',representation:type,elementId:line._id(),members:[a,b]};
}
async function createClassGroupConnector(groupWrapper,groupRect,iri,registry,beforeWrite) {
  const target=registry.findByKey(graphicalSemanticKey('Class',iri));
  if(target.status!=='unique')throw new Error(`Missing Class ${iri} for group connector`);
  await verifyClassBoxForGeneralization(target,registry);
  const points=classGraphPoints(groupRect,target.graphic.location);
  if(!points)throw new Error('Cannot route Class group connector');
  const targetWrapper=registry.wrappers.get(target.elementId)||await registry.loadExistingElement(target.elementId);
  beforeWrite();
  const connector=await createTrackedSyncElement(registry, points,'Line',true,groupWrapper,targetWrapper);
  if(!connector?._id?.())throw new Error('Group connector insertion failed');
  return {status:'added',representation:'Line',elementId:connector._id(),member:iri};
}
async function createClassGraphGroup(type,members,registry,placed,beforeWrite) {
  const location=classGraphPosition(registry,members,placed);
  if(!location)throw new Error('Unable to place Class relation group');
  for(const iri of members)await verifyClassBoxForGeneralization(
    registry.findByKey(graphicalSemanticKey('Class',iri)),registry);
  beforeWrite();
  const box=await createTrackedSyncElement(registry, location,type,false);
  if(!box?._id?.())throw new Error('Class relation group box creation failed');
  placed.push(location);
  const connectors=[];
  for(const iri of members)connectors.push(
    await createClassGroupConnector(box,location,iri,registry,beforeWrite));
  return {status:'added',representation:type,elementId:box._id(),members,connectors};
}
const storedIdsEqual = (before,after)=>JSON.stringify([...before].sort())===JSON.stringify([...after].sort());

async function synchronizeNamedGroup(task,registry,context,settings,policy,prefixes,placed,beforeWrite) {
  const {action,field,reviewedGroup} = task;
  const {relation,method} = NAMED_GROUP_FIELDS[field];
  const same = field==='sameAsGroups';
  const individuals = same || field==='allDifferent';
  const endpointKind = individuals ? 'Individual' : 'Class';
  const {groupType,grouping} = (individuals ? INDIVIDUAL_GRAPH_RELATIONS : CLASS_GRAPH_RELATIONS)[relation];
  const visible = individuals ? individualGraphVisible : classGraphVisible;
  const equivalent = relation==='equivalentClasses';
  const members = asArray(task.value);
  const base = {field,action,members,representation:groupType};
  const defer = reason=>({...base,status:'deferred',reason});
  const skip = reason=>({...base,status:'skipped',reason});
  if (!visible(relation,settings) || (action==='add' && settings[grouping]===false))
    return skip(`Import settings disable graphical ${groupType} groups`);
  if (action==='add' ? policy.addNewElements===false || policy.newElementPlacement==='none' :
      policy.updateExistingElements===false || policy.missingRelationships!=='delete' &&
        !(reviewedGroup && policy.missingRelationships==='review'))
    return skip(`Sync settings keep the current ${groupType} representation`);
  const minimum = (equivalent || individuals) && action==='remove' ? 2 : 3;
  if (members.length<minimum || new Set(members).size!==members.length || !context?.diagramId || !activeBoxDeletionContext(context))
    return defer(`The active diagram or exact ${endpointKind} membership could not be verified`);
  const match=registry.findByKey(graphicalSemanticKey(groupType,
    ...members.map(iri=>graphicalSemanticKey(endpointKind,iri)).sort()));
  if (action==='add' ? match.status!=='missing' : match.status!=='unique')
    return defer(`The ${groupType} group does not have the expected unique ownership`);
  const endpoints = await readSyncNamedEndpoints(members,registry,context,prefixes,endpointKind);
  if (!endpoints) return defer(`A ${endpointKind} group member no longer has one identifiable Name`);
  if (equivalent || individuals || reviewedGroup) {
    for (const entry of endpoints) {
      entry.relationshipRows = registry.getCompartmentRows(entry.graphic.elementId,
        same ? 'SameIndividuals' : individuals ? 'DifferentIndividuals' : equivalent ? 'EquivalentClasses' : 'DisjointClasses');
    }
  }
  const request = {...context,action,endpoints};
  if (action==='add') {
    const position = individuals ? individualGraphPosition : classGraphPosition;
    const location=position(registry,members,placed);
    if (!location) return defer(`No free position for the ${groupType} group`);
    const routes=endpoints.map(({graphic})=>({endElement:graphic.elementId,
      points:orthogonalBoxRoute(location,graphic.location)}));
    if (routes.some(route=>!route.points)) return defer('A group connector cannot be routed');
    Object.assign(request,{location,routes});
  } else {
    const readMembers = individuals ? individualGroupMembersFromSnapshot : classGroupMembersFromSnapshot;
    const group=readMembers(match.graphic,registry);
    if (!group || classGroupKey(group.members)!==classGroupKey(members))
      return defer(`The group connectors do not match its exact ${endpointKind} members`);
    if (reviewedGroup && (reviewedGroup.id!==match.elementId ||
        !storedIdsEqual(reviewedGroup.connectors,group.connectors.map(item=>item.line.elementId))))
      return defer('The group box or its connectors changed after Review');
    const rows = registry.compartmentIndex[match.elementId]?.all ?? [];
    const legacy = same && rows.some(row=>['AnnotationType','ValueLanguage'].includes(row.name));
    const annotations = await annotationsForRelationshipRemoval(registry,match.elementId,
      ['Annotation'],legacy ? ['Label','AnnotationType','ValueLanguage'] : ['Label'],groupType,members,
      !!reviewedGroup && task.groupReview?.annotations.length>0);
    if (annotations.reason) return defer(annotations.reason);
    let allowLegacyAnnotation = false;
    if (legacy) {
      const current = await readExistingDiagram({...context,axiomAnnotationsOnly:true});
      const owner = current._axiomAnnotationRows[JSON.stringify([groupType,...members])];
      if (owner?.elementId!==match.elementId || owner.ambiguous)
        return defer('The legacy SameAs Annotation owner could not be verified');
      if (owner.legacy?.populated) {
        if (policy.missingCompartmentRows!=='delete' &&
          !(reviewedGroup && task.groupReview?.annotations.length && policy.missingCompartmentRows==='review') ||
          settings.showIndividualAnnotations===false)
          return defer('The import or sync parameters keep the legacy SameAs Annotation');
        allowLegacyAnnotation = true;
      }
    }
    Object.assign(request,{group:match.graphic,connectors:group.connectors.map(item=>item.line),
      rows,allowAnnotations:annotations.rows.length>0,allowLegacyAnnotation,reviewed:!!reviewedGroup});
  }
  if (!activeBoxDeletionContext(context)) return defer('The active diagram changed');
  beforeWrite();
  const result = await Meteor.callAsync(method,request);
  if (result?.status==='deferred') return defer(result.reason);
  const ids = result?.elementIds;
  if (result?.status!==(action==='add'?'added':'removed') || !Array.isArray(ids) ||
      ids.length!==members.length+1 || new Set(ids).size!==ids.length ||
      !ids.every(id=>typeof id==='string' && id) ||
      (action==='remove' && ![match.elementId,...request.connectors.map(line=>line.elementId)].every(id=>ids.includes(id))))
    throw new Error(`The server did not confirm the whole ${groupType} group`);
  if (action==='add') {
    ids.forEach(id=>registry.serverLayoutElementIds.add(id));
    placed.push(request.location);
  } else {
    ids.forEach(id=>registry.deletedLineIds.add(id));
  }
  return {...base,status:result.status,elementId:ids[0]};
}

async function removeReviewedPropertyGroup(task,registry,context,settings,policy,prefixes,beforeWrite) {
  const {bucket,field,pairs,unit,groupReview} = task;
  const result = {field:'propertyGroup',bucket,members:groupReview.members,representation:groupReview.representation,action:'remove'};
  const defer = reason=>({...result,status:'deferred',reason});
  const data = bucket==='dataProperties';
  const family = data?'Data':'Object';
  const relation = field==='superProperties'?'Sub':field==='equivalentProperties'?'Equivalent':'Disjoint';
  if (!policy.updateExistingElements || ![policy.missingRelationships,policy.missingCompartmentRows].includes('review') ||
      [policy.missingRelationships,policy.missingCompartmentRows].includes('keep') ||
      settings['show'+family+'Properties']===false || settings[`show${family}Properties${relation}${family}Properties`]===false ||
      !context?.diagramTypeId || !activeBoxDeletionContext(context)) return defer('The import or sync settings keep the property group');
  const current = await readExistingDiagram(context);
  const exact = savedPropertyGroupRows(current,bucket,field,pairs);
  if (!exact || JSON.stringify(exact)!==JSON.stringify(unit))
    return defer('A property group row or its owner changed after Review');
  const base = field==='superProperties'?'SuperProperties':relation+'Properties';
  const roots = ['Name','NameInv','Attributes',base,base+'Inv'];
  const elementKinds = ['Class','ObjectProperty','DataProperty','Association'];
  const checked = Object.values(current._diagramElements).filter(graphic=>elementKinds.includes(graphic.elementTypeName));
  const evidence = checked.flatMap(graphic=>current._compartmentIndex[graphic.elementId].all
    .filter(row=>roots.includes(row.name)).map(row=>({elementId:graphic.elementId,row})));
  const edits = [];
  for (const item of exact) {
    const {id,elementId,root,type,peers} = item;
    if (type==='Association' && (settings.showClasses===false || settings.showObjectPropertiesType_graph!==true) ||
        type==='Class' && (settings.showClasses===false || !data && settings.showObjectPropertiesType_text!==true))
      return defer('The import settings hide a saved property group row');
    const graphic = current._diagramElements[elementId], previous = registry.diagramElements[elementId];
    const row = current._compartmentIndex[elementId].byId[id];
    const saved = registry.compartmentIndex[elementId]?.byId?.[id];
    if (!saved || !storedRowsMatch([saved],[row]) || !previous ||
        ['elementTypeId','type','location','points','style','styleId','data','targetId','startElement','endElement','layoutSettings']
          .some(key=>JSON.stringify(graphic[key]??null)!==JSON.stringify(previous[key]??null)))
      return defer('A saved property group row or its graphical owner changed');
    const edit = {graphic,row,peers};
    if (root==='Attributes') {
      const expected = await CompartmentTypes.findOneAsync({_id:row.compartmentTypeId});
      if (!expected || expected.name!=='Attributes' || expected.elementTypeId!==graphic.elementTypeId)
        return defer('The Attributes compartment type changed');
      const updated = buildUpdatedClassAttributeRow(row.subCompartments,[],[],
        peers.map(item=>({action:'remove',subfield:field,item})),prefixes);
      edit.after = {subCompartments:updated.subCompartments,input:updated.fullText,
        value:Dialog.buildCompartmentValue(expected,updated.fullText)};
    }
    edits.push(edit);
  }
  if (!activeBoxDeletionContext(context)) return defer('The active diagram changed');
  beforeWrite();
  const outcome = await Meteor.callAsync('owlgred.sync.removeReviewedPropertyGroup',{...context,field,edits,evidence,prefixes});
  if (outcome?.status==='deferred') return defer(outcome.reason);
  if (outcome?.status!=='removed' || !storedIdsEqual(unit.map(item=>item.id),asArray(outcome.compartmentIds)))
    throw new Error('The server did not verify the property group removal');
  for (const edit of edits) if (!edit.after) registry.deletedCompartmentIds.add(edit.row.compartmentId);
  return {...result,status:'removed'};
}

async function deleteClassGraphElements(ids,names,beforeWrite,deleteElements) {
  if(!ids.length)return;
  beforeWrite();
  const payload={elements:ids,elementNames:names,diagramId:Session.get('activeDiagram')};
  const result=deleteElements?await deleteElements(payload):await callDeleteElementsMethod(payload);
  if(result===false)throw new Error('Class relation graphical deletion rejected');
}

/** Run an approved, whole-representation reconciliation for ONE relation type.
 * No modifications occur when the import settings hide these graphics.
 * Ambiguous, annotated or concurrently edited elements are never touched.
 */
export async function reconcileClassRelationGraphics(field,tasks,registry,settings={},
    syncParameters={},options={},beforeWrite=()=>{}) {
  const spec=CLASS_GRAPH_RELATIONS[field];
  if(!spec || !classGraphVisible(field,settings))return [{status:'skipped',field,
    reason:'Graphical Class relation hidden by import settings'}];
  const ops=classGraphTaskEdges(tasks);
  if(ops.error)return [{status:'deferred',field,reason:ops.error}];
  const {added,removed}=ops;
  if(!added.size&&!removed.size)return [];
  if(added.size && syncParameters.addNewElements===false)
    return [{status:'skipped',field,reason:'addNewElements=false'}];
  if(removed.size && syncParameters.missingRelationships!=='delete')
    return [{status:'skipped',field,reason:'missingRelationships is not delete'}];
  const snapshot=classGraphSnapshot(registry,field);
  if(snapshot.failures.length)return [{status:'deferred',field,reason:snapshot.failures.join('; ')}];
  const before=snapshot.pairs;
  const changed=[...added,...removed];
  for(const key of added)if(before.has(key))
    return [{status:'deferred',field,reason:`Already present Class relation ${key} was proposed as new`}];
  for(const key of removed)if(!before.has(key))
    return [{status:'deferred',field,reason:`Class relation ${key} not present in graphical snapshot`}];
  const targetEdges=new Set([...before,...added].filter(key=>!removed.has(key)));
  const grouping=field==='disjointWith' && (settings[spec.grouping] ?? true)===true;
  const existing=snapshot.items;
  // Unchanged components are not an excuse to migrate unrelated graphics
  // merely because the user changed the current import grouping setting.
  // Connected components use the UNION of old/new edges, including removals.
  const neighbors=new Map();
  for(const key of new Set([...before,...targetEdges])) {
    const [a,b]=JSON.parse(key);
    (neighbors.get(a)??(neighbors.set(a,new Set()),neighbors.get(a))).add(b);
    (neighbors.get(b)??(neighbors.set(b,new Set()),neighbors.get(b))).add(a);
  }
  const affected=new Set([...added,...removed].flatMap(key=>JSON.parse(key)));
  const queue=[...affected];
  for(let i=0;i<queue.length;i++)for(const member of neighbors.get(queue[i])||[]) {
    if(!affected.has(member)){affected.add(member);queue.push(member);}
  }
  const protectedItems=new Set();
  for(const item of existing){
    const pairs=[];
    for(let i=0;i<item.members.length;i++)for(let j=i+1;j<item.members.length;j++)
      pairs.push(classPairKey(item.members[i],item.members[j]));
    // Existing group boxes are preserved when grouping is now disabled
    // unless an approved deletion actually changes their member relations.
    if(!item.members.some(iri=>affected.has(iri)) ||
       (!grouping && item.kind==='group' && pairs.every(key=>targetEdges.has(key)))) {
      protectedItems.add(item);
    }
  }
  const protectedEdges=new Set();
  for(const item of protectedItems)for(let i=0;i<item.members.length;i++)
    for(let j=i+1;j<item.members.length;j++)
      protectedEdges.add(classPairKey(item.members[i],item.members[j]));
  const desired=classGraphTargets(new Set([...targetEdges].filter(key=>
    !protectedEdges.has(key))),grouping);
  const used=new Set(protectedItems),assignments=[];
  // First preserve all exact graphical representations.
  for(const target of desired){
    const exact=existing.filter(item=>item.kind===target.kind &&
      classGroupKey(item.members)===classGroupKey(target.members));
    if(exact.length>1)return [{status:'deferred',field,
      reason:`Repeated identical ${target.kind} graphical representations are ambiguous`}];
    if(exact.length){used.add(exact[0]);assignments.push({target,existing:exact[0],exact:true});}
    else assignments.push({target});
  }
  // Reuse a unique group box when its member set changes; don't relocate it.
  for(const assigned of assignments){
    if(assigned.existing || assigned.target.kind!=='group')continue;
    const candidates=existing.filter(item=>item.kind==='group'&&!used.has(item) &&
      item.members.filter(v=>assigned.target.members.includes(v)).length>=2);
    if(candidates.length>1)return [{status:'deferred',field,
      reason:'Several group boxes could represent the changed n-ary relationship'}];
    if(candidates.length===1){assigned.existing=candidates[0];used.add(candidates[0]);}
  }
  const obsolete=existing.filter(item=>!used.has(item));
  const changedAssignments=assignments.filter(a=>!a.exact);
  if (field==='disjointWith' && changedAssignments.some(({target})=>target.kind==='group' &&
      obsolete.some(item=>item.members.every(iri=>target.members.includes(iri)))))
    return [{status:'deferred',field,reason:'Converting existing Disjoint lines into a group requires Review'}];
  const needsInsertion=changedAssignments.some(a=>!a.existing ||
    a.target.members.some(member=>!a.existing.members.includes(member)));
  const needsMutation=obsolete.length || changedAssignments.some(a=>a.existing);
  if(needsMutation && added.size && syncParameters.updateExistingElements===false)
    return [{status:'deferred',field,reason:'updateExistingElements=false: graphical regrouping is disabled'}];
  if(needsInsertion && syncParameters.newElementPlacement==='none')
    return [{status:'deferred',field,reason:'newElementPlacement=none prevents new graphical relations'}];
  if(needsInsertion && syncParameters.addNewElements===false)
    return [{status:'deferred',field,reason:'addNewElements=false prevents replacement graphics'}];
  // Check ALL destination Class boxes, including newly created ones, before
  // any write. A missing endpoint must not leave half of a new group behind.
  const participating=new Set(assignments.flatMap(a=>a.target.members));
  for(const iri of participating){
    const match=registry.findByKey(graphicalSemanticKey('Class',iri));
    if(match.status!=='unique'||!validBoxRectangle(match.graphic?.location))
      return [{status:'deferred',field,reason:`Unresolved or unpositioned Class ${iri}`}];
    try{await verifyClassBoxForGeneralization(match,registry);}
    catch(error){return [{status:'deferred',field,reason:error.message}];}
  }
  if (field === 'complementOf') {
    for (const {target} of changedAssignments) {
      const [a,b] = target.members.map(iri => registry.findByKey(graphicalSemanticKey('Class',iri)).elementId);
      try { await verifyLiveComplementPair(a,b); }
      catch (error) { return [{status:'deferred',field,reason:error.message}]; }
    }
  }
  // Check all old elements BEFORE the first insert/delete. New boxes and lines
  // are then constructed before removing old ones, avoiding lost semantics.
  for(const item of [...obsolete,...changedAssignments.map(a=>a.existing).filter(Boolean)]) {
    try{await verifyClassGraphItemLive(item,registry);}
    catch(error){return [{status:'deferred',field,reason:error.message}];}
  }
  const outcomes=[],placed=[];
  for(const assigned of changedAssignments){
    const {target,existing:item}=assigned;
    if(target.kind==='pair') {
      outcomes.push(await createClassGraphLine(spec.lineType,...target.members,registry,beforeWrite));
    } else if(!item) {
      outcomes.push(await createClassGraphGroup(spec.groupType,target.members,registry,placed,beforeWrite));
    } else {
      const wrapper=await registry.loadExistingElement(item.element.elementId);
      const keep=new Set(target.members);
      for(const member of target.members.filter(v=>!item.members.includes(v)))
        outcomes.push(await createClassGroupConnector(wrapper,item.element.location,member,registry,beforeWrite));
      const toRemove=item.connectors.filter(c=>!keep.has(c.member));
      if(toRemove.length) {
        await deleteClassGraphElements(toRemove.map(c=>c.line.elementId),
          toRemove.map(()=> 'Line'),beforeWrite,options.deleteClassRelationElements);
        for(const c of toRemove)registry.deletedLineIds.add(c.line.elementId);
        outcomes.push({status:'removed',field,representation:'Line',
          groupId:item.element.elementId,members:toRemove.map(c=>c.member)});
      }
      outcomes.push({status:'updated',field,representation:spec.groupType,
        elementId:item.element.elementId,members:target.members});
    }
  }
  // Never delete any element used by a target; snapshot matches were checked.
  // Connector + group deletion is a single Meteor deleteElements request.
  for(const item of obsolete){
    const ids=[...item.connectors.map(c=>c.line.elementId),item.element.elementId];
    const names=[...item.connectors.map(()=> 'Line'),item.element.elementTypeName];
    if (field === 'complementOf') await verifyClassGraphItemLive(item,registry);
    await deleteClassGraphElements(ids,names,beforeWrite,options.deleteClassRelationElements);
    if (field === 'complementOf' && await Elements.findOneAsync({_id: item.element.elementId}))
      throw new Error(`ComplementOf ${item.element.elementId} deletion was not confirmed`);
    ids.forEach(id=>registry.deletedLineIds.add(id));
    outcomes.push({status:'removed',field,representation:item.element.elementTypeName,
      elementId:item.element.elementId,members:item.members});
  }
  if(!outcomes.length)outcomes.push({status:'preserved',field,
    reason:'Existing Class relationship graphics already match approved semantics'});
  return outcomes;
}

// ---------------------------------------------------------------------------
// Graphical same/different individual lines and groups. Uses Object endpoints
// and ordinary Line connectors; leaves textual SameIndividuals/DifferentIndividuals
// paths independent. No new Object boxes are fabricated by this handler.
// ---------------------------------------------------------------------------

/** An Object's _semanticIndex key is ['OWLGrEd',1,'Individual',fullIRI]. */
// ---------------------------------------------------------------------------
// ObjectList - concrete named individuals drawn as table-style JSON rows.
// A box is keyed by owning CLASS IRI, and each Individuals compartment is a
// row keyed by its FIRST JSON entry {id:"IRI", value:...}. Its other entries
// are property cells; _out IDs indicate object facts to the OWLGrEd exporter.
// VisibleIndividualCount is an editor UI choice, never synchronized.
// ---------------------------------------------------------------------------
export function objectListVisible(settings={}) {
  return (settings.showIndividuals??true)===true &&
    settings.showIndividualsType_object===false &&
    settings.showSameIndividualsType_class_list!==true &&
    (settings.showSameIndividualsType_object_list===true ||
     settings.showIndividualsType_object_list===true);
}
function isObjectListTask(task) {
  return task?.kind==='object-list-row' && task.bucket==='classes' &&
    task.field==='objectListRow' && ['add','remove','update'].includes(task.action);
}
export function objectListRowDecode(row,prefixes={}) {
  const node=row?.subCompartments?.Individuals?.Individuals?.Individual;
  let items;
  for(const raw of [node?.input,node?.value]) {
    if(Array.isArray(raw)){items=raw;break;}
    if(typeof raw!=='string') continue;
    try {const v=JSON.parse(raw);if(Array.isArray(v)){items=v;break;}}catch{}
  }
  if(!Array.isArray(items) || !items.length || items[0]?.id!=='IRI' ||
      typeof items[0]?.value!=='string')return {status:'invalid',reason:'Invalid ObjectList Individual JSON'};
  const iri=resolveGraphicalName(items[0].value,prefixes);
  if(!iri)return {status:'invalid',reason:'Unresolved ObjectList individual IRI'};
  for(const cell of items.slice(1)) {
    if(typeof cell?.id!=='string' || typeof cell?.name!=='string' ||
       typeof cell?.value!=='string' || !resolveGraphicalName(cell.name,prefixes) ||
       (cell.id.endsWith('_out') && !resolveGraphicalName(cell.value,prefixes)))
      return {status:'invalid',reason:'Unresolved or unsupported ObjectList cell'};
  }
  return {status:'ok',individualIri:iri,items};
}
function objectListCanonicalCells(items,prefixes={}) {
  const cells=[];
  for(const c of asArray(items).slice(1)) {
    const prop=resolveGraphicalName(c?.name,prefixes);
    const isObject=typeof c?.id==='string' && c.id.endsWith('_out');
    const val=isObject ? resolveGraphicalName(c?.value,prefixes):c?.value;
    if(!prop || typeof val!=='string')return null;
    cells.push(JSON.stringify([prop,isObject?'object':'data',val]));
  }
  return cells.sort();
}
function objectListSameItems(a,b,prefixes={}) {
  const x=objectListCanonicalCells(a,prefixes),y=objectListCanonicalCells(b,prefixes);
  return !!x&&!!y && JSON.stringify(x)===JSON.stringify(y);
}
export function objectListTableText(items) {
  // Legacy single-row diagnostic formatter, retained for callers that do not
  // have the owning Class's actual column definitions. It must NOT be used as
  // the rendered Individuals compartment value.
  const subject=String(items?.[0]?.value??'');
  return [subject,...asArray(items).slice(1).map(cell=>
    `${cell.name}${cell.id?.endsWith('_out')?' →':' ='} ${cell.value}`)].join('  |  ');
}

/** Exact table algorithm used by ManageIndividualList.buildIndividualDisplayTableValues.
 * One root compartment is rendered per individual: the first visible root
 * contains the shared header and separator, later roots contain only cells.
 * Column identity falls back from persisted Attribute/Association IDs to name,
 * as the editor form does when it loads JSON made by the RDF importer.
 */
export function objectListTableDisplayRows(records,columns,visibleCount=null) {
  const cols=[{id:'IRI',name:'IRI'},...asArray(columns).filter(c=>c?.id!=='IRI')];
  const displayRows=asArray(records).map((row,index)=>{
    const valueById={},valueByName={};
    for(const item of asArray(row?.items)){
      const val=String(item?.value??'');
      if(item?.id) valueById[item.id]=val;
      if(item?.name) valueByName[item.name]=val;
    }
    const value=col=>Object.prototype.hasOwnProperty.call(valueById,col.id)
      ? valueById[col.id] : Object.prototype.hasOwnProperty.call(valueByName,col.name)
      ? valueByName[col.name] : '';
    return {rowId:row.rowId??String(index),parts:cols.map(value),iri:value(cols[0])};
  }).filter(row=>row.iri);
  const headers=cols.map(col=>String(col.name||col.id));
  const widths=headers.map(h=>h.length);
  for(const row of displayRows)row.parts.forEach((part,index)=>{
    widths[index]=Math.max(widths[index]||0,part.length);
  });
  const head=headers.map((h,i)=>h.padEnd(widths[i],' ')).join(' │ ');
  const separator=widths.map(w=>'─'.repeat(w)).join('─┼─');
  const limit=Number(visibleCount);
  const visible=Number.isFinite(limit)&&limit>0
    ? Math.min(Math.floor(limit),displayRows.length):displayRows.length;
  const result={};
  displayRows.forEach((row,index)=>{
    const cells=row.parts.map((part,i)=>part.padEnd(widths[i],' ')).join(' │ ');
    result[row.rowId]=index>=visible?'':index===0
      ? `${head}\n${separator}\n${cells}`:cells;
  });
  return result;
}

/** Construct form-compatible column definitions from the actual Class box.
 * Its Attributes are the data/text-object property columns; linked Association
 * ends supply graphical object property columns. The form uses root Mongo IDs
 * (not property IRIs) as column IDs and falls back to matching names.
 */
export async function objectListColumnsForClass(registry,classIri) {
  const columns=[];
  const owner=registry.findByKey(graphicalSemanticKey('Class',classIri));
  if(owner.status!=='unique')return columns;
  const classId=owner.elementId;
  const readRoots=async(elementId,elementTypeId,name)=>{
    if(typeof CompartmentTypes?.findOneAsync==='function' &&
       typeof Compartments?.find==='function'){
      const ct=await CompartmentTypes.findOneAsync({name,elementTypeId});
      if(ct?._id){
        const cursor=Compartments.find({elementId,compartmentTypeId:ct._id});
        if(typeof cursor?.fetchAsync==='function')return await cursor.fetchAsync();
        if(typeof cursor?.fetch==='function')return cursor.fetch();
      }
    }
    return registry.getCompartmentRows(elementId,name).map(c=>({
      ...c,_id:c.compartmentId
    }));
  };
  const liveClass=typeof Elements?.findOneAsync==='function'
    ? await Elements.findOneAsync({_id:classId}):null;
  const classType=liveClass?.elementTypeId ?? owner.graphic?.elementTypeId;
  if(!classType)return columns;
  const attributes=await readRoots(classId,classType,'Attributes');
  attributes.sort((a,b)=>(a.index??0)-(b.index??0));
  for(const row of attributes){
    const name=row?.subCompartments?.Attributes?.Attributes?.Name;
    const raw=name?.input??name?.value;
    if(typeof raw!=='string'||!raw.trim())continue;
    const id=row._id??row.compartmentId;
    if(!id)continue;
    columns.push({id,name:raw,kind:'data'});
  }
  // Reuse the line direction convention of buildObjectPropertyColumns() in
  // manage_individual_list_form.js: start uses Name/_out; end NameInv/_in.
  const graphics=[...Object.values(asObject(registry.diagramElements)),
    ...registry.createdGraphics.values()];
  const seen=new Set();
  for(const line of graphics){
    if(line?.elementTypeName!=='Association'||line.type!=='Line'||
       (line.startElement!==classId && line.endElement!==classId))continue;
    const lineId=line.elementId;
    if(!lineId||seen.has(lineId))continue;
    seen.add(lineId);
    const liveLine=typeof Elements?.findOneAsync==='function'
      ? await Elements.findOneAsync({_id:lineId}):null;
    const lineType=liveLine?.elementTypeId??line.elementTypeId;
    if(!lineType)continue;
    // A reflexive Association participates at both ends of this Class. The
    // form's getLinks() returns one outgoing and one incoming column for it.
    for(const [outgoing,attached] of [[true,line.startElement===classId],
                                      [false,line.endElement===classId]]){
      if(!attached)continue;
      const field=outgoing?'Name':'NameInv';
      const roots=await readRoots(lineId,lineType,field);
      const propName=roots[0]?.input??roots[0]?.value;
      if(typeof propName!=='string'||!propName.trim())continue;
      columns.push({id:`${lineId}_${outgoing?'out':'in'}`,
        name:propName,kind:'object'});
    }
  }
  return columns;
}

function objectListRowTree(items,original=null) {
  // ManageIndividualList expects JSON in nested Individual.input and the IRI
  // in Individual.value. Do not put the display table in either nested field.
  const tree=original && isObject(original)
    ? JSON.parse(JSON.stringify(original)) : {};
  tree.Individuals ||= {};
  tree.Individuals.Individuals ||= {};
  tree.Individuals.Individuals.Individual ||= {};
  const node=tree.Individuals.Individuals.Individual;
  node.input=JSON.stringify(items);
  node.value=String(items?.[0]?.value??'');
  return tree;
}
function objectListRootDisplayValue(type,iri,visibleText) {
  // Same contract as the form's Save handler.
  return typeof Dialog?.buildCompartmentValue==='function'
    ? Dialog.buildCompartmentValue(type,iri,visibleText) : visibleText;
}
function objectListLocation(registry,placed,classIri,placement='near') {
  const occupied=[...Object.values(registry.diagramElements)
    .filter(g=>g?.type==='Box' && validBoxRectangle(g.location)).map(g=>g.location),
    ...placed.filter(validBoxRectangle)];
  // The near policy is anchored on the owning Class box if one exists;
  // auto uses a stable grid. Neither may overlap existing diagram elements.
  const classGraphic=registry.findByKey(graphicalSemanticKey('Class',classIri));
  if(placement==='near' && classGraphic.status==='unique' &&
      validBoxRectangle(classGraphic.graphic?.location)) {
    const box=classGraphic.graphic.location;
    const x0=box.x+box.width+35,y0=box.y;
    for(let radius=0;radius<=28;radius++) {
      for(let dx=-radius;dx<=radius;dx++)for(let dy=-radius;dy<=radius;dy++) {
        if(Math.max(Math.abs(dx),Math.abs(dy))!==radius)continue;
        const rect={x:Math.round(x0+dx*420),y:Math.round(y0+dy*250),
          width:380,height:215};
        if(occupied.every(other=>!collides(rect,other)))return rect;
      }
    }
  }
  for(let i=0;i<1200;i++){
    const rect={x:300+(i%3)*440,y:300+Math.floor(i/3)*270,width:380,height:215};
    if(occupied.every(other=>!collides(rect,other)))return rect;
  }
  throw Error('No safe location found for ObjectList box');
}
function objectListBoxForClass(registry,classIri) {
  const found=registry.findByKey(graphicalSemanticKey('ObjectList',classIri));
  if(found.status==='missing')return found;
  if(found.status!=='unique' || found.graphic?.elementTypeName!=='ObjectList' ||
     found.graphic?.type!=='Box' || !validBoxRectangle(found.graphic.location))
    return {status:'deferred',reason:`ObjectList graphical identity is ${found.status}`};
  return found;
}
function objectListConflictingOwner(registry,individualIri) {
  const found=registry.findByKey(graphicalSemanticKey('Individual',individualIri));
  return found.status!=='missing' ? found.status : null;
}
async function objectListPreflight(registry,found,classIri,prefixes) {
  if(found.status!=='unique')return {status:'deferred',reason:'ObjectList box identity not unique'};
  if(typeof Elements?.findOneAsync!=='function' || typeof Compartments?.findOneAsync!=='function')
    return {status:'deferred',reason:'Live ObjectList lookup unavailable'};
  const graphic=found.graphic, id=found.elementId;
  const live=await Elements.findOneAsync({_id:id});
  if(!live || live.type!=='Box' || live.elementTypeId!==graphic.elementTypeId ||
      JSON.stringify(live.location)!==JSON.stringify(graphic.location) ||
      (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
      (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
      (live.versionId!=null && live.versionId!==Session.get('versionId')))
    return {status:'deferred',reason:'ObjectList element changed since diagram read'};
  const classRows=registry.getCompartmentRows(id,'ClassName');
  if(classRows.length!==1)return {status:'deferred',reason:'ObjectList.ClassName is missing or duplicated'};
  const classLive=await Compartments.findOneAsync({_id:classRows[0].compartmentId});
  if(!classLive || classLive.elementId!==id ||
      classLive.compartmentTypeId!==classRows[0].compartmentTypeId ||
      classLive.input!==classRows[0].input || classLive.value!==classRows[0].value ||
      resolveGraphicalName(classLive.input??classLive.value,prefixes)!==classIri)
    return {status:'deferred',reason:'ObjectList.ClassName changed since diagram read'};
  const rows=registry.getCompartmentRows(id,'Individuals');
  const seen=new Set();
  for(const old of rows){
    const actual=await Compartments.findOneAsync({_id:old.compartmentId});
    if(!actual || actual.elementId!==id ||
       actual.compartmentTypeId!==old.compartmentTypeId ||
       actual.input!==old.input || actual.value!==old.value ||
       JSON.stringify(actual.subCompartments??null)!==JSON.stringify(old.subCompartments??null))
      return {status:'deferred',reason:'ObjectList Individuals row changed since diagram read'};
    const parsed=objectListRowDecode(old,prefixes);
    if(parsed.status!=='ok' || seen.has(parsed.individualIri))
      return {status:'deferred',reason:'Invalid or duplicate ObjectList Individuals row'};
    seen.add(parsed.individualIri);
  }
  if(typeof Compartments.find!=='function')return {status:'deferred',reason:'Cannot inspect live ObjectList row collection'};
  const liveRows=await Compartments.find({elementId:id,
    compartmentTypeId:rows[0]?.compartmentTypeId ||
    (await CompartmentTypes.findOneAsync({name:'Individuals',elementTypeId:live.elementTypeId}))?._id})
    .fetchAsync();
  if(liveRows.length!==rows.length || liveRows.some(r=>!rows.some(o=>o.compartmentId===r._id)))
    return {status:'deferred',reason:'ObjectList row collection changed since diagram read'};
  return {status:'ok',elementId:id,rows};
}
export async function insertObjectListRow(elementId,items,registry,beforeWrite=()=>{},visibleText='') {
  const wrapper=registry.wrappers.get(elementId) || await Create_OWLGrEd_Element(elementId);
  if(!wrapper?.obj?.elementTypeId)throw Error('ObjectList element wrapper or element type missing');
  const ct=await CompartmentTypes.findOneAsync({name:'Individuals',elementTypeId:wrapper.obj.elementTypeId});
  if(!ct?.styles?.[0])throw Error('ObjectList Individuals compartment type/style unavailable');
  const existing=await Compartments.find({elementId,compartmentTypeId:ct._id}).fetchAsync();
  const indexes=existing.map(r=>r.index).filter(Number.isFinite);
  const index=Math.max(ct.index??2,...indexes)+1;
  const iri=String(items?.[0]?.value??'');
  beforeWrite();
  const result=await Utilities.callMeteorMethodAsync('insertCompartment',{compartment:{
    projectId:Session.get('activeProject'),versionId:Session.get('versionId'),
    diagramId:Session.get('activeDiagram'),diagramTypeId:ct.diagramTypeId,
    elementTypeId:ct.elementTypeId,elementId,compartmentTypeId:ct._id,
    index,input:iri,value:objectListRootDisplayValue(ct,iri,visibleText),
    subCompartments:objectListRowTree(items),isObjectRepresentation:false,
    style:ct.styles[0].style,styleId:ct.styles[0].id
  }});
  if(result===false)throw Error('ObjectList row insert rejected');
  return {status:'added',field:'objectListRow',elementId,
    individualIri:iri, ...(typeof result==='string'?{compartmentId:result}:{})};
}
export async function updateObjectListRowViaDialog({compartmentId,elementId,row,items,visibleText=''}) {
  if(typeof CompartmentTypes?.findOneAsync!=='function' ||
     typeof Dialog?.updateCompartmentValue!=='function')
    return {status:'deferred',reason:'In-place ObjectList Dialog API unavailable'};
  const type=await CompartmentTypes.findOneAsync({_id:row.compartmentTypeId});
  if(!type || type.name!=='Individuals' || type.elementTypeId!==row.elementTypeId &&
      row.elementTypeId!=null)throw Error('ObjectList row type mismatch');
  const iri=String(items?.[0]?.value??'');
  const tree=objectListRowTree(items,row.subCompartments);
  const value=objectListRootDisplayValue(type,iri,visibleText);
  const accepted=await Dialog.updateCompartmentValue(
    type,elementId,iri,value,compartmentId,null,null,tree);
  if(accepted===false)throw Error('ObjectList Dialog update rejected');
  return {status:'submitted',field:'objectListRow',elementId,compartmentId};
}

/** Rebuild the entire table after an approved row change, not just its edited
 * row: columns widths, header, and the first visible row can all change. This
 * also handles deletion of the former first row and new ObjectList rows.
 * It uses the current persisted rows; no snapshot IDs or JSON are invented.
 */
async function refreshObjectListDisplay(elementId,registry,prefixes,columns,
  visibleCount,updateRow,beforeWrite) {
  const wrapper=registry.wrappers.get(elementId) || await Create_OWLGrEd_Element(elementId);
  if(!wrapper?.obj?.elementTypeId)return {status:'deferred',reason:'ObjectList wrapper missing at display refresh'};
  const ct=await CompartmentTypes.findOneAsync({name:'Individuals',elementTypeId:wrapper.obj.elementTypeId});
  if(!ct?._id)return {status:'deferred',reason:'ObjectList Individuals type missing at display refresh'};
  const live=await Compartments.find({elementId,compartmentTypeId:ct._id}).fetchAsync();
  live.sort((a,b)=>(a.index??0)-(b.index??0));
  const records=[];const identities=new Set();
  for(const row of live){
    const parsed=objectListRowDecode(row,prefixes);
    if(parsed.status!=='ok' || identities.has(parsed.individualIri))
      return {status:'deferred',reason:'Cannot refresh duplicate/invalid ObjectList rows'};
    identities.add(parsed.individualIri);
    records.push({rowId:row._id,items:parsed.items,row});
  }
  const visible=objectListTableDisplayRows(records,columns,visibleCount);
  let changed=0;
  for(const record of records){
    const row=record.row,iri=String(record.items[0].value);
    const value=objectListRootDisplayValue(ct,iri,visible[record.rowId]??'');
    if(row.input===iri && row.value===value)continue;
    beforeWrite();
    const result=await updateRow({elementId,compartmentId:row._id,
      row,items:record.items,visibleText:visible[record.rowId]??''});
    if(result?.status==='deferred')return result;
    changed++;
  }
  return {status:'ok',changed};
}
export async function synchronizeObjectListClass(classIri,operations,registry,prefixes={},
  settings={},policy={},placed=[],beforeWrite=()=>{},placement='near',
  removeCompartment=removeCompartmentViaMeteor,updateRow=updateObjectListRowViaDialog) {
  const outcomes=[];
  if(!objectListVisible(settings))return [{status:'skipped',field:'objectListRow',reason:'ObjectList mode disabled'}];
  const classMatch=registry.findByKey(graphicalSemanticKey('Class',classIri));
  if(classMatch.status==='ambiguous' || classMatch.status==='unresolved')
    return [{status:'deferred',field:'objectListRow',
      reason:'Owning Class box is ambiguous; cannot derive safe table columns'}];
  const found=objectListBoxForClass(registry,classIri);
  if(found.status==='deferred' || found.status==='ambiguous' || found.status==='unresolved')
    return [{status:'deferred',field:'objectListRow',reason:found.reason||found.status}];
  let id=found.elementId,wrapper=null,rows=[];
  if(found.status==='missing') {
    if(policy.addNewElements===false || placement==='none')
      return [{status:'skipped',field:'objectListRow',reason:'New ObjectList disabled by placement/addNewElements'}];
    if(!operations.some(op=>op.action==='add'))
      return [{status:'deferred',field:'objectListRow',reason:'Cannot create an empty ObjectList only for removals'}];
    const className=graphicalNameFromIri(classIri,prefixes);
    if(!className || resolveGraphicalName(className,prefixes)!==classIri)
      return [{status:'deferred',field:'objectListRow',reason:'Class IRI is not displayable'}];
    // An existing individual Object is a competing graphical owner.
    for(const op of operations){
      if(objectListConflictingOwner(registry,op.value?.individualIri))
        return [{status:'deferred',field:'objectListRow',reason:'Existing Object box owns an individual; migration is deferred'}];
    }
    const location=objectListLocation(registry,placed,classIri,placement);
    beforeWrite();
    wrapper=await createTrackedSyncElement(registry, location,'ObjectList',false);
    id=wrapper?._id?.() ?? wrapper?.obj?._id;
    if(!id || typeof wrapper.setCompartmentValue!=='function')
      throw Error('ObjectList box was created without a usable wrapper');
    const changed=await wrapper.setCompartmentValue('ClassName',className,'Individual list of '+className);
    if(changed===0)throw Error('ObjectList.ClassName type missing');
    registry.registerCreated('ObjectList',classIri,id,{type:'Box',elementTypeName:'ObjectList',location});
    registry.wrappers.set(id,wrapper);placed.push(location);
    outcomes.push({status:'created',field:'objectList',classIri,elementId:id,location});
  } else {
    const checked=await objectListPreflight(registry,found,classIri,prefixes);
    if(checked.status!=='ok')return [{status:'deferred',field:'objectListRow',reason:checked.reason}];
    rows=checked.rows;
    if(policy.updateExistingElements===false)
      return [{status:'skipped',field:'objectListRow',reason:'updateExistingElements=false'}];
  }
  const byIndividual=new Map();
  for(const row of rows){
    const parsed=objectListRowDecode(row,prefixes);
    if(parsed.status!=='ok')return [{status:'deferred',field:'objectListRow',reason:parsed.reason}];
    if(byIndividual.has(parsed.individualIri))return [{status:'deferred',reason:'Duplicate ObjectList rows'}];
    byIndividual.set(parsed.individualIri,{...parsed,row});
  }
  const columns=await objectListColumnsForClass(registry,classIri);
  const countRow=registry.getCompartmentRows(id,'VisibleIndividualCount')[0];
  const visibleCount=countRow?.input??countRow?.value??null;
  const visibleNow=()=>objectListTableDisplayRows(
    [...byIndividual.values()].map(x=>({
      rowId:x.items?.[0]?.value,items:x.items
    })),columns,visibleCount);
  let graphicalRowsChanged=false;
  for(const op of [...operations].sort((a,b)=>(a.action==='remove'?0:1)-(b.action==='remove'?0:1))){
    const iri=op.value?.individualIri;
    if(typeof iri!=='string' || !iri || !op.value?.items?.length) {
      outcomes.push({status:'deferred',field:'objectListRow',reason:'Invalid individual JSON row'});continue;
    }
    const owning=byIndividual.get(iri);
    if(op.action==='add') {
      if(owning || objectListConflictingOwner(registry,iri)) {
        outcomes.push({status:'deferred',field:'objectListRow',individualIri:iri,reason:'Individual already has a graphical owner'});continue;
      }
      byIndividual.set(iri,{items:op.value.items});
      const display=visibleNow();
      const inserted=await insertObjectListRow(id,op.value.items,registry,beforeWrite,
        display[op.value.items[0].value]??'');
      outcomes.push({...inserted,individualIri:iri});
      graphicalRowsChanged=true;
    } else if(op.action==='remove') {
      if(policy.missingRelationships!=='delete' || policy.missingCompartmentRows!=='delete') {
        outcomes.push({status:'skipped',field:'objectListRow',individualIri:iri,reason:'Missing-row and membership deletion not enabled'});continue;
      }
      if(!owning?.row || !objectListSameItems(owning.items,op.oldValue?.items,prefixes)) {
        outcomes.push({status:'deferred',field:'objectListRow',individualIri:iri,reason:'Old JSON row missing or changed'});continue;
      }
      const old=owning.row;
      beforeWrite();
      const accepted=await removeCompartment(old.compartmentId,{field:'objectListIndividuals',
        elementId:id,compartmentTypeId:old.compartmentTypeId,
        expectedRow:old,expectedIndividualIri:iri,prefixes});
      if(accepted===false)throw Error('ObjectList row removal rejected');
      registry.deletedCompartmentIds.add(old.compartmentId);
      byIndividual.delete(iri);
      graphicalRowsChanged=true;
      outcomes.push({status:'removed',field:'objectListRow',individualIri:iri,elementId:id,compartmentId:old.compartmentId});
    } else {
      if(!owning?.row || !objectListSameItems(owning.items,op.oldValue?.items,prefixes)) {
        outcomes.push({status:'deferred',field:'objectListRow',individualIri:iri,reason:'Old row differs from approved change'});continue;
      }
      const oldCells=objectListCanonicalCells(owning.items,prefixes),
        newCells=objectListCanonicalCells(op.value.items,prefixes);
      const remaining=[...newCells];
      const removed=oldCells.some(cell=>{const at=remaining.indexOf(cell);
        if(at<0)return true;remaining.splice(at,1);return false;});
      if(removed && policy.missingCompartmentRows!=='delete') {
        outcomes.push({status:'skipped',field:'objectListRow',individualIri:iri,reason:'Embedded JSON removal not approved'});continue;
      }
      const old=owning.row;
      // One root update preserves its Mongo ID, instead of remove+add.
      const actual=await Compartments.findOneAsync({_id:old.compartmentId});
      if(!actual || actual.elementId!==id ||
          JSON.stringify(actual.subCompartments??null)!==JSON.stringify(old.subCompartments??null)) {
        outcomes.push({status:'deferred',field:'objectListRow',individualIri:iri,reason:'Stale row before update'});continue;
      }
      byIndividual.set(iri,{...owning,items:op.value.items});
      const display=visibleNow();
      beforeWrite();
      const r=await updateRow({compartmentId:old.compartmentId,elementId:id,
        row:{...old,elementTypeId:wrapper?.obj?.elementTypeId||found.graphic?.elementTypeId},
        items:op.value.items,visibleText:display[op.value.items[0].value]??''});
      if(r?.status==='deferred'){
        byIndividual.set(iri,owning);
        outcomes.push({status:'deferred',field:'objectListRow',individualIri:iri,
          reason:r.reason});continue;
      }
      outcomes.push({status:r?.status||'submitted',field:'objectListRow',individualIri:iri,
        compartmentId:old.compartmentId,elementId:id,...r});
      graphicalRowsChanged=true;
    }
  }
  if(graphicalRowsChanged){
    const refreshed=await refreshObjectListDisplay(id,registry,prefixes,columns,
      visibleCount,updateRow,beforeWrite);
    if(refreshed.status!=='ok')outcomes.push({status:'deferred',field:'objectListDisplay',
      reason:refreshed.reason||'Cannot update ObjectList display'});
  }
  return outcomes;
}

function individualIriForGraphElementId(registry,id) {
  const g=registry.diagramElements[id];
  if(!g || g.type!=='Box' || g.elementTypeName!=='Object' ||
      g.semanticKeyStatus!=='unique')return null;
  try {
    const key=JSON.parse(g.semanticKey);
    if(key.length!==4 || key[0]!=='OWLGrEd' || key[1]!==1 ||
       key[2]!=='Individual' || typeof key[3]!=='string')return null;
    const match=registry.findByKey(g.semanticKey);
    return match.status==='unique' && match.elementId===id ? key[3]:null;
  }catch{return null;}
}

/** Verify only identity and geometry: textual rows can be modified in this sync run. */
async function verifyIndividualEndpointForGraph(match,registry) {
  if(match.status!=='unique' || match.graphic?.elementTypeName!=='Object' ||
     match.graphic?.type!=='Box' || !validBoxRectangle(match.graphic.location))
    throw new Error('Individual Object endpoint missing or ambiguous');
  if([...registry.created.values()].includes(match.elementId))return;
  await verifyIndividualGraphElementLive(match.graphic);
  const names=registry.getCompartmentRows(match.elementId,'Name');
  if(names.length!==1 || typeof Compartments?.findOneAsync!=='function')
    throw new Error('Individual Object.Name cannot be verified');
  const stored=await Compartments.findOneAsync({_id:names[0].compartmentId});
  if(!stored || stored.elementId!==match.elementId ||
     stored.compartmentTypeId!==names[0].compartmentTypeId ||
     stored.input!==names[0].input || stored.value!==names[0].value)
    throw new Error('Individual Object.Name changed since diagram read');
}
// ---------------------------------------------------------------------------
// Standalone assertion boxes already present in the diagram.
// NEVER create ObjectPropertyAssertion/DataPropertyAssertion boxes. Existing
// boxes have a stronger ownership claim than LinkObject / Object text rows.
// Their linePropertyObject connectors are part of a single graphical unit.
// Qualifiers are NOT synchronized: populated or concurrently changed qualifier
// roots prevent any mutation or deletion of their owning assertion box.
// ---------------------------------------------------------------------------
const STANDALONE_ASSERTION_FIELDS=Object.freeze({
  objFacts:'ObjectPropertyAssertion',dataFacts:'DataPropertyAssertion'
});
function isStandaloneAssertionTask(task) {
  return task?.kind==='field' && task.bucket==='individuals' &&
    Object.hasOwn(STANDALONE_ASSERTION_FIELDS,task.field) &&
    (task.action==='add'||task.action==='remove');
}
function standaloneFactIdentity(field,fact) {
  if(!fact||typeof fact.p!=='string'||!fact.p)return null;
  if(field==='objFacts')return linkObjectFactValid(fact)
    ?JSON.stringify([fact.p,fact.object,fact.negative===true]):null;
  if(typeof fact.value!=='string' && typeof fact.value!=='number')return null;
  if(fact.lang)return null; // Standalone boxes have no Language compartment.
  return JSON.stringify([fact.p,String(fact.value),fact.dt||XSD_ATTR_IRI+'string',fact.negative===true]);
}
function standaloneDatatype(text,prefixes) {
  if(!text)return XSD_ATTR_IRI+'string';
  const built=Object.entries(NAMED_BOX_BUILTIN_DATATYPES).find(([,values])=>values.has(text));
  return built?built[0]+text:resolveGraphicalName(text,prefixes);
}
function standaloneSnapshotBoxFact(registry,box,field,prefixes) {
  const roots=name=>registry.getCompartmentRows(box.graphic.elementId,name);
  const one=name=>{
    const list=roots(name);
    return list.length===1?list[0]:null;
  };
  const prop=one('Property');
  if(!prop)return null;
  const p=resolveGraphicalName(String(prop.input??prop.value??''),prefixes);
  if(!p)return null;
  const flags=roots('isNegative');
  if(flags.length>1)return null;
  const raw=String(flags[0]?.input??'false').toLowerCase();
  if(!['true','false',''].includes(raw))return null;
  const negative=raw==='true';
  if(field==='objFacts')return {p,object:box.objectIri,negative};
  const value=one('Value');
  if(!value||value.input===undefined||value.input===null||value.input==='')return null;
  const types=roots('Type');
  if(types.length>1)return null;
  const dt=standaloneDatatype(String(types[0]?.input??''),prefixes);
  return dt?{p,value:String(value.input),dt,lang:null,negative}:null;
}
/** Collect unique and *unresolved* boxes for an individual. An unresolved box
 * may own an assertion; never bypass it by creating an alternative line. */
export function standaloneAssertionOwners(registry,subjectIri,field,prefixes={}) {
  const type=STANDALONE_ASSERTION_FIELDS[field];
  if(!type)return [];
  const subject=registry.findByKey(graphicalSemanticKey('Individual',subjectIri));
  if(subject.status!=='unique')return [];
  const boxes=[];
  for(const box of Object.values(registry.diagramElements)) {
    if(box?.elementTypeName!==type||box.type!=='Box')continue;
    const connected=Object.values(registry.diagramElements).filter(g=>
      g?.elementTypeName==='linePropertyObject'&&g.type==='Line'&&
      (g.startElement===box.elementId||g.endElement===box.elementId));
    const incoming=connected.filter(c=>c.endElement===box.elementId);
    const outgoing=connected.filter(c=>c.startElement===box.elementId);
    const source=incoming[0]?.startElement;
    if(source!==subject.elementId)continue;
    const target=outgoing[0]?.endElement;
    const objectIri=target?individualIriForGraphElementId(registry,target):null;
    const key=box.semanticKey;
    const indexed=typeof key==='string'?registry.findByKey(key):null;
    const valid=box.semanticKeyStatus==='unique' && indexed?.status==='unique' &&
      indexed.elementId===box.elementId && connected.every(g=>g.semanticKeyStatus==='unique') &&
      incoming.length===1 && (field==='objFacts'?outgoing.length===1&&!!objectIri:outgoing.length===0);
    const item={graphic:box,connectors:connected,sourceElementId:source,
      targetElementId:target??null,objectIri,valid};
    item.fact=valid?standaloneSnapshotBoxFact(registry,item,field,prefixes):null;
    // Re-derive the key from the *recorded* endpoints/property.
    if(valid&&item.fact) {
      const expected=graphicalSemanticKey(type,item.fact.p,
        graphicalSemanticKey('Individual',subjectIri),
        field==='objFacts'?graphicalSemanticKey('Individual',objectIri):null);
      item.valid=box.semanticKey===expected;
    }else item.valid=false;
    boxes.push(item);
  }
  return boxes;
}
/** A fact claimed by both a standalone box and a LinkObject/Object row is
 * not safely owned by either representation. Do not mutate one copy alone. */
function standaloneCompetingOwner(registry,owner,field,prefixes) {
  if(!owner.fact)return false;
  if(field==='objFacts') {
    return Object.values(registry.diagramElements).some(g=>{
      if(g?.elementTypeName!=='LinkObject'||g.type!=='Line')return false;
      const direct=g.startElement===owner.sourceElementId&&g.endElement===owner.targetElementId;
      const inverse=g.endElement===owner.sourceElementId&&g.startElement===owner.targetElementId;
      if(!direct&&!inverse)return false;
      const role=linkObjectSnapshotRole(registry,g.elementId,direct?'direct':'inverse',prefixes);
      return role.property===owner.fact.p&&role.negative===owner.fact.negative;
    });
  }
  const object=registry.diagramElements[owner.sourceElementId];
  if(!object||object.elementTypeName!=='Object')return false;
  const expected=individualDataFactIdentity(owner.fact);
  for(const root of ['DataPropertyAssertion','NegativeDataPropertyAssertion']) {
    for(const row of registry.getCompartmentRows(object.elementId,root)) {
      if(individualDataFactIdentity(individualDataFactRow(row,root,prefixes))===expected)
        return true;
    }
  }
  return false;
}
function standaloneValueFilled(value) {
  if(value===null||value===undefined)return false;
  if(typeof value==='string')return value.trim()!=='';
  if(Array.isArray(value))return value.some(standaloneValueFilled);
  if(typeof value==='object')return Object.values(value).some(standaloneValueFilled);
  return value===true || (typeof value==='number' && value!==0);
}
function standaloneHasQualifiers(registry,id) {
  return registry.getCompartmentRows(id,'Qualifiers').some(row=>
    standaloneValueFilled(row.input)||standaloneValueFilled(row.value)||
    standaloneValueFilled(row.subCompartments));
}
async function verifyStandaloneAssertionLive(registry,owner,field) {
  if(!owner.valid||!owner.fact)throw Error('Ambiguous standalone assertion box or connector identity');
  const box=owner.graphic;
  if(standaloneHasQualifiers(registry,box.elementId))
    throw Error('Assertion box has Qualifiers; preserving unsupported axiom annotations');
  await verifyIndividualGraphElementLive(box);
  const liveConnections=await individualGraphConnectedIds(box.elementId);
  if(JSON.stringify(liveConnections)!==JSON.stringify(owner.connectors.map(c=>c.elementId).sort()))
    throw Error('Assertion box has additional or changed live connectors');
  for(const line of owner.connectors) {
    await verifyIndividualGraphElementLive(line);
    if((await individualGraphConnectedIds(line.elementId)).length)
      throw Error('Assertion connector has unexpected dependencies');
  }
  const watched=field==='objFacts' ? ['Property','isNegative','Qualifiers'] :
    ['Property','Value','Type','isNegative','Qualifiers'];
  const updates=registry.standaloneEditedRoots?.get(box.elementId)||new Map();
  for(const name of watched) {
    const expected=registry.getCompartmentRows(box.elementId,name);
    if(expected.length>1 && name!=='Qualifiers')throw Error(`Duplicate ${name} roots`);
    const ct=await CompartmentTypes.findOneAsync({elementTypeId:box.elementTypeId,name});
    if(!ct?._id){if(expected.length)throw Error(`${name} CompartmentType missing`);continue;}
    const cursor=Compartments.find({elementId:box.elementId,compartmentTypeId:ct._id});
    const live=typeof cursor?.fetchAsync==='function'?await cursor.fetchAsync():
      typeof cursor?.fetch==='function'?cursor.fetch():null;
    if(!Array.isArray(live)||live.length!==expected.length)
      throw Error(`${name} root count changed since diagram read`);
    for(const old of expected) {
      const row=live.find(c=>c._id===old.compartmentId);
      const edited=updates.get(old.compartmentId);
      if(!row||row.elementId!==box.elementId||row.compartmentTypeId!==old.compartmentTypeId||
        (row.input??null)!==(edited?.input??old.input??null)||
        (row.value??null)!==(edited?.value??old.value??null)||
        JSON.stringify(row.subCompartments??null)!==JSON.stringify(old.subCompartments??null))
        throw Error(`${name} changed since diagram read`);
    }
    if(name==='Qualifiers' && live.some(row=>
      standaloneValueFilled(row.input)||standaloneValueFilled(row.value)||
      standaloneValueFilled(row.subCompartments)))
      throw Error('Existing Qualifiers require manual review');
  }
  // Exact source/target Object IDs are more important than IRI display names.
  const start=registry.findByKey(graphicalSemanticKey('Individual',
    individualIriForGraphElementId(registry,owner.sourceElementId)));
  await verifyIndividualEndpointForGraph(start,registry);
  if(field==='objFacts') {
    const end=registry.findByKey(graphicalSemanticKey('Individual',owner.objectIri));
    await verifyIndividualEndpointForGraph(end,registry);
  }
}
function standaloneWritableFields(field,fact,prefixes) {
  const prop=graphicalNameFromIri(fact.p,prefixes);
  if(!prop||resolveGraphicalName(prop,prefixes)!==fact.p)return null;
  const values={Property:[prop,prop],isNegative:[fact.negative===true?'true':'false','']};
  if(field==='dataFacts') {
    if(standaloneFactIdentity(field,fact)===null||String(fact.value)==='')return null;
    const type=namedBoxBuiltinDatatype(fact.dt||XSD_ATTR_IRI+'string')||
      graphicalNameFromIri(fact.dt||XSD_ATTR_IRI+'string',prefixes);
    if(!type||standaloneDatatype(type,prefixes)!==(fact.dt||XSD_ATTR_IRI+'string'))return null;
    values.Value=[String(fact.value),`Value = ${String(fact.value)}`];
    values.Type=[type,`Type = ${type}`];
  }
  return values;
}
async function updateStandaloneAssertion(registry,owner,field,next,prefixes,beforeWrite) {
  const fields=standaloneWritableFields(field,next,prefixes);
  if(!fields)return {status:'deferred',field,reason:'Unsupported standalone assertion value or datatype'};
  const id=owner.graphic.elementId;
  await verifyStandaloneAssertionLive(registry,owner,field);
  const changes=[];
  for(const [name,[input,value]] of Object.entries(fields)) {
    const roots=registry.getCompartmentRows(id,name);
    if(roots.length!==1) {
      // Do not insert an unverified root while editing an existing box.
      if(name==='isNegative' && !next.negative && roots.length===0)continue;
      return {status:'deferred',field,reason:`Cannot update missing or duplicate ${name} root`};
    }
    const old=roots[0];
    const edited=registry.standaloneEditedRoots?.get(id)?.get(old.compartmentId);
    if((edited?.input??old.input)===input)continue;
    changes.push({row:old,input,value});
  }
  // We don't attempt a multi-compartment transaction. The next execution
  // revalidates each root and reports partial writes if a later one fails.
  for(const change of changes) {
    await verifyStandaloneAssertionLive(registry,owner,field);
    beforeWrite();
    const response=await Utilities.callMeteorMethodAsync('updateCompartment',{
      id:change.row.compartmentId,input:change.input,value:change.value,
      projectId:Session.get('activeProject'),versionId:Session.get('versionId')});
    if(response===false)throw Error('Standalone assertion compartment update rejected');
    registry.standaloneEditedRoots??=new Map();
    if(!registry.standaloneEditedRoots.has(id))registry.standaloneEditedRoots.set(id,new Map());
    registry.standaloneEditedRoots.get(id).set(change.row.compartmentId,{
      input:change.input,value:change.value});
  }
  return {status:changes.length?'submitted':'preserved',field,
    representation:owner.graphic.elementTypeName,elementId:id};
}
async function deleteStandaloneAssertion(registry,owner,field,beforeWrite,deleteElements=null) {
  await verifyStandaloneAssertionLive(registry,owner,field);
  const items=[...owner.connectors,owner.graphic];
  const payload={elements:items.map(g=>g.elementId),
    elementNames:items.map(g=>g.elementTypeName),diagramId:Session.get('activeDiagram')};
  beforeWrite();
  const response=deleteElements?await deleteElements(payload):await callDeleteElementsMethod(payload);
  if(response===false)throw Error('Standalone assertion box deletion rejected');
  for(const g of items)registry.deletedLineIds.add(g.elementId);
  return {status:'removed',field,representation:owner.graphic.elementTypeName,
    elementId:owner.graphic.elementId,connectorIds:owner.connectors.map(c=>c.elementId)};
}
/** Returns null when no existing assertion box owns this change; the established
 * LinkObject / Object-row routes then continue unchanged. */
export async function synchronizeStandaloneAssertionTask(task,tasks,registry,prefixes={},
  settings={},policies={},handled=new Map(),beforeWrite=()=>{},deleteElements=null) {
  if(!isStandaloneAssertionTask(task))return null;
  if(handled.has(task))return handled.get(task);
  const field=task.field,subjectIri=task.iri;
  const visible=(settings.showIndividuals??true)===true &&
    (settings.showIndividualsType_object??true)===true &&
    (settings[field==='objFacts'
      ?(task.value?.negative?'showIndividualsNegativeObjectPropertyAssertions':'showIndividualsObjectPropertyAssertions')
      :(task.value?.negative?'showIndividualsNegativeDataPropertyAssertions':'showIndividualsDataPropertyAssertions')]??true)===true;
  const owners=standaloneAssertionOwners(registry,subjectIri,field,prefixes);
  if(!owners.length)return null;
  const siblings=tasks.filter(t=>isStandaloneAssertionTask(t)&&t.iri===subjectIri&&t.field===field);
  const same=(t,owner)=>standaloneFactIdentity(field,t.value)!==null &&
    standaloneFactIdentity(field,t.value)===standaloneFactIdentity(field,owner.fact);
  const matching=owners.filter(owner=>same(task,owner));
  const owner=matching.length===1?matching[0]:null;
  const fieldResult=(status,reason)=>({status,field,representation:STANDALONE_ASSERTION_FIELDS[field],reason});
  if(owners.some(o=>!o.valid))return fieldResult('deferred',
    'Unresolved standalone assertion box on this Object; ownership is ambiguous');
  if(owners.some(o=>standaloneCompetingOwner(registry,o,field,prefixes)))
    return fieldResult('deferred','Assertion has another graphical or textual owner');
  if(!visible) {
    if(matching.length)return fieldResult('skipped','Import settings hide this assertion');
    return null;
  }
  if(policies.updateExistingElements===false) {
    if(matching.length)return fieldResult('skipped','updateExistingElements=false');
    return null;
  }
  // Pair a removed assertion with one replacement on the SAME graphical owner.
  // For object boxes, the directed endpoints are immutable. For data boxes,
  // property IRI is kept stable; the literal, datatype or sign may change.
  const removed=siblings.filter(t=>t.action==='remove'&&!handled.has(t));
  const added=siblings.filter(t=>t.action==='add'&&!handled.has(t));
  const pairable=(before,after,oldOwner)=>field==='objFacts'
    ?before.object===after.object && oldOwner.objectIri===after.object
    :(before.p===after.p || (owners.length===1 && removed.length===1 && added.length===1));
  for(const r of removed) {
    const candidates=owners.filter(o=>same(r,o));
    if(candidates.length!==1)continue;
    const o=candidates[0];
    const replacements=added.filter(a=>pairable(r.value,a.value,o));
    const competing=removed.filter(rr=>rr!==r&&owners.some(oo=>same(rr,oo))&&
      replacements.some(a=>pairable(rr.value,a.value,oo)));
    if(replacements.length===1 && !competing.length && o.valid) {
      if(task!==r && task!==replacements[0])continue;
      const next=replacements[0].value;
      const nextFlag=field==='objFacts'
        ?(next.negative?'showIndividualsNegativeObjectPropertyAssertions':'showIndividualsObjectPropertyAssertions')
        :(next.negative?'showIndividualsNegativeDataPropertyAssertions':'showIndividualsDataPropertyAssertions');
      if((settings[nextFlag]??true)!==true)return fieldResult('deferred','Replacement is hidden by import settings');
      if(policies.missingCompartmentRows!=='delete') {
        const outcome=fieldResult('skipped','missingCompartmentRows is not delete');
        handled.set(r,outcome);handled.set(replacements[0],outcome);return outcome;
      }
      const result=await updateStandaloneAssertion(registry,o,field,replacements[0].value,prefixes,beforeWrite);
      handled.set(r,{status:result.status==='submitted'?'preserved':result.status,
        field,reason:'Replaced in place; old assertion no longer owns the box'});
      handled.set(replacements[0],result);
      return handled.get(task)||result;
    }
  }
  if(task.action==='add') {
    // Existing standalone boxes are never CREATED for a new assertion.
    return null;
  }
  if(!matching.length)return null;
  if(matching.length!==1||!owner?.valid)
    return fieldResult('deferred','Standalone assertion box identity is ambiguous');
  if(policies.missingRelationships!=='delete'||policies.missingCompartmentRows!=='delete')
    return fieldResult('skipped','Both missingRelationships and missingCompartmentRows must be delete');
  // Never delete an existing box when a new fact with the same endpoints or
  // property was approved but could not be installed safely.
  if(added.length)
    return fieldResult('deferred','Replacement assertion was not safely applied; preserving old box');
  return await deleteStandaloneAssertion(registry,owner,field,beforeWrite,deleteElements);
}

// ---------------------------------------------------------------------------
// Graphical ObjectPropertyAssertion: Object --LinkObject--> Object.
// Property belongs to start -> end; InvProperty to end -> start. Negative
// assertion flags are independent of both property-name compartments.
// Unlike InstanceOf, one line can own two directed, different OWL assertions.
// ---------------------------------------------------------------------------
const LINK_OBJECT_WATCHED=['Property','IsNegativeAssertion','InvProperty','InvIsNegativeAssertion'];
const LINK_OBJECT_RESERVED=new Set([
  'http://www.w3.org/2002/07/owl#sameAs',
  'http://www.w3.org/2002/07/owl#differentFrom'
]);
export function linkObjectGraphicsVisible(settings={}) {
  return (settings.showIndividuals??true)===true &&
    (settings.showIndividualsType_object??true)===true;
}
export function linkObjectFactValid(fact) {
  return !!fact && instanceOfNamedIri(fact.p) &&
    instanceOfNamedIri(fact.object) && !LINK_OBJECT_RESERVED.has(fact.p) &&
    (fact.negative===undefined || typeof fact.negative==='boolean');
}
export function linkObjectFactVisible(fact,settings={}) {
  return linkObjectGraphicsVisible(settings) && linkObjectFactValid(fact) &&
    (settings[fact.negative===true ? 'showIndividualsNegativeObjectPropertyAssertions' :
      'showIndividualsObjectPropertyAssertions']??true)===true;
}
function isLinkObjectTask(task) {
  return task?.bucket==='individuals' && task.field==='objFacts' &&
    ['add','remove'].includes(task.action) &&
    (task.kind==='field' || task.kind==='new-individual-linkobject');
}
function linkObjectSnapshotRole(registry,id,side,prefixes) {
  const propField=side==='direct'?'Property':'InvProperty';
  const flagField=side==='direct'?'IsNegativeAssertion':'InvIsNegativeAssertion';
  const props=registry.getCompartmentRows(id,propField);
  const flags=registry.getCompartmentRows(id,flagField);
  if(props.length>1 || flags.length>1)return {invalid:'Duplicate LinkObject compartment roots'};
  const name=props[0]?.input??props[0]?.value??'';
  const property=String(name).trim() ? resolveGraphicalName(String(name),prefixes) : null;
  if(name && !property)return {invalid:`Unresolved ${propField} IRI`};
  const raw=flags[0]?.input??'';
  if(raw!=='' && raw!==null && raw!==undefined &&
     !['true','false'].includes(String(raw).trim().toLowerCase()))
    return {invalid:`Unsupported ${flagField} checkbox value`};
  if(!property && String(raw).trim().toLowerCase()==='true')
    return {invalid:`${flagField} is checked without a property`};
  return {property,negative:String(raw).trim().toLowerCase()==='true'};
}
function linkObjectState(registry,g,prefixes) {
  registry.linkObjectMutations??=new Map();
  if(registry.linkObjectMutations.has(g.elementId))
    return registry.linkObjectMutations.get(g.elementId);
  const direct=linkObjectSnapshotRole(registry,g.elementId,'direct',prefixes);
  const inverse=linkObjectSnapshotRole(registry,g.elementId,'inverse',prefixes);
  if(direct.invalid||inverse.invalid)return {invalid:direct.invalid||inverse.invalid};
  // The semantic key was calculated by the reader from the endpoints and
  // the ORIGINAL role names. Never trust a mismatched or ambiguous index.
  const startKey=registry.diagramElements[g.startElement]?.semanticKey;
  const endKey=registry.diagramElements[g.endElement]?.semanticKey;
  const expected=startKey && endKey ? graphicalSemanticKey('LinkObject',
    startKey,endKey,direct.property,inverse.property) : null;
  if(!expected || g.semanticKey!==expected ||
     registry.semanticIndex[expected]!==g.elementId)
    return {invalid:'LinkObject graphical semantic key or index mismatches its roles'};
  const state={graphic:g,created:false,roles:{direct,inverse},editedRoots:new Map()};
  registry.linkObjectMutations.set(g.elementId,state);
  return state;
}
function linkObjectStateRole(state,direction) {
  return state.roles[direction];
}
/** Read-only lookup for existing or newly drawn assertion lines. Never match
 * by displayed text alone or silently select one of duplicate assertions. */
export function findLinkObjectFact(registry,subjectIri,fact,prefixes={}) {
  if(!instanceOfNamedIri(subjectIri)||!linkObjectFactValid(fact))
    return {status:'deferred',field:'objFacts',reason:'Object assertion requires named subject, predicate and Object target'};
  // A standalone assertion box with linePropertyObject connectors is an
  // alternative graphical owner. Do not add a duplicate line or remove one
  // representation while the other remains unresolved.
  const assertionKey=graphicalSemanticKey('ObjectPropertyAssertion',fact.p,
    graphicalSemanticKey('Individual',subjectIri),
    graphicalSemanticKey('Individual',fact.object));
  const assertionBox=registry.findByKey(assertionKey);
  if(assertionBox.status!=='missing')
    return {status:'deferred',field:'objFacts',reason:
      'Standalone ObjectPropertyAssertion box also owns these subject/property/object endpoints'};
  const subject=registry.findByKey(graphicalSemanticKey('Individual',subjectIri));
  const object=registry.findByKey(graphicalSemanticKey('Individual',fact.object));
  if(subject.status!=='unique'||object.status!=='unique')
    return {status:'deferred',field:'objFacts',reason:'Object assertion endpoints missing or ambiguous'};
  if(subject.graphic?.elementTypeName!=='Object'||object.graphic?.elementTypeName!=='Object')
    return {status:'deferred',field:'objFacts',reason:'LinkObject requires two Object boxes'};
  if(subject.elementId===object.elementId)
    return {status:'deferred',field:'objFacts',reason:'Self-LinkObject routing is not implemented'};
  const graphics=[...Object.values(registry.diagramElements),
    ...asArray([...registry.createdGraphics.values()])].filter(g=>
    g?.elementTypeName==='LinkObject' && g.type==='Line' &&
    ((g.startElement===subject.elementId&&g.endElement===object.elementId)||
     (g.startElement===object.elementId&&g.endElement===subject.elementId)) &&
    !registry.deletedLineIds.has(g.elementId));
  const matches=[],vacant=[],conflicts=[];
  for(const g of graphics) {
    if(g.semanticKeyStatus && g.semanticKeyStatus!=='unique') {
      conflicts.push(g);continue;
    }
    const state=linkObjectState(registry,g,prefixes);
    if(state.invalid){conflicts.push(g);continue;}
    const direction=g.startElement===subject.elementId?'direct':'inverse';
    const role=linkObjectStateRole(state,direction);
    if(role.property===fact.p && role.negative===(fact.negative===true))
      matches.push({graphic:g,state,direction});
    else if(!role.property && (state.roles[direction==='direct'?'inverse':'direct'].property))
      vacant.push({graphic:g,state,direction});
  }
  if(matches.length>1 || (matches.length && conflicts.length))
    return {status:'deferred',field:'objFacts',reason:'Duplicate/ambiguous LinkObject assertion ownership'};
  if(matches.length)return {status:'unique',field:'objFacts',subject,object,...matches[0]};
  if(conflicts.length)return {status:'deferred',field:'objFacts',reason:'Unresolved LinkObject sharing these endpoints'};
  if(vacant.length>1)return {status:'deferred',field:'objFacts',reason:'Several lines offer an inverse role; manual review needed'};
  return {status:'missing',field:'objFacts',subject,object,vacant:vacant[0]??null};
}
async function verifyLinkObjectForWrite(registry,item) {
  if(item.state.created)return;
  await verifyIndividualGraphElementLive(item.graphic);
  if(!item.state.editedRoots?.size && !item.state.addedRoots?.size) {
    const roots=await verifyNamedBoxCompartmentRoots(registry,item.graphic.elementId,LINK_OBJECT_WATCHED);
    if(roots.status!=='ok')throw Error(roots.reason);
  } else {
    // After our own first edit, the original snapshot is expected to differ.
    // Recheck all roots against the snapshot plus exactly the writes this run
    // has already acknowledged. Any other concurrent edit still fails closed.
    const owner=await Elements.findOneAsync({_id:item.graphic.elementId});
    if(!owner)throw Error('LinkObject vanished after an earlier edit');
    for(const field of LINK_OBJECT_WATCHED) {
      const type=await CompartmentTypes.findOneAsync({name:field,elementTypeId:owner.elementTypeId});
      if(!type?._id)throw Error(`Missing LinkObject ${field} compartment type`);
      const cursor=Compartments.find({elementId:owner._id,compartmentTypeId:type._id});
      const live=typeof cursor?.fetchAsync==='function'?await cursor.fetchAsync():
        typeof cursor?.fetch==='function'?cursor.fetch():null;
      if(!Array.isArray(live))throw Error('Cannot enumerate LinkObject compartments');
      const expected=registry.getCompartmentRows(owner._id,field);
      const added=item.state.addedRoots?.get(field);
      if(live.length!==expected.length+(added?1:0))
        throw Error(`LinkObject ${field} root count changed`);
      if(added && !live.some(r=>r._id===added.compartmentId &&
          r.input===added.input && r.value===added.value))
        throw Error(`New LinkObject ${field} root changed since our write`);
      for(const old of expected){
        const current=live.find(r=>r._id===old.compartmentId);
        const edited=item.state.editedRoots.get(old.compartmentId);
        if(!current||current.elementId!==owner._id||
           (current.input??null)!==(edited?.input??old.input??null)||
           (current.value??null)!==(edited?.value??old.value??null)||
           JSON.stringify(current.subCompartments??null)!==JSON.stringify(old.subCompartments??null))
          throw Error(`LinkObject ${field} changed concurrently`);
      }
    }
  }
  const linked=await individualGraphConnectedIds(item.graphic.elementId);
  if(linked.length)throw Error('LinkObject has unexpected dependent graphical elements');
}
async function setLinkObjectCompartment(registry,item,name,input,display,beforeWrite) {
  const id=item.graphic.elementId;
  const current=registry.getCompartmentRows(id,name);
  if(current.length>1)throw Error(`Duplicate LinkObject ${name} roots`);
  const wrapper=registry.wrappers.get(id)??await registry.loadExistingElement(id);
  const added=item.state.addedRoots?.get(name);
  if(added && !item.state.created) {
    beforeWrite();
    const response=await Utilities.callMeteorMethodAsync('updateCompartment',{
      id:added.compartmentId,input,value:display,
      projectId:Session.get('activeProject'),versionId:Session.get('versionId')});
    if(response===false)throw Error(`Rejected LinkObject ${name} change`);
    item.state.addedRoots.set(name,{...added,input,value:display});
    return;
  }
  if(current.length && !item.state.created){
    beforeWrite();
    const response=await Utilities.callMeteorMethodAsync('updateCompartment',{
      id:current[0].compartmentId,input,value:display,
      projectId:Session.get('activeProject'),versionId:Session.get('versionId')});
    if(response===false)throw Error(`Rejected LinkObject ${name} change`);
    item.state.editedRoots??=new Map();
    item.state.editedRoots.set(current[0].compartmentId,{input,value:display});
  } else {
    beforeWrite();
    const result=await wrapper.setCompartmentValue(name,input,display);
    if(result===0||result===false)throw Error(`Missing LinkObject ${name} compartment type`);
    if(!item.state.created && !current.length) {
      // This must be a newly INSERTED root, not a concurrent pre-existing row
      // that a wrapper happened to overwrite after our snapshot validation.
      if(result!==3)throw Error(`LinkObject ${name} appeared concurrently`);
      const type=await CompartmentTypes.findOneAsync({name,elementTypeId:wrapper.obj.elementTypeId});
      const cursor=Compartments.find({elementId:id,compartmentTypeId:type?._id});
      const live=typeof cursor?.fetchAsync==='function'?await cursor.fetchAsync():
        typeof cursor?.fetch==='function'?cursor.fetch():null;
      if(!Array.isArray(live)||live.length!==1 ||
         live[0].input!==input||live[0].value!==display)
        throw Error(`Cannot validate new LinkObject ${name} root`);
      item.state.addedRoots??=new Map();
      item.state.addedRoots.set(name,storedRowSnapshot(live[0],name));
    }
  }
}
async function linkObjectStyle(name) {
  const type=typeof ElementTypes?.findOneAsync==='function'
    ? await ElementTypes.findOneAsync({name:'LinkObject'})
    : typeof ElementTypes?.findOne==='function'
      ? ElementTypes.findOne({name:'LinkObject'}):null;
  return asArray(type?.styles).find(style=>style.name===name)||null;
}
/** Add a named assertion, reusing a safe inverse slot when available. */
export async function addLinkObjectFact(subjectIri,fact,registry,prefixes={},
    beforeWrite=()=>{},placementPolicy='near') {
  const found=findLinkObjectFact(registry,subjectIri,fact,prefixes);
  if(found.status==='unique')return {status:'preserved',field:'objFacts',representation:'LinkObject',
    lineElementId:found.graphic.elementId,subjectIri,fact};
  if(found.status!=='missing')return {status:'deferred',field:'objFacts',reason:found.reason};
  await verifyIndividualEndpointForGraph(found.subject,registry);
  await verifyIndividualEndpointForGraph(found.object,registry);
  const name=graphicalNameFromIri(fact.p,prefixes);
  if(!name||resolveGraphicalName(name,prefixes)!==fact.p)
    return {status:'deferred',field:'objFacts',reason:'Cannot display object property IRI'};
  if(found.vacant) {
    const item=found.vacant;
    const style=await linkObjectStyle('Link_both_end');
    if(!style)return {status:'deferred',field:'objFacts',reason:'Link_both_end style unavailable'};
    await verifyLinkObjectForWrite(registry,item);
    const propField=item.direction==='direct'?'Property':'InvProperty';
    const flagField=item.direction==='direct'?'IsNegativeAssertion':'InvIsNegativeAssertion';
    await setLinkObjectCompartment(registry,item,propField,name,
      fact.negative===true?'\u27c2'+name:name,beforeWrite);
    if(fact.negative===true)await setLinkObjectCompartment(registry,item,flagField,'true','',beforeWrite);
    const wrapper=registry.wrappers.get(item.graphic.elementId)??
      await registry.loadExistingElement(item.graphic.elementId);
    if(typeof wrapper.setCustomStyle!=='function')throw Error('LinkObject style API missing');
    // Only enable the newly populated arrowhead; preserve custom stroke,
    // geometry, color, style IDs and the already populated opposite end.
    const arrowField=item.direction==='inverse'?'startShapeStyle.shape':'endShapeStyle.shape';
    beforeWrite();await wrapper.setCustomStyle([{attrName:arrowField,
      attrValue:item.direction==='inverse'?style.startShapeStyle.shape:style.endShapeStyle.shape}]);
    item.state.roles[item.direction]={property:fact.p,negative:fact.negative===true};
    return {status:'submitted',field:'objFacts',representation:propField,
      lineElementId:item.graphic.elementId,subjectIri,fact};
  }
  if(placementPolicy==='none')return {status:'deferred',field:'objFacts',reason:'newElementPlacement=none'};
  if(!validBoxRectangle(found.subject.graphic?.location)||
      !validBoxRectangle(found.object.graphic?.location))
    return {status:'deferred',field:'objFacts',reason:'Invalid Object endpoint geometry'};
  const points=generalizationPoints(found.subject.graphic.location,found.object.graphic.location);
  if(!points)return {status:'deferred',field:'objFacts',reason:'Cannot route LinkObject line'};
  const style=await linkObjectStyle('Link_direct');
  if(!style)return {status:'deferred',field:'objFacts',reason:'Link_direct style unavailable'};
  const source=registry.wrappers.get(found.subject.elementId)??
    await registry.loadExistingElement(found.subject.elementId);
  const target=registry.wrappers.get(found.object.elementId)??
    await registry.loadExistingElement(found.object.elementId);
  beforeWrite();
  const wrapper=await createTrackedSyncElement(registry, points,'LinkObject',true,source,target);
  const id=wrapper?._id?.()??wrapper?.obj?._id;
  if(!id||typeof wrapper.setCompartmentValue!=='function')throw Error('LinkObject insertion returned no editable wrapper');
  if(await wrapper.setCompartmentValue('Property',name,
      fact.negative===true?'\u27c2'+name:name)===0)
    throw Error('LinkObject.Property type unavailable');
  if(fact.negative===true && await wrapper.setCompartmentValue('IsNegativeAssertion','true','')===0)
    throw Error('LinkObject.IsNegativeAssertion type unavailable');
  if(typeof wrapper.setCustomStyle!=='function')throw Error('LinkObject style API missing');
  await wrapper.setCustomStyle(flattenAssociationStyle(style));
  const graphic={elementId:id,type:'Line',elementTypeName:'LinkObject',
    startElement:found.subject.elementId,endElement:found.object.elementId,points,
    semanticKeyStatus:'unique'};
  registry.createdGraphics.set(graphicalSemanticKey('NewLinkObject',id),graphic);
  registry.wrappers.set(id,wrapper);
  registry.linkObjectMutations??=new Map();
  registry.linkObjectMutations.set(id,{created:true,graphic,roles:{
    direct:{property:fact.p,negative:fact.negative===true},
    inverse:{property:null,negative:false}}});
  return {status:'added',field:'objFacts',representation:'Property',
    lineElementId:id,subjectIri,fact,points};
}
/** Removing one inverse role must never delete the other end. */
export async function removeLinkObjectFact(subjectIri,fact,registry,prefixes={},
    beforeWrite=()=>{},deleteLine=null) {
  const found=findLinkObjectFact(registry,subjectIri,fact,prefixes);
  if(found.status==='missing')return {status:'skipped',field:'objFacts',reason:'No graphical LinkObject owns this assertion'};
  if(found.status!=='unique')return {status:'deferred',field:'objFacts',reason:found.reason};
  const item=found;
  if(item.state.created)return {status:'deferred',field:'objFacts',reason:'Cannot remove LinkObject created earlier in same execution'};
  await verifyIndividualEndpointForGraph(found.subject,registry);
  await verifyIndividualEndpointForGraph(found.object,registry);
  await verifyLinkObjectForWrite(registry,item);
  const other=item.state.roles[item.direction==='direct'?'inverse':'direct'];
  const root = item.direction==='direct' ? 'Annotation' : 'AnnotationInv';
  const keepRoot = item.direction==='direct' ? 'AnnotationInv' : 'Annotation';
  const id = item.graphic.elementId;
  const {rows,reason} = await annotationsForRelationshipRemoval(registry,id,
    other.property ? [root] : [root,keepRoot],
    other.property ? [...LINK_OBJECT_WATCHED,keepRoot] : LINK_OBJECT_WATCHED,
    'ObjectAssertion',['ObjectAssertion',subjectIri,fact.p,fact.object,fact.negative===true]);
  if (reason) return {status:'deferred',field:'objFacts',reason};
  if (!other.property && rows.some(row=>row.name===keepRoot))
    return {status:'deferred',field:'objFacts',reason:'The unused assertion role still contains annotations'};
  if(other.property) {
    const propField=item.direction==='direct'?'Property':'InvProperty';
    const flagField=item.direction==='direct'?'IsNegativeAssertion':'InvIsNegativeAssertion';
    const style=await linkObjectStyle(item.direction==='direct'?'Link_inverse':'Link_direct');
    if(!style)return {status:'deferred',field:'objFacts',reason:'Remaining-role LinkObject style unavailable'};
    for (const row of rows) {
      beforeWrite();
      if (!await deleteConfiguredAnnotationRow(registry.axiomRemoval.context,item.graphic,row))
        throw new Error('The removed LinkObject role annotation became stale');
      registry.deletedCompartmentIds.add(row.compartmentId);
    }
    await setLinkObjectCompartment(registry,item,propField,'','',beforeWrite);
    if(item.state.roles[item.direction].negative ||
       registry.getCompartmentRows(item.graphic.elementId,flagField).length)
      await setLinkObjectCompartment(registry,item,flagField,'false','',beforeWrite);
    const wrapper=registry.wrappers.get(item.graphic.elementId)??
      await registry.loadExistingElement(item.graphic.elementId);
    if(typeof wrapper.setCustomStyle!=='function')throw Error('LinkObject style API missing');
    const arrowField=item.direction==='inverse'?'startShapeStyle.shape':'endShapeStyle.shape';
    beforeWrite();await wrapper.setCustomStyle([{attrName:arrowField,
      attrValue:item.direction==='inverse'?style.startShapeStyle.shape:style.endShapeStyle.shape}]);
    item.state.roles[item.direction]={property:null,negative:false};
    return {status:'submitted',field:'objFacts',representation:propField,
      lineElementId:item.graphic.elementId,subjectIri,fact};
  }
  const payload={elements:[item.graphic.elementId],elementNames:['LinkObject'],
    diagramId:Session.get('activeDiagram')};
  beforeWrite();
  const result=deleteLine?await deleteLine(payload):await callDeleteElementsMethod(payload);
  if(result===false)throw Error('LinkObject deletion rejected by Meteor');
  registry.deletedLineIds.add(item.graphic.elementId);
  return {status:'removed',field:'objFacts',representation:'LinkObject',
    lineElementId:item.graphic.elementId,subjectIri,fact};
}

// ---------------------------------------------------------------------------
// Graphical ClassAssertion: Object --InstanceOf--> Class.
// The OWLGrEd export grammar uses ClassAssertion(/end /start). A directed
// semantic key is therefore essential; reverse edges are not equivalent.
// Unlike Object.ClassName, several InstanceOf lines may leave one Object.
// ---------------------------------------------------------------------------
export function instanceOfGraphicsVisible(settings={}) {
  return (settings.showClasses??true)===true &&
    (settings.showIndividuals??true)===true &&
    (settings.showIndividualsType_object??true)===true &&
    (settings.showIndividualClassAssertions??true)===true &&
    settings.showClassAssertionsType_graph===true;
}
function isInstanceOfTask(task) {
  return task?.bucket==='individuals' && task.field==='types' &&
    ['add','remove'].includes(task.action) &&
    (task.kind==='new-individual-instanceof' || task.kind==='field');
}
export function instanceOfSemanticKey(individualIri,classIri) {
  return graphicalSemanticKey('InstanceOf',
    graphicalSemanticKey('Individual',individualIri),
    graphicalSemanticKey('Class',classIri));
}
function instanceOfNamedIri(iri) {
  return typeof iri==='string' && !!iri && !iri.startsWith('_:');
}
export function findInstanceOfLine(registry,individualIri,classIri) {
  const field='types',representation='InstanceOf';
  if (!instanceOfNamedIri(individualIri)||!instanceOfNamedIri(classIri))
    return {status:'deferred',field,representation,reason:'Anonymous or missing ClassAssertion endpoint'};
  const individual=registry.findByKey(graphicalSemanticKey('Individual',individualIri));
  const cls=registry.findByKey(graphicalSemanticKey('Class',classIri));
  if (individual.status!=='unique'||cls.status!=='unique')
    return {status:'deferred',field,representation,individual,cls,
      reason:`InstanceOf endpoints are not unique (${individual.status}, ${cls.status})`};
  if (individual.graphic?.elementTypeName!=='Object' || cls.graphic?.elementTypeName!=='Class')
    return {status:'deferred',field,representation,reason:'InstanceOf needs Object -> Class boxes'};
  const key=instanceOfSemanticKey(individualIri,classIri);
  const match=registry.findByKey(key);
  const existing=Object.values(registry.diagramElements).filter(g=>
    g?.elementTypeName==='InstanceOf' && g?.type==='Line' &&
    ((g.startElement===individual.elementId && g.endElement===cls.elementId)||
     (g.startElement===cls.elementId && g.endElement===individual.elementId)));
  if (existing.some(g=>g.startElement!==individual.elementId ||
      g.endElement!==cls.elementId || g.semanticKey!==key ||
      g.semanticKeyStatus!=='unique') || existing.length>1 || match.status==='ambiguous')
    return {status:'deferred',field,representation,key,individual,cls,
      reason:'Ambiguous, reversed, or unresolved InstanceOf representation'};
  if(match.status==='unique') {
    const isNew=registry.created.get(key)===match.elementId;
    if((isNew && existing.length) || (!isNew &&
       (existing.length!==1 || existing[0].elementId!==match.elementId)))
      return {status:'deferred',field,representation,key,individual,cls,
        reason:'InstanceOf graphical index does not match the diagram snapshot'};
    return {status:'unique',field,representation,key,individual,cls,
      elementId:match.elementId,graphic:match.graphic,created:isNew};
  }
  if(match.status!=='missing'||existing.length)
    return {status:'deferred',field,representation,key,individual,cls,
      reason:`InstanceOf graphical identity is ${match.status}`};
  return {status:'missing',field,representation,key,individual,cls};
}

/** Create one directed line without modifying existing Object/Class boxes. */
export async function addInstanceOfLine(individualIri,classIri,registry,beforeWrite=()=>{}) {
  const found=findInstanceOfLine(registry,individualIri,classIri);
  if(found.status==='unique')return {status:'preserved',field:'types',representation:'InstanceOf',
    individualIri,classIri,lineElementId:found.elementId};
  if(found.status!=='missing')return {status:'deferred',field:'types',
    reason:found.reason,individualIri,classIri};
  if(!validBoxRectangle(found.individual.graphic?.location)||
     !validBoxRectangle(found.cls.graphic?.location))
    return {status:'deferred',field:'types',reason:'Invalid InstanceOf endpoint geometry'};
  await verifyIndividualEndpointForGraph(found.individual,registry);
  await verifyClassBoxForGeneralization(found.cls,registry);
  const points=generalizationPoints(found.individual.graphic.location,found.cls.graphic.location);
  if(!points)return {status:'deferred',field:'types',reason:'Cannot route InstanceOf line'};
  const source=registry.wrappers.get(found.individual.elementId) ||
    await registry.loadExistingElement(found.individual.elementId);
  const target=registry.wrappers.get(found.cls.elementId) ||
    await registry.loadExistingElement(found.cls.elementId);
  beforeWrite();
  const line=await createTrackedSyncElement(registry, points,'InstanceOf',true,source,target);
  const id=line?._id?.()??line?.obj?._id;
  if(!id){const err=new Error('InstanceOf inserted without a graphical ID');
    err.elementId=null;throw err;}
  registry.created.set(found.key,id);
  registry.createdGraphics.set(found.key,{elementId:id,
    elementTypeName:'InstanceOf',type:'Line',semanticKey:found.key,
    semanticKeyStatus:'unique',startElement:found.individual.elementId,
    endElement:found.cls.elementId,points});
  registry.wrappers.set(id,line);
  return {status:'added',field:'types',representation:'InstanceOf',individualIri,
    classIri,lineElementId:id,points};
}

/** Removal requires an exact, unchanged live line without dependant graphics. */
export async function removeInstanceOfLine(individualIri,classIri,registry,
  beforeWrite=()=>{},deleteLine=null) {
  const found=findInstanceOfLine(registry,individualIri,classIri);
  if(found.status==='missing')return {status:'skipped',field:'types',
    reason:'No graphical InstanceOf line owns this ClassAssertion',individualIri,classIri};
  if(found.status!=='unique' || found.created)return {status:'deferred',field:'types',
    reason:found.reason||'Unsafe InstanceOf identity',individualIri,classIri};
  if(registry.deletedLineIds.has(found.elementId))return {status:'preserved',field:'types',
    lineElementId:found.elementId};
  await verifyIndividualEndpointForGraph(found.individual,registry);
  await verifyClassBoxForGeneralization(found.cls,registry);
  await verifyIndividualGraphElementLive(found.graphic);
  const contents=registry.getCompartmentRows(found.elementId,'Label');
  // The configured label is a fixed, non-semantic <<instanceOf>> token.
  // A customized label must not be silently discarded.
  if(contents.length>1 || contents.some(r=>
      !['','<<instanceOf>>'].includes(String(r.input??'')) ||
      !['','<<instanceOf>>'].includes(String(r.value??''))))
    return {status:'deferred',field:'types',reason:'InstanceOf label was customized or duplicated'};
  const verified=await verifyNamedBoxCompartmentRoots(registry,found.elementId,['Label']);
  if(verified.status!=='ok')return {status:'deferred',field:'types',reason:verified.reason};
  const annotations = await annotationsForRelationshipRemoval(registry,found.elementId,
    ['Annotation'],['Label'],'ClassAssertion');
  if (annotations.reason) return {status:'deferred',field:'types',reason:annotations.reason};
  const linked=await individualGraphConnectedIds(found.elementId);
  if(linked.length)return {status:'deferred',field:'types',
    reason:'InstanceOf has additional connected graphical elements'};
  const payload={elements:[found.elementId],elementNames:['InstanceOf'],
    diagramId:Session.get('activeDiagram')};
  beforeWrite();
  const response=deleteLine?await deleteLine(payload):await callDeleteElementsMethod(payload);
  if(response===false)throw new Error('InstanceOf deletion was rejected by Meteor');
  registry.deletedLineIds.add(found.elementId);
  return {status:'removed',field:'types',representation:'InstanceOf',individualIri,
    classIri,lineElementId:found.elementId};
}

const INDIVIDUAL_GRAPH_RELATIONS = Object.freeze({
  ['http://www.w3.org/2002/07/owl#sameAs']:{lineType:'SameAsIndivid',groupType:'SameAsIndivids',
    show:'showSameIndividuals',graph:'showSameIndividualsType_graph',
    grouping:'showSameIndividualsGraphicsGroupAsBoxes'},
  ['http://www.w3.org/2002/07/owl#differentFrom']:{lineType:'DifferentIndivid',groupType:'DifferentIndivids',
    show:'showDifferentIndividuals',graph:'showDifferentIndividualsType_graph',
    grouping:'showDifferentIndividualsGraphicsGroupAsBoxes'}
});
function isIndividualGraphTask(t) {
  return t?.kind==='relationship' && t.bucket==='individuals' &&
    !!INDIVIDUAL_GRAPH_RELATIONS[t.field] && ['add','remove'].includes(t.action);
}
function individualGraphVisible(field,settings={}) {
  const spec=INDIVIDUAL_GRAPH_RELATIONS[field];
  return !!spec && (settings.showIndividuals ?? true)===true &&
    (settings.showIndividualsType_object ?? true)===true &&
    (settings[spec.show] ?? true)===true && (settings[spec.graph] ?? true)===true;
}
function individualPair(a,b) {
  if (typeof a!=='string' || typeof b!=='string' || !a || !b || a===b ||
      a.startsWith('_:') || b.startsWith('_:')) return null;
  return [a,b].sort();
}
function individualPairKey(a,b) {const pair=individualPair(a,b);return pair?JSON.stringify(pair):null;}
function individualGroupMembersFromSnapshot(group,registry) {
  const members=[],connectors=[];
  if (group.semanticKeyStatus!=='unique') return null;
  for (const line of Object.values(registry.diagramElements)) {
    if (line?.startElement!==group.elementId && line?.endElement!==group.elementId) continue;
    if (line.type!=='Line' || line.elementTypeName!=='Line' ||
        line.semanticKeyStatus!=='unique') return null;
    const otherId=line.startElement===group.elementId?line.endElement:line.startElement;
    const member=individualIriForGraphElementId(registry,otherId);
    if (!member || members.includes(member)) return null;
    members.push(member);connectors.push({line,member});
  }
  return members.length>=2 ? {members:members.sort(),connectors} : null;
}
function individualGraphSnapshot(registry,lineType) {
  const lines = new Map(), failures = [];
  for (const graphic of Object.values(registry.diagramElements)) {
    if (graphic?.elementTypeName!==lineType) continue;
    const a=individualIriForGraphElementId(registry,graphic.startElement);
    const b=individualIriForGraphElementId(registry,graphic.endElement);
    const pair = individualPairKey(a,b);
    if (!pair || graphic.type!=='Line' || graphic.semanticKeyStatus!=='unique' || lines.has(pair))
      failures.push(`Unresolved or ambiguous ${lineType} ${graphic.elementId}`);
    else lines.set(pair,graphic);
  }
  return {lines,failures};
}
function individualGraphTaskEdges(tasks) {
  const added=new Set(),removed=new Set();
  for(const task of tasks){
    if(!isIndividualGraphTask(task))continue;
    const value=task.value;
    const key=Array.isArray(value)&&value.length===2?individualPairKey(...value):null;
    if(!key)return {error:'Expected two distinct named Individual IRIs in a symmetric relation'};
    if(task.action==='add')added.add(key);else removed.add(key);
  }
  for(const key of added)if(removed.has(key))return {error:`Contradictory add/remove of ${key}`};
  return {added,removed};
}
function individualLineAxiomContent(registry,graphic) {
  const filled = value => value!=null &&
    typeof value!=='object' && !['','[]','{}','()'].includes(String(value).trim());
  const nestedFilled = (node,depth=0) => {
    if(!node || typeof node!=='object' || depth>12)return false;
    if(Array.isArray(node))return node.some(child=>nestedFilled(child,depth+1));
    if(Object.prototype.hasOwnProperty.call(node,'Value')) {
      const v=node.Value;
      if(filled(v?.input ?? v?.value ?? v))return true;
    }
    return Object.values(node).some(child=>nestedFilled(child,depth+1));
  };
  return registry.getCompartmentRows(graphic.elementId,'Annotation').some(row=>
    filled(row.input)||filled(row.value)||nestedFilled(row.subCompartments));
}

async function verifyIndividualGraphElementLive(g) {
  if (typeof Elements?.findOneAsync!=='function') throw new Error('Live Elements lookup is required');
  const live=await Elements.findOneAsync({_id:g.elementId});
  if(!live || live.type!==g.type || live.elementTypeId!==g.elementTypeId ||
     (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
     (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
     (live.versionId!=null && live.versionId!==Session.get('versionId'))) {
    throw new Error(`${g.elementTypeName} ${g.elementId} changed or disappeared`);
  }
  if (g.type==='Line' && (live.startElement!==g.startElement ||
      live.endElement!==g.endElement ||
      JSON.stringify(live.points)!==JSON.stringify(g.points)))
    throw new Error(`${g.elementTypeName} ${g.elementId} endpoints or route changed`);
  if (g.type==='Box' && JSON.stringify(live.location)!==JSON.stringify(g.location))
    throw new Error(`${g.elementTypeName} ${g.elementId} position changed`);
}
async function individualGraphConnectedIds(id) {
  if(typeof Elements?.find!=='function')throw new Error('Live connected-element lookup required');
  const cursor=Elements.find({diagramId:Session.get('activeDiagram'),$or:[
    {startElement:id},{endElement:id}]});
  const records=typeof cursor?.fetchAsync==='function'?await cursor.fetchAsync():
    typeof cursor?.fetch==='function'?cursor.fetch():null;
  if(!Array.isArray(records))throw new Error('Cannot enumerate live graphical dependencies');
  return records.map(e=>e._id).sort();
}
async function verifyIndividualLineRemoval(graphic,registry) {
  if (individualLineAxiomContent(registry,graphic))
    throw new Error(`${graphic.elementId} has axiom annotations; manual review required`);
  await verifyIndividualGraphElementLive(graphic);
  const roots = await verifyNamedBoxCompartmentRoots(registry,graphic.elementId,['Annotation']);
  if (roots.status!=='ok') throw new Error(roots.reason);
  if ((await individualGraphConnectedIds(graphic.elementId)).length)
    throw new Error(`${graphic.elementId} has unexpected graphical dependencies`);
}
function individualGraphPoints(a,b) {return generalizationPoints(a,b);}
function individualGraphPosition(registry,members,placed) {
  const centers=[];
  for(const iri of members){
    const match=registry.findByKey(graphicalSemanticKey('Individual',iri));
    if(match.status!=='unique' || !validBoxRectangle(match.graphic?.location))return null;
    centers.push(match.graphic.location);
  }
  const x=Math.round(centers.reduce((v,c)=>v+c.x,0)/centers.length);
  const y=Math.round(centers.reduce((v,c)=>v+c.y,0)/centers.length);
  return findFreeClassLocation(registry,placed,{x:x+45,y:y+45,columns:4,gap:25});
}
async function createIndividualGraphLine(type,a,b,registry,beforeWrite) {
  const left=registry.findByKey(graphicalSemanticKey('Individual',a));
  const right=registry.findByKey(graphicalSemanticKey('Individual',b));
  if(left.status!=='unique'||right.status!=='unique')
    throw new Error(`Cannot resolve Individual line endpoints ${a}, ${b}`);
  await verifyIndividualEndpointForGraph(left,registry);
  await verifyIndividualEndpointForGraph(right,registry);
  const points=individualGraphPoints(left.graphic.location,right.graphic.location);
  if(!points)throw new Error('Cannot route new Individual relation line');
  const source=registry.wrappers.get(left.elementId)||await registry.loadExistingElement(left.elementId);
  const target=registry.wrappers.get(right.elementId)||await registry.loadExistingElement(right.elementId);
  beforeWrite();
  const line=await createTrackedSyncElement(registry, points,type,true,source,target);
  if(!line?._id?.())throw new Error(`${type} insertion did not return an element ID`);
  return {status:'added',representation:type,elementId:line._id(),members:[a,b]};
}
async function deleteIndividualGraphElements(ids,names,beforeWrite,deleteElements) {
  if(!ids.length)return;
  beforeWrite();
  const payload={elements:ids,elementNames:names,diagramId:Session.get('activeDiagram')};
  const result=deleteElements?await deleteElements(payload):await callDeleteElementsMethod(payload);
  if(result===false)throw new Error('Individual relation graphical deletion rejected');
}

/** Reconcile exact binary Individual relationships. Standalone groups have
 * their own planner and server-verified mutation path.
 */
export async function reconcileIndividualRelationGraphics(field,tasks,registry,settings={},
    syncParameters={},options={},beforeWrite=()=>{}) {
  const spec = INDIVIDUAL_GRAPH_RELATIONS[field];
  const skipped = reason=>[{status:'skipped',field,reason}];
  const deferred = reason=>[{status:'deferred',field,reason}];
  if (!spec || !individualGraphVisible(field,settings))
    return skipped('Graphical Individual relation hidden by import settings');
  const ops = individualGraphTaskEdges(tasks);
  if (ops.error) return deferred(ops.error);
  const {added,removed} = ops;
  if (!added.size && !removed.size) return [];
  if (added.size && (syncParameters.addNewElements===false || syncParameters.newElementPlacement==='none'))
    return skipped('Sync settings disable new graphical Individual relations');
  if (removed.size && (syncParameters.updateExistingElements===false || syncParameters.missingRelationships!=='delete'))
    return skipped('Sync settings keep existing graphical Individual relations');

  const {lines,failures} = individualGraphSnapshot(registry,spec.lineType);
  if (failures.length) return deferred(failures.join('; '));
  for (const key of added) if (lines.has(key))
    return deferred(`Already present Individual relation ${key} was proposed as new`);
  for (const key of removed) if (!lines.has(key))
    return deferred(`Individual relation ${key} not present in graphical snapshot`);

  const participating = new Set([...added,...removed].flatMap(key=>JSON.parse(key)));
  try {
    for (const iri of participating)
      await verifyIndividualEndpointForGraph(registry.findByKey(graphicalSemanticKey('Individual',iri)),registry);
    for (const key of removed) await verifyIndividualLineRemoval(lines.get(key),registry);
  } catch (error) {
    return deferred(error.message);
  }

  const outcomes = [];
  for (const key of added)
    outcomes.push(await createIndividualGraphLine(spec.lineType,...JSON.parse(key),registry,beforeWrite));
  for (const key of removed) {
    const {elementId,elementTypeName} = lines.get(key);
    await deleteIndividualGraphElements([elementId],[elementTypeName],beforeWrite,options.deleteIndividualRelationElements);
    registry.deletedLineIds.add(elementId);
    outcomes.push({status:'removed',field,representation:elementTypeName,elementId,members:JSON.parse(key)});
  }
  return outcomes;
}

// ---------------------------------------------------------------------------
// AnnotationProperty and DataType BOXES. No ConnectorDataType or other link
// is created, modified or deleted by these handlers.
// ---------------------------------------------------------------------------
// Named individuals as Object boxes. This is intentionally restricted to the
// fields actually stored on Object: ClassName, Annotation, and positive or
// negative DataPropertyAssertion rows. InstanceOf, LinkObject and graphical
// same/different individuals are distinct relationship features.
// ---------------------------------------------------------------------------
const INDIVIDUAL_TEXT_RELATIONS=Object.freeze({
  ['http://www.w3.org/2002/07/owl#sameAs']:{row:'SameIndividuals',enabled:'showSameIndividuals',text:'showSameIndividualsType_text'},
  ['http://www.w3.org/2002/07/owl#differentFrom']:{row:'DifferentIndividuals',enabled:'showDifferentIndividuals',text:'showDifferentIndividualsType_text'}
});
function isIndividualTextRelationTask(task) {
  return task?.kind==='relationship' && task.bucket==='individuals' &&
    !!INDIVIDUAL_TEXT_RELATIONS[task.field] &&
    (task.action==='add'||task.action==='remove');
}
function individualTextRelationVisible(field,settings={}) {
  const c=INDIVIDUAL_TEXT_RELATIONS[field];
  return c && individualBoxesVisible(settings) &&
    (settings[c.enabled]??true)===true && (settings[c.text]??true)===true;
}
function individualTextRelationRows(registry,id,rowName,target,prefixes) {
  return registry.getCompartmentRows(id,rowName).filter(row=>
    !registry.deletedCompartmentIds.has(row.compartmentId) &&
    resolveGraphicalName(graphicalRowInput(row,rowName,'Individual'),prefixes)===target);
}

// Locate graphical ownership by the exact pair. Independent pairs and the
// other relation family can coexist with a purely textual assertion.
function individualPairGraphOwnership(registry,field,ends) {
  const {lineType,groupType}=INDIVIDUAL_GRAPH_RELATIONS[field];
  let owned;
  for (const graphic of Object.values(registry.diagramElements)) {
    if (graphic?.elementTypeName===lineType) {
      const {startElement,endElement}=graphic;
      if (!startElement || !endElement) return 'uncertain';
      if (!ends.every(end=>[startElement,endElement].includes(end.elementId))) continue;
      if (owned || graphic.semanticKeyStatus!=='unique' || graphic.type!=='Line') return 'uncertain';
      owned='line';
    } else if (graphic?.elementTypeName===groupType) {
      const group=individualGroupMembersFromSnapshot(graphic,registry);
      if (!group) {
        const attached=Object.values(registry.diagramElements).filter(line=>
          line?.startElement===graphic.elementId || line?.endElement===graphic.elementId);
        if (!attached.length || ends.some(end=>attached.some(line=>
            line.startElement===end.elementId || line.endElement===end.elementId))) return 'uncertain';
        continue;
      }
      if (!ends.every(end=>group.members.includes(end.iri))) continue;
      if (owned || graphic.type!=='Box') return 'uncertain';
      owned='group';
    }
  }
  return owned ?? 'missing';
}

function individualTextRelationSnapshot(task,registry,prefixes) {
  const cfg=INDIVIDUAL_TEXT_RELATIONS[task.field];
  if (!cfg || !Array.isArray(task.value) || task.value.length!==2 || !individualPair(...task.value))
    return {reason:'Symmetric relation needs two distinct named individuals'};
  const ends=task.value.map(iri=>({...registry.findByKey(graphicalSemanticKey('Individual',iri)),iri}));
  if (ends.some(end=>end.status!=='unique' || end.graphic?.elementTypeName!=='Object'))
    return {reason:'Missing or ambiguous Object endpoint'};
  const matches=[];
  for (const [index,owner] of ends.entries()) {
    const other=ends[1-index];
    if (task.action==='remove' && registry.getCompartmentRows(owner.elementId,cfg.row).some(row=>{
      const raw=graphicalRowInput(row,cfg.row,'Individual');
      return !raw || !resolveGraphicalName(raw,prefixes);
    })) return {reason:'Unresolved textual individual relationship'};
    const existing=individualTextRelationRows(registry,owner.elementId,cfg.row,other.iri,prefixes);
    if (existing.length>1) return {reason:'Duplicate textual relation roots'};
    for (const row of existing) matches.push({row,owner,other});
  }
  return {ends,matches};
}

async function verifyIndividualTextRelationOwners(ends,registry,rowName,prefixes,verified) {
  for (const end of ends) {
    const id=JSON.stringify([end.elementId,rowName]);
    if (registry.created.has(end.semanticKey) || verified.has(id)) continue;
    const live=await verifyIndividualBox(registry,end.iri,prefixes,[rowName]);
    if (live.status!=='unique') return live.reason;
    verified.add(id);
  }
  return null;
}

export async function synchronizeIndividualTextRelation(task,registry,prefixes={},settings={},
  syncParameters={},verified=new Set(),beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor,
  graphReconciled=false,mixedRemoval=false) {
  const cfg=INDIVIDUAL_TEXT_RELATIONS[task.field];
  if (!mixedRemoval && !individualTextRelationVisible(task.field,settings))
    return {status:'skipped',field:task.field,reason:'Import settings hide textual individual relationship'};
  const {ends,matches,reason}=individualTextRelationSnapshot(task,registry,prefixes);
  if (reason) return {status:'deferred',field:task.field,reason};
  if (task.action==='remove') {
    const ownership=individualPairGraphOwnership(registry,task.field,ends);
    if (ownership==='uncertain' || (ownership!=='missing' &&
        (mixedRemoval || individualGraphVisible(task.field,settings)) && !graphReconciled))
      return {status:'deferred',field:task.field,reason:'The matching graphical relationship could not be verified or removed'};
  }
  const liveIssue=await verifyIndividualTextRelationOwners(ends,registry,cfg.row,prefixes,verified);
  if (liveIssue) return {status:'deferred',field:task.field,reason:liveIssue};
  if (task.action==='add') {
    if (matches.length) return {status:'preserved',field:task.field,reason:'Textual pair already represented'};
    if (syncParameters.updateExistingElements===false &&
        !registry.created.has(graphicalSemanticKey('Individual',ends[0].iri)))
      return {status:'skipped',field:task.field,reason:'updateExistingElements=false'};
    const owner=ends[0],other=ends[1]; // deterministic, one text representation per symmetric pair
    const wrapper=registry.wrappers.get(owner.elementId)??await registry.loadExistingElement(owner.elementId);
    const name=graphicalNameFromIri(other.iri,prefixes);
    if (!name) return {status:'deferred',field:task.field,reason:'Unresolvable other individual'};
    beforeWrite();await wrapper.addCompartmentSubCompartments2(cfg.row,[{name:'Individual',value:name}]);
    if (typeof wrapper.setHorizontalLine==='function') await wrapper.setHorizontalLine('HorizontalLine11');
    return {status:'submitted',field:task.field,elementId:owner.elementId};
  }
  if (syncParameters.missingRelationships!=='delete' || syncParameters.missingCompartmentRows!=='delete')
    return {status:'skipped',field:task.field,reason:'Explicit missingRelationships and missingCompartmentRows deletion required'};
  if (syncParameters.updateExistingElements===false)
    return {status:'skipped',field:task.field,reason:'updateExistingElements=false'};
  if (!matches.length) return {status:'skipped',field:task.field,
    reason:'No matching textual relation row'};
  for (const {row,owner,other} of matches) {
    beforeWrite();
    const response=await removeCompartment(row.compartmentId,{field:'individualTextRelation',
      elementId:owner.elementId,nestedType:cfg.row,compartmentTypeId:row.compartmentTypeId,
      expectedValue:other.iri,expectedRow:row,prefixes});
    if(response===false)throw Error(`Individual relationship deletion rejected: ${row.compartmentId}`);
    registry.deletedCompartmentIds.add(row.compartmentId);
  }
  return {status:'removed',field:task.field,compartmentIds:matches.map(x=>x.row.compartmentId)};
}

const INDIVIDUAL_BOX_FIELDS=new Set(['types','annotations','dataFacts']);
function isIndividualClassNameTask(task) {
  return task.bucket === 'individuals' && task.kind === 'field' &&
    task.field === 'classNameExpression' && ['add','set','remove'].includes(task.action);
}
function isIndividualBoxTask(task) {
  return task?.bucket==='individuals' &&
    ((task.kind==='entity' && ['add','delete'].includes(task.action)) ||
      (task.kind==='field' && INDIVIDUAL_BOX_FIELDS.has(task.field) &&
        ['add','remove'].includes(task.action)));
}
function individualBoxesVisible(settings={}) {
  return (settings.showIndividuals??true)===true &&
    (settings.showIndividualsType_object??true)===true;
}
function individualTextClassVisible(settings={}) {
  return individualBoxesVisible(settings) && (settings.showIndividualClassAssertions??true)===true &&
    ((settings.showClassAssertionsType_text??true)===true ||
      (instanceOfGraphicsVisible(settings) && settings.showClassAssertionsGraphicsKeepText===true));
}

function individualClassNameText(expression,prefixes) {
  return expression.canonical
    ? classExpressionDisplayText(expression.canonical,prefixes,false,expression.useDatatypeNames===true)
    : null;
}

async function editIndividualClassExpression(task,registry,prefixes,namespaceRows,beforeWrite) {
  const {iri,value,action} = task;
  const base = {field:'classNameExpression',iri,elementId:value.elementId};
  const defer = reason=>({...base,status:'deferred',reason});
  if (!await classExpressionNamespacesUnchanged(registry,namespaceRows))
    return defer('The live namespace bindings changed after the diagram read');
  const owner = await verifyIndividualBox(registry,iri,prefixes,['Name','ClassName']);
  if (owner.status!=='unique' || owner.elementId!==value.elementId)
    return defer(owner.reason || 'The Object.ClassName owner changed');
  const row = namedBoxScalarSnapshot(registry,owner.elementId,'ClassName').row;
  const oldText = row?.input ?? String(row?.value ?? '').replace(/^:\s+/u,'');
  if ((row?.compartmentId ?? null)!==value.compartmentId ||
      (action==='add' ? !!oldText.trim() : !value.previous || !oldText.trim()))
    return defer('The saved ClassName assertion could not be matched');
  const context = registry.axiomRemoval?.context;
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context)) return defer('The active diagram changed');
  const lineType = await ElementTypes.findOneAsync({name:'InstanceOf',diagramTypeId:context.diagramTypeId});
  const attached = lineType ? await Elements.find({diagramId:context.diagramId,elementTypeId:lineType._id,
    $or:[{startElement:owner.elementId},{endElement:owner.elementId}]}).fetchAsync() : [];
  if (JSON.stringify(attached.map(line=>line._id).sort())!==JSON.stringify(value.graphLineIds) ||
      attached.some(line=>line.startElement!==owner.elementId ||
        line.endElement!==registry.diagramElements[line._id]?.endElement))
    return defer('Graphical class assertions changed since the diagram was read');
  for (const line of attached) {
    try {
      await verifyClassBoxForGeneralization({status:'unique',elementId:line.endElement,
        graphic:registry.diagramElements[line.endElement]},registry);
    } catch (error) { return defer(error.message); }
  }
  const text = action==='remove' ? '' : individualClassNameText(value,prefixes);
  if (text==null) return defer('The new expression cannot be displayed');
  if (!activeBoxDeletionContext(context)) return defer('The active diagram changed');
  const result = await updateNamedBoxScalar(registry,owner.elementId,'ClassName',text,text ? ': '+text : '',beforeWrite);
  if (result.status!=='submitted') return {...base,...result,field:base.field};
  const type = await CompartmentTypes.findOneAsync({elementTypeId:owner.graphic.elementTypeId,name:'ClassName'});
  const live = type && await Compartments.find({elementId:owner.elementId,compartmentTypeId:type._id}).fetchAsync();
  const verified = action==='remove'
    ? await verifyClearedScalarCompartment(live,row?.compartmentId)
    : live?.length===1 && (!row || live[0]._id===row.compartmentId) && live[0].input===text;
  if (!verified) throw Error('The saved ClassName change could not be verified');
  if (action==='remove' && !live.length) registry.deletedCompartmentIds.add(row.compartmentId);
  return {...base,status:action==='set' ? 'updated' : action==='remove' ? 'removed' : 'added',
    compartmentId:row?.compartmentId ?? live[0]._id};
}

function individualFieldVisible(field,value,settings={}) {
  if (field==='types') return individualTextClassVisible(settings);
  if (field==='annotations') return (settings.showIndividualAnnotations??true)===true;
  if (field==='dataFacts') return (value?.negative===true
    ? (settings.showIndividualsNegativeDataPropertyAssertions??true)
    : (settings.showIndividualsDataPropertyAssertions??true))===true;
  return false;
}
function individualDataFactIdentity(value) {
  if (!value || typeof value.p!=='string' || !value.p ||
      value.value===undefined || value.value===null || value.lang) return null;
  const dt=value.dt||XSD_ATTR_IRI+'string';
  if (typeof dt!=='string' || !dt) return null;
  return JSON.stringify([value.p,String(value.value),dt,value.negative===true]);
}
function individualDataFactRow(row,field,prefixes={}) {
  const property=graphicalRowInput(row,field,'Property');
  const value=graphicalRowInput(row,field,'Value');
  const datatype=graphicalRowInput(row,field,'Type');
  const p=resolveGraphicalName(property,prefixes);
  const dt=!datatype ? XSD_ATTR_IRI+'string' :
    (Object.entries(NAMED_BOX_BUILTIN_DATATYPES).flatMap(([base,names])=>
      names.has(datatype)?[base+datatype]:[])[0] ?? resolveGraphicalName(datatype,prefixes));
  return p && value!=null && dt ?
    {p,value:String(value),dt,lang:null,negative:field==='NegativeDataPropertyAssertion'} : null;
}
function individualDataFactRoot(value) {
  return value?.negative===true ? 'NegativeDataPropertyAssertion' : 'DataPropertyAssertion';
}
function individualDataFactMatch(registry,id,value,prefixes={}) {
  const expected=individualDataFactIdentity(value);
  if (!expected) return {status:'deferred',reason:'Unsupported individual data assertion: requires named property, datatype, and no language tag'};
  const root=individualDataFactRoot(value);
  const rows=registry.getCompartmentRows(id,root);
  if (rows.some(row=>!individualDataFactIdentity(individualDataFactRow(row,root,prefixes))))
    return {status:'deferred',reason:`Unparseable ${root} row in diagram snapshot`};
  const matches=rows.filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId) &&
    individualDataFactIdentity(individualDataFactRow(row,root,prefixes))===expected);
  if (matches.length>1) return {status:'deferred',reason:'Duplicate individual data assertion root identity'};
  return matches.length?{status:'unique',row:matches[0],field:root}:{status:'missing',field:root};
}
function individualDataFactArguments(fact,prefixes={}) {
  if (!individualDataFactIdentity(fact) || String(fact.value)==='') return null;
  const prop=graphicalNameFromIri(fact.p,prefixes);
  const dt=fact.dt||XSD_ATTR_IRI+'string';
  const type=namedBoxBuiltinDatatype(dt)||graphicalNameFromIri(dt,prefixes);
  if (!prop || !type || resolveGraphicalName(prop,prefixes)!==fact.p) return null;
  return [{name:'Property',value:prop},{name:'Value',value:String(fact.value)},
    {name:'Type',value:type}];
}
function individualConnectedGraphTypes(registry,id) {
  return Object.values(registry.diagramElements).filter(g=>
    g?.elementTypeName==='InstanceOf' && g?.type==='Line' && id &&
    (g.startElement===id || g.endElement===id));
}
async function verifyIndividualBox(registry,iri,prefixes={},roots=[
  'ClassName','Annotation','Comment','DataPropertyAssertion',
  'NegativeDataPropertyAssertion','SameIndividuals','DifferentIndividuals'
]) {
  const found=registry.findByKey(graphicalSemanticKey('Individual',iri));
  if (found.status!=='unique') return {status:'deferred',reason:`Individual Object identity is ${found.status}`};
  const graphic=found.graphic;
  if (graphic?.elementTypeName!=='Object' || graphic?.type!=='Box' ||
      !validBoxRectangle(graphic.location)) return {status:'deferred',reason:'Invalid Object box snapshot'};
  const names=registry.getCompartmentRows(found.elementId,'Name');
  if (names.length!==1) return {status:'deferred',reason:'Missing or duplicated Object.Name'};
  const id=found.elementId;
  if (typeof Elements?.findOneAsync!=='function' || typeof Compartments?.findOneAsync!=='function')
    return {status:'deferred',reason:'Live Object lookup unavailable'};
  const live=await Elements.findOneAsync({_id:id});
  if (!live || live.type!=='Box' || live.elementTypeId!==graphic.elementTypeId ||
      JSON.stringify(live.location)!==JSON.stringify(graphic.location) ||
      (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
      (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
      (live.versionId!=null && live.versionId!==Session.get('versionId')))
    return {status:'deferred',reason:'Object box changed since diagram read'};
  const name=await Compartments.findOneAsync({_id:names[0].compartmentId});
  if (!name || name.elementId!==id || name.compartmentTypeId!==names[0].compartmentTypeId ||
      name.input!==names[0].input || name.value!==names[0].value ||
      resolveGraphicalName(name.input??name.value,prefixes)!==iri)
    return {status:'deferred',reason:'Object.Name changed since diagram read'};
  const checked=await verifyNamedBoxCompartmentRoots(registry,id,roots);
  if (checked.status!=='ok') return {status:'deferred',reason:checked.reason};
  return {status:'unique',elementId:id,graphic};
}
export async function createIndividualObject(task,registry,placed,prefixes={},settings={},
  beforeWrite=()=>{},placementPolicy='near') {
  const iri=task.iri,entity=task.entity;
  if (!individualBoxesVisible(settings)) return [{status:'skipped',bucket:'individuals',iri,
    reason:'Individual Object boxes disabled by import settings'}];
  if (placementPolicy==='none') return [{status:'deferred',bucket:'individuals',iri,
    reason:'newElementPlacement=none'}];
  if (registry.findByKey(graphicalSemanticKey('Individual',iri)).status!=='missing')
    return [{status:'deferred',bucket:'individuals',iri,reason:'Object graphic already exists'}];
  const name=syncDisplayName(entity.prefixed, iri, prefixes);
  if (!name || resolveGraphicalName(name,prefixes)!==iri)
    return [{status:'deferred',bucket:'individuals',iri,reason:'Unresolved individual Name'}];
  const location=findFreeClassLocation(registry,placed);
  beforeWrite();
  const wrapper=await createTrackedSyncElement(registry, location,'Object',false);
  const id=wrapper?._id?.()??wrapper?.obj?._id;
  if (!id || typeof wrapper.setCompartmentValue!=='function') {
    const e=new Error('Created Object but its wrapper is unavailable');e.elementId=id??null;throw e;
  }
  if (await wrapper.setCompartmentValue('Name',name,name)===0) {
    const e=new Error('Object.Name compartment type missing');e.elementId=id;throw e;
  }
  registry.registerCreated('Individual',iri,id,{type:'Box',elementTypeName:'Object',location});
  registry.wrappers.set(id,wrapper);placed.push(location);
  const results=[{status:'created',bucket:'individuals',iri,elementId:id,location}];
  const types=asArray(entity.types);
  if (entity.classNameExpression && individualTextClassVisible(settings)) {
    const text = individualClassNameText(entity.classNameExpression,prefixes);
    results.push(text ? await updateNamedBoxScalar(registry,id,'ClassName',text,': '+text,beforeWrite) :
      {status:'deferred',field:'ClassName',reason:'Class expression uses unavailable namespace bindings'});
  } else if (types.length && individualTextClassVisible(settings)) {
    if (types.length!==1 || typeof types[0]!=='string' || types[0].startsWith('_:'))
      results.push({status:'deferred',field:'types',reason:'Object.ClassName represents one named Class only'});
    else {
      const className=graphicalNameFromIri(types[0],prefixes);
      if (!className) results.push({status:'deferred',field:'types',reason:'Unresolved Class IRI'});
      else results.push(await updateNamedBoxScalar(registry,id,'ClassName',className,': '+className,beforeWrite));
    }
  }
  if (individualFieldVisible('annotations',null,settings)) {
    for (const annotation of namedBoxAnnotationSet(entity)) {
      if (!classAnnotationIdentity(annotation) || String(annotation.v??'')==='') {
        results.push({status:'deferred',field:'annotations',reason:'Invalid Object annotation'});continue;
      }
      beforeWrite();results.push(await addClassRow(wrapper,'annotations',annotation,prefixes));
    }
  }
  for (const fact of asArray(entity.dataFacts)) {
    if (!individualFieldVisible('dataFacts',fact,settings)) continue;
    const args=individualDataFactArguments(fact,prefixes);
    if (!args) {results.push({status:'deferred',field:'dataFacts',reason:'Unsupported literal assertion'});continue;}
    beforeWrite();await wrapper.addCompartmentSubCompartments2(individualDataFactRoot(fact),args);
    const separator=fact.negative===true?'HorizontalLine9':'HorizontalLine10';
    if(typeof wrapper.setHorizontalLine==='function') await wrapper.setHorizontalLine(separator);
    results.push({status:'submitted',field:'dataFacts',elementId:id});
  }
  const linkFacts=asArray(entity.objFacts).filter(f=>
    !Object.hasOwn(INDIVIDUAL_TEXT_RELATIONS,f?.p));
  if (linkFacts.some(f=>!linkObjectFactVisible(f,settings)))
    results.push({status:'deferred',field:'objFacts',reason:
      'Some ObjectProperty assertions are hidden by import settings and cannot be displayed'});
  if (asArray(entity.objFacts).some(f=>
      Object.hasOwn(INDIVIDUAL_TEXT_RELATIONS,f?.p) &&
      (settings[f.p==='http://www.w3.org/2002/07/owl#sameAs'
        ?'showSameIndividualsType_graph':'showDifferentIndividualsType_graph']??true)===true))
    results.push({status:'deferred',field:'objFacts',reason:'New individual symmetric relationships require independent graphical reconciliation'});
  return results.map(o=>({...o,bucket:'individuals',iri}));
}
export async function synchronizeIndividualObject(iri,tasks,registry,prefixes={},settings={},
  syncParameters={},beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor) {
  const result=[];
  const roots=tasks.every(task=>task.field==='types')
    ? ['ClassName'] : ['Annotation','Comment','DataPropertyAssertion','NegativeDataPropertyAssertion'];
  const target=await verifyIndividualBox(registry,iri,prefixes,roots);
  if (target.status!=='unique') return [{status:'deferred',bucket:'individuals',iri,reason:target.reason}];
  if (syncParameters.updateExistingElements===false) return [{status:'skipped',bucket:'individuals',iri,
    reason:'updateExistingElements=false'}];
  const id=target.elementId;
  const selected=tasks.filter(t=>individualFieldVisible(t.field,t.value,settings));
  for (const task of tasks.filter(t=>!selected.includes(t)))
    result.push({status:'skipped',field:task.field,reason:'Individual compartment hidden by import settings'});
  const types=selected.filter(t=>t.field==='types');
  if (types.length) {
    const old=namedBoxScalarSnapshot(registry,id,'ClassName');
    const added=types.filter(t=>t.action==='add').map(t=>t.value);
    const removed=types.filter(t=>t.action==='remove').map(t=>t.value);
    const oldName=(old.row?.input ?? old.row?.value ?? '').trim();
    const oldIri=oldName ? resolveSuperclassIri(oldName,prefixes) : null;
    const removesText=oldIri && removed.includes(oldIri);
    const desired=types.find(task=>Array.isArray(task.desiredTypes))?.desiredTypes ?? added;
    const uncertainGraph=individualConnectedGraphTypes(registry,id).some(line=>
      line.semanticKeyStatus!=='unique' || line.startElement!==id);
    if (old.status!=='ok' || (oldName && !oldIri) || uncertainGraph ||
        [...added,...removed].some(v=>!instanceOfNamedIri(v)) ||
        (!oldIri && added.length && desired.length!==1) ||
        (removesText && (syncParameters.missingCompartmentRows!=='delete' ||
          syncParameters.missingRelationships!=='delete'))) {
      result.push({status:'deferred',field:'types',reason:'ClassName transition is ambiguous or removal is not approved'});
    } else if (removesText || (!oldIri && added.length)) {
      const next=desired.length===1 ? desired[0] : '';
      const name=next ? superclassDisplayName(next,null,registry,prefixes) : '';
      if (next && (!instanceOfNamedIri(next) || !name || resolveSuperclassIri(name,prefixes)!==next))
        result.push({status:'deferred',field:'types',reason:'Cannot display ClassName IRI'});
      else {
        result.push({...await updateNamedBoxScalar(registry,id,'ClassName',name,
          name?': '+name:'',beforeWrite),field:'types'});
      }
    }
  }
  const annotations=selected.filter(t=>t.field==='annotations');
  if (annotations.length) {
    const operations=annotations.filter(t=>t.action!=='remove'||syncParameters.missingCompartmentRows==='delete');
    result.push(...annotations.filter(t=>!operations.includes(t)).map(()=>({status:'skipped',field:'annotations',reason:'missingCompartmentRows is not delete'})));
    result.push(...await updateNamedBoxAnnotations(operations,registry,id,prefixes,beforeWrite,removeCompartment));
  }
  const assertions=selected.filter(t=>t.field==='dataFacts').sort((a,b)=>
    (a.action==='remove'?0:1)-(b.action==='remove'?0:1));
  const additions=new Set();
  for (const task of assertions) {
    const fingerprint=individualDataFactIdentity(task.value);
    if (!fingerprint) {result.push({status:'deferred',field:'dataFacts',reason:'Invalid or language-tagged assertion'});continue;}
    const found=individualDataFactMatch(registry,id,task.value,prefixes);
    if (found.status==='deferred') {result.push({...found,field:'dataFacts'});continue;}
    if (task.action==='remove') {
      if (syncParameters.missingCompartmentRows!=='delete') {
        result.push({status:'skipped',field:'dataFacts',reason:'missingCompartmentRows is not delete'});continue;
      }
      if (found.status!=='unique') {result.push({status:'deferred',field:'dataFacts',reason:'Matching assertion root not unique'});continue;}
      beforeWrite();
      const response=await removeCompartment(found.row.compartmentId,{
        field:'individualDataFacts',elementId:id,compartmentTypeId:found.row.compartmentTypeId,
        expectedValue:task.value,expectedRow:found.row,nestedType:found.field,prefixes});
      if (response===false) throw new Error(`Individual data assertion deletion rejected: ${found.row.compartmentId}`);
      registry.deletedCompartmentIds.add(found.row.compartmentId);
      result.push({status:'removed',field:'dataFacts',elementId:id,compartmentId:found.row.compartmentId});
    } else {
      if (found.status==='unique' || additions.has(fingerprint)) {
        result.push({status:'preserved',field:'dataFacts',reason:'Assertion already exists'});continue;
      }
      const args=individualDataFactArguments(task.value,prefixes);
      if (!args) {result.push({status:'deferred',field:'dataFacts',reason:'Unsupported assertion value or datatype'});continue;}
      const wrapper=registry.wrappers.get(id)??await registry.loadExistingElement(id);
      beforeWrite();await wrapper.addCompartmentSubCompartments2(individualDataFactRoot(task.value),args);
      additions.add(fingerprint);
      if(typeof wrapper.setHorizontalLine==='function')
        await wrapper.setHorizontalLine(task.value.negative?'HorizontalLine9':'HorizontalLine10');
      result.push({status:'submitted',field:'dataFacts',elementId:id});
    }
  }
  return result.map(o=>({...o,bucket:'individuals',iri}));
}

// ---------------------------------------------------------------------------
const STANDALONE_PROPERTY_TYPES = Object.freeze({objectProperties:'ObjectProperty',dataProperties:'DataProperty'});
const NAMED_BOX_TYPES=Object.freeze({annotationProperties:'AnnotationProperty',dataTypes:'DataType',
  ...STANDALONE_PROPERTY_TYPES});
function isBuiltInDatatypeBoxAddition(task) {
  return task.kind === 'entity' && task.bucket === 'dataTypes' &&
    task.action === 'add' && isBuiltInDatatype(task.iri);
}

function namedBoxVisible(bucket,settings={}) {
  if (bucket==='annotationProperties') return (settings.showAnnotationPropertyDefs??true)===true;
  if (bucket==='dataTypes') return (settings.showDataTypes??true)===true;
  return false;
}
function isNamedBoxTask(task) {
  return ['annotationProperties','dataTypes'].includes(task?.bucket) &&
    ((task.kind==='entity' && ['add','delete'].includes(task.action)) ||
     (task.kind==='field' && ['add','remove','set'].includes(task.action) &&
      (task.bucket==='annotationProperties' ?
        ['domain','range','superProperties','annotations'].includes(task.field) :
        ['datatypeDefinition','annotations'].includes(task.field))));
}
// Keep the normal importer's short display for built-in datatype Range.
const NAMED_BOX_BUILTIN_DATATYPES=Object.freeze({
  [XSD_ATTR_IRI]:new Set(['NCName','NMTOKEN','Name','anyURI','base64Binary','boolean',
    'byte','dateTime','dateTimeStamp','decimal','double','duration','ENTITY','ENTITIES','float','hexBinary',
    'gDay','gMonth','gMonthDay','gYear','gYearMonth','ID','IDREF','IDREFS','NMTOKENS','NOTATION','QName',
    'int','integer','language','long','negativeInteger','nonNegativeInteger',
    'nonPositiveInteger','normalizedString','positiveInteger','short','string',
    'token','unsignedByte','unsignedInt','unsignedLong','unsignedShort','date','time']),
  ['http://www.w3.org/2000/01/rdf-schema#']:new Set(['Literal']),
  ['http://www.w3.org/1999/02/22-rdf-syntax-ns#']:new Set(['PlainLiteral','XMLLiteral','langString']),
  ['http://www.w3.org/2002/07/owl#']:new Set(['rational','real'])
});
function namedBoxBuiltinDatatype(iri) {
  for (const [prefix,names] of Object.entries(NAMED_BOX_BUILTIN_DATATYPES)) {
    if (iri.startsWith(prefix) && names.has(iri.slice(prefix.length)))
      return iri.slice(prefix.length);
  }
  return null;
}
function annotationPropertyFieldIri(field,text,prefixes) {
  if (field==='range') {
    for (const [prefix,names] of Object.entries(NAMED_BOX_BUILTIN_DATATYPES))
      if (names.has(text)) return prefix+text;
  }
  return resolveGraphicalName(text,prefixes);
}
function namedBoxAnnotationSet(entity={}) {
  const rows=[...asArray(entity.annotations)];
  if (entity.label!=null && !rows.some(r=>r?.p===RDFS_IRI+'label'))
    rows.push({p:RDFS_IRI+'label',v:entity.label,lang:null});
  if (entity.comment!=null && !rows.some(r=>r?.p===RDFS_IRI+'comment'))
    rows.push({p:RDFS_IRI+'comment',v:entity.comment,lang:null});
  return rows;
}
export function datatypeBoxDefinition(state={},prefixes={}) {
  if (state.definitionRangeIssue) return null;
  if (state.canonicalDefinition && state.definitionExpression)
    return classExpressionDisplayText(state.canonicalDefinition,prefixes,true);

  if (typeof state.definitionExpression==='string' && state.definitionExpression.trim())
    return state.definitionExpression;
  if (!state.base) return asArray(state.restrictions).length ? null : '';
  // Same display rule as buildDatatypeDefinitionForUI() in the normal importer:
  // recognised XSD built-ins show without xsd:, other named types use prefixes.
  const builtIn=typeof state.base==='string' ? namedBoxBuiltinDatatype(state.base) : null;
  const baseName=builtIn || graphicalNameFromIri(state.base,prefixes);
  if (!baseName) return null;
  const facets=asArray(state.restrictions);
  if (!facets.length) return baseName;
  if (!facets.every(r=>typeof r?.facet==='string' && r.facet.trim() &&
       r?.value!=null && String(r.value).trim())) return null;
  return `(${baseName}[${facets.map(r=>`${r.facet} ${r.value}`).join(', ')}])`;
}
function verifyNamedBoxSnapshot(registry,bucket,iri) {
  const found=registry.findByKey(graphicalSemanticKey(NAMED_BOX_TYPES[bucket],iri));
  if (found.status!=='unique') return {status:'deferred',reason:`Box identity is ${found.status}`};
  const graphic=found.graphic;
  if (graphic?.type!=='Box' || graphic?.elementTypeName!==NAMED_BOX_TYPES[bucket] ||
      !validBoxRectangle(graphic.location)) return {status:'deferred',reason:'Invalid or ambiguous box snapshot'};
  const names=registry.getCompartmentRows(found.elementId,'Name');
  if (names.length!==1) return {status:'deferred',reason:'Box Name root is missing or repeated'};
  return {status:'unique',elementId:found.elementId,graphic,nameRow:names[0]};
}
async function verifyNamedBoxLive(registry,bucket,iri,prefixes) {
  const found=verifyNamedBoxSnapshot(registry,bucket,iri);
  if (found.status!=='unique') return found;
  if (typeof Elements?.findOneAsync!=='function' || typeof Compartments?.findOneAsync!=='function')
    return {status:'deferred',reason:'Live Meteor lookup unavailable'};
  const live=await Elements.findOneAsync({_id:found.elementId});
  if (!live || live.type!=='Box' || live.elementTypeId!==found.graphic.elementTypeId ||
      JSON.stringify(live.location)!==JSON.stringify(found.graphic.location) ||
      (live.diagramId!=null && live.diagramId!==Session.get('activeDiagram')) ||
      (live.projectId!=null && live.projectId!==Session.get('activeProject')) ||
      (live.versionId!=null && live.versionId!==Session.get('versionId')))
    return {status:'deferred',reason:'Box changed in the live diagram'};
  const name=await Compartments.findOneAsync({_id:found.nameRow.compartmentId});
  if (!name || name.elementId!==found.elementId ||
      name.compartmentTypeId!==found.nameRow.compartmentTypeId ||
      name.input!==found.nameRow.input || name.value!==found.nameRow.value ||
      resolveGraphicalName(name.input??name.value,prefixes)!==iri)
    return {status:'deferred',reason:'Box Name changed since snapshot'};
  return {...found,live};
}
export async function createNamedOntologyBox(task,registry,placed,prefixes={},beforeWrite=()=>{},placementPolicy='near') {
  if (!isNamedBoxTask(task) || task.kind!=='entity' || task.action!=='add')
    return {status:'deferred',reason:'Not a new named box'};
  const type=NAMED_BOX_TYPES[task.bucket],iri=task.iri;
  const name=syncDisplayName(task.entity?.prefixed, iri, prefixes);
  if (!name || resolveGraphicalName(name,prefixes)!==iri)
    return {status:'deferred',reason:'Named box has no resolvable IRI/Name'};
  if (placementPolicy==='none') return {status:'deferred',reason:'newElementPlacement=none'};
  if (registry.findByKey(graphicalSemanticKey(type,iri)).status!=='missing')
    return {status:'deferred',reason:'Named box graphical identity already exists'};
  const location=findFreeClassLocation(registry,placed);
  beforeWrite();
  const wrapper=await createTrackedSyncElement(registry, location,type,false);
  const id=wrapper?._id?.()??wrapper?.obj?._id;
  if (!id || typeof wrapper.setCompartmentValue!=='function') {
    const error=new Error(`Created ${type} but did not receive a writable box`);
    error.elementId=id??null;throw error;
  }
  try {
    if (await wrapper.setCompartmentValue('Name',name,name)===0)
      throw new Error(`${type}.Name compartment type missing`);
  } catch(error){error.elementId=id;throw error;}
  registry.registerCreated(type,iri,id,{type:'Box',elementTypeName:type,location});
  registry.wrappers.set(id,wrapper);
  placed.push(location);
  return {status:'created',bucket:task.bucket,iri,elementId:id,location};
}

function namedBoxScalarSnapshot(registry,id,field) {
  const rows=registry.getCompartmentRows(id,field);
  if (rows.length>1) return {status:'deferred',reason:`Duplicate ${field} roots`};
  return {status:'ok',row:rows[0]??null};
}
/** Meteor deletes the compartment when both its input and value are cleared.
 * Also accept the same saved root when an implementation keeps it empty. */
async function verifyClearedScalarCompartment(rows,compartmentId) {
  if (!compartmentId || !Array.isArray(rows)) return false;
  if (!rows.length) return !await Compartments.findOneAsync({_id:compartmentId});
  return rows.length===1 && rows[0]._id===compartmentId && rows[0].input==='' && rows[0].value==='';
}

/** Update a scalar without changing its root ID. Validate its live content. */
export async function updateNamedBoxScalar(registry,id,field,input,display=input,beforeWrite=()=>{}) {
  const snapshot=namedBoxScalarSnapshot(registry,id,field);
  if (snapshot.status!=='ok') return snapshot;
  const current=snapshot.row;
  if (current?.input===input && current?.value===display) return {status:'preserved',field,elementId:id};
  if (current) {
    const live=await Compartments.findOneAsync({_id:current.compartmentId});
    if (!live || live.elementId!==id || live.compartmentTypeId!==current.compartmentTypeId ||
        live.input!==current.input || live.value!==current.value ||
        JSON.stringify(live.subCompartments??null)!==JSON.stringify(current.subCompartments??null))
      return {status:'deferred',reason:`${field} changed since diagram read`,field};
    beforeWrite();
    const result=await Utilities.callMeteorMethodAsync('updateCompartment',{
      id:current.compartmentId,input,value:display,projectId:Session.get('activeProject'),
      versionId:Session.get('versionId')});
    if (result===false) throw new Error(`Meteor rejected ${field} update`);
    // Don't treat the original snapshot as a live transaction after this write.
    return {status:'submitted',field,elementId:id,compartmentId:current.compartmentId};
  }
  if (!input) return {status:'preserved',field,elementId:id};
  const wrapper=registry.wrappers.get(id)??await registry.loadExistingElement(id);
  beforeWrite();
  const result=await wrapper.setCompartmentValue(field,input,display);
  if (result===0 || result===false) throw new Error(`Missing ${field} compartment type`);
  return {status:'submitted',field,elementId:id};
}

async function annotationPropertyUsesEndpointRows(id, root) {
  const owner = await Elements.findOneAsync({_id: id});
  if (!owner) return false;
  const type = await CompartmentTypes.findOneAsync({name: root, elementTypeId: owner.elementTypeId});
  return type?.inputType?.templateName === 'multiField';
}

async function addAnnotationPropertyEndpoint(registry, id, root, iri, prefixes, beforeWrite) {
  const name = annotationPropertyEndpointName(iri, root, prefixes);
  if (!name) return {status: 'deferred', field: root.toLowerCase(), reason: 'Invalid endpoint IRI'};
  const wrapper = registry.wrappers.get(id) ?? await registry.loadExistingElement(id);
  beforeWrite();
  await wrapper.addCompartmentSubCompartments2(root, [{name: root, value: name}]);
  return {status: 'submitted', field: root.toLowerCase(), elementId: id};
}

async function synchronizeAnnotationPropertyEndpoints(group, registry, id, root, prefixes,
  syncParameters, beforeWrite, removeCompartment) {
  const outcomes = [];
  const field = root.toLowerCase();
  for (const task of group) {
    const matches = registry.getCompartmentRows(id, root).filter(row =>
      !registry.deletedCompartmentIds.has(row.compartmentId) &&
      annotationPropertyEndpointIri(annotationPropertyEndpointInput(row, root), root, prefixes) === task.value);
    if (task.action === 'add') {
      outcomes.push(matches.length ? {status: 'preserved', field, elementId: id} :
        await addAnnotationPropertyEndpoint(registry, id, root, task.value, prefixes, beforeWrite));
    } else if (task.action === 'remove') {
      if (syncParameters.missingCompartmentRows !== 'delete') {
        outcomes.push({status: 'skipped', field, reason: 'missingCompartmentRows is not delete'});
        continue;
      }
      if (matches.length !== 1) {
        outcomes.push({status: 'deferred', field, reason: 'Endpoint row is missing or ambiguous'});
        continue;
      }
      const row = matches[0];
      beforeWrite();
      const response = await removeCompartment(row.compartmentId, {
        field: 'annotationPropertyEndpoint', elementId: id, compartmentTypeId: row.compartmentTypeId,
        nestedType: root, expectedValue: task.value, expectedRow: row, prefixes
      });
      if (response === false) throw new Error('Annotation property endpoint deletion rejected: ' + row.compartmentId);
      registry.deletedCompartmentIds.add(row.compartmentId);
      outcomes.push({status: 'removed', field, elementId: id, compartmentId: row.compartmentId});
    }
  }
  return outcomes;
}

function annotationPropertySuperRow(registry,id,iri,prefixes) {
  if (typeof iri!=='string' || !iri || iri.startsWith('_:'))
    return {status:'deferred',reason:'Unresolved SuperProperty IRI'};
  const rows=registry.getCompartmentRows(id,'SuperProperties');
  const matches=rows.filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId) &&
    resolveGraphicalName(graphicalRowInput(row,'SuperProperties','SuperProperty'),prefixes)===iri);
  if (matches.length>1) return {status:'deferred',reason:'Duplicate SuperProperties root identity'};
  return matches.length?{status:'unique',row:matches[0]}:{status:'missing'};
}
async function removeNamedBoxSuperRow(registry,id,iri,prefixes,beforeWrite,removeCompartment) {
  const match=annotationPropertySuperRow(registry,id,iri,prefixes);
  if (match.status!=='unique') return {status:'deferred',field:'superProperties',reason:match.reason||match.status};
  beforeWrite();
  const response=await removeCompartment(match.row.compartmentId,{
    field:'annotationPropertySuperProperties',elementId:id,
    compartmentTypeId:match.row.compartmentTypeId,
    nestedType:'SuperProperties',nestedField:'SuperProperty',
    expectedValue:iri,expectedRow:match.row,prefixes});
  if (response===false) throw new Error(`SuperProperty delete rejected: ${match.row.compartmentId}`);
  registry.deletedCompartmentIds.add(match.row.compartmentId);
  return {status:'removed',field:'superProperties',elementId:id,compartmentId:match.row.compartmentId};
}

async function updateNamedBoxAnnotations(tasks,registry,id,prefixes,beforeWrite,removeCompartment) {
  const outcomes=[];
  // Remove first, then add. Unchanged repeated roots keep their IDs.
  for (const task of [...tasks].sort((a,b)=>(a.action==='remove'?0:1)-(b.action==='remove'?0:1))) {
    const row=findExistingClassRow(registry,id,'annotations',task.value,prefixes);
    if (task.action==='remove') {
      if (row.status==='unique') {
        beforeWrite();
        const r=await removeClassRow({...task,target:{elementId:id}},registry,prefixes,removeCompartment);
        outcomes.push(r);continue;
      }
      // A manually entered Comment is represented by the textarea, not a
      // repeated Annotation row. Do not remove an unrelated annotation.
      if (row.status==='missing' && task.value?.p===RDFS_IRI+'comment' && !task.value?.lang) {
        const c=namedBoxScalarSnapshot(registry,id,'Comment');
        if (c.status==='ok' && c.row?.input===task.value.v) {
          outcomes.push(await updateNamedBoxScalar(registry,id,'Comment','','',beforeWrite));
          continue;
        }
      }
      outcomes.push({status:'deferred',field:'annotations',reason:row.reason||row.status});
    } else if (task.action==='add') {
      if (row.status!=='missing') {
        outcomes.push({status:row.status==='unique'?'preserved':'deferred',field:'annotations',
          reason:`Annotation already ${row.status}`});continue;
      }
      if (!classAnnotationIdentity(task.value) || !String(task.value.v??'')) {
        outcomes.push({status:'deferred',field:'annotations',reason:'Empty or invalid annotation'});continue;
      }
      const wrapper=registry.wrappers.get(id)??await registry.loadExistingElement(id);
      beforeWrite();
      outcomes.push(await addClassRow(wrapper,'annotations',task.value,prefixes));
    }
  }
  return outcomes;
}

/** Apply an approved group of edits to one existing named box. */
/** Fail closed when an existing box gained/lost/changed a root since read.
 * This includes concurrent manual edits that introduce a duplicate row.
 * Meteor cursors may expose fetchAsync() or synchronous fetch().
 */
export async function verifyNamedBoxCompartmentRoots(registry,id,fields) {
  if (typeof CompartmentTypes?.findOneAsync!=='function' ||
      typeof Compartments?.find!=='function' ||
      typeof Elements?.findOneAsync!=='function')
    return {status:'deferred',reason:'Live compartment enumeration is unavailable'};
  const owner=await Elements.findOneAsync({_id:id});
  if (!owner) return {status:'deferred',reason:'Existing box disappeared'};
  for (const field of fields) {
    const expected=registry.getCompartmentRows(id,field);
    const type=await CompartmentTypes.findOneAsync({name:field,elementTypeId:owner.elementTypeId});
    if (!type?._id) return {status:'deferred',reason:`Missing ${field} compartment definition`};
    if (expected.some(row=>row.compartmentTypeId!==type._id))
      return {status:'deferred',reason:`${field} compartment type changed`};
    const cursor=Compartments.find({elementId:id,compartmentTypeId:type._id});
    const actual=typeof cursor?.fetchAsync==='function' ? await cursor.fetchAsync() :
      typeof cursor?.fetch==='function' ? cursor.fetch() : null;
    if (!Array.isArray(actual)) return {status:'deferred',reason:`Cannot enumerate live ${field} rows`};
    const byId=new Map(actual.map(row=>[row._id,row]));
    if (byId.size!==actual.length || actual.length!==expected.length)
      return {status:'deferred',reason:`Live ${field} row count changed since read`};
    for (const old of expected) {
      const live=byId.get(old.compartmentId);
      if (!live || live.elementId!==id ||
          (live.input??null)!==(old.input??null) ||
          (live.value??null)!==(old.value??null) ||
          JSON.stringify(live.subCompartments??null)!==JSON.stringify(old.subCompartments??null))
        return {status:'deferred',reason:`Live ${field} contents changed since read`};
    }
  }
  return {status:'ok'};
}

export async function synchronizeNamedBoxFields(bucket,iri,tasks,registry,prefixes={},settings={},
  syncParameters={},beforeWrite=()=>{},removeCompartment=removeCompartmentViaMeteor) {
  const outcomes=[];
  const found=await verifyNamedBoxLive(registry,bucket,iri,prefixes);
  if (found.status!=='unique') return [{status:'deferred',bucket,iri,reason:found.reason}];
  if (syncParameters.updateExistingElements===false) return [{status:'skipped',bucket,iri,
    reason:'updateExistingElements=false'}];
  const id=found.elementId;
  const watchedFields=bucket==='annotationProperties'
    ? ['Domain','Range','SuperProperties','Annotation','Comment']
    : ['DataTypeDefinition','Annotation','Comment'];
  const roots=await verifyNamedBoxCompartmentRoots(registry,id,watchedFields);
  if (roots.status!=='ok') return [{status:'deferred',bucket,iri,reason:roots.reason}];
  const byField=new Map();
  for (const t of tasks) (byField.get(t.field)??(byField.set(t.field,[]),byField.get(t.field))).push(t);
  for (const [field,group] of byField) {
    if (field==='annotations') {
      outcomes.push(...await updateNamedBoxAnnotations(group,registry,id,prefixes,beforeWrite,removeCompartment));
    } else if (bucket==='annotationProperties' && ['domain','range'].includes(field)) {
      const root=field==='domain'?'Domain':'Range';
      if (await annotationPropertyUsesEndpointRows(id, root)) {
        outcomes.push(...await synchronizeAnnotationPropertyEndpoints(group, registry, id, root, prefixes,
          syncParameters, beforeWrite, removeCompartment));
        continue;
      }
      const before=namedBoxScalarSnapshot(registry,id,root);
      if (before.status!=='ok') {outcomes.push(before);continue;}
      const original=before.row?.input||'';
      const oldIri=original?annotationPropertyEndpointIri(original,root,prefixes):null;
      if (original && !oldIri) {outcomes.push({status:'deferred',field,reason:'Existing scalar has unresolved IRI'});continue;}
      const additions=group.filter(t=>t.action==='add').map(t=>t.value);
      const removals=group.filter(t=>t.action==='remove').map(t=>t.value);
      if (additions.some(v=>typeof v!=='string' || v.startsWith('_:')) ||
          removals.some(v=>typeof v!=='string' || v.startsWith('_:')) ||
          additions.length>1 || removals.length>1 ||
          (removals.length && oldIri!==removals[0]) ||
          (additions.length && oldIri && !removals.length && oldIri!==additions[0])) {
        outcomes.push({status:'deferred',field,reason:'Domain/Range transition cannot be represented by one scalar safely'});continue;
      }
      const nextIri=additions.length?additions[0]:(removals.length?'':oldIri);
      const newText=nextIri?annotationPropertyEndpointName(nextIri,root,prefixes):'';
      if (nextIri && !newText) {outcomes.push({status:'deferred',field,reason:'IRI cannot be displayed'});continue;}
      // Older configurations store each field in a single scalar.
      outcomes.push(await updateNamedBoxScalar(registry,id,root,newText,
        newText?`${root}: ${newText}`:'',beforeWrite));
    } else if (bucket==='annotationProperties' && field==='superProperties') {
      for (const task of [...group].sort((a,b)=>(a.action==='remove'?0:1)-(b.action==='remove'?0:1))) {
        const match=annotationPropertySuperRow(registry,id,task.value,prefixes);
        if (task.action==='remove') {
          if (syncParameters.missingCompartmentRows!=='delete') {
            outcomes.push({status:'skipped',field,reason:'missingCompartmentRows is not delete'});continue;
          }
          outcomes.push(await removeNamedBoxSuperRow(registry,id,task.value,prefixes,beforeWrite,removeCompartment));
        } else if (task.action==='add') {
          if (match.status!=='missing') {
            outcomes.push({status:match.status==='unique'?'preserved':'deferred',field,reason:match.reason||match.status});
            continue;
          }
          const wrapper=registry.wrappers.get(id)??await registry.loadExistingElement(id);
          beforeWrite();
          await wrapper.addCompartmentSubCompartments2('SuperProperties',[
            {name:'SuperProperty',value:graphicalNameFromIri(task.value,prefixes)}]);
          // The regular importer makes both separator lines visible when
          // SuperProperties are present. Do the same for an existing box.
          if (typeof wrapper.setHorizontalLine==='function') {
            await wrapper.setHorizontalLine('HorizontalLine7');
            await wrapper.setHorizontalLine('HorizontalLine8');
          }
          outcomes.push({status:'submitted',field,elementId:id});
        }
      }
    } else if (bucket==='dataTypes' && field==='datatypeDefinition') {
      const task=group.find(t=>t.action==='set');
      if (!task) {outcomes.push({status:'deferred',field,reason:'Missing approved definition update'});continue;}
      const text=datatypeBoxDefinition(task.value,prefixes);
      if (text===null) {outcomes.push({status:'deferred',field,reason:'Unsupported datatype definition'});continue;}
      const existing=namedBoxScalarSnapshot(registry,id,'DataTypeDefinition');
      if (existing.status!=='ok') {outcomes.push(existing);continue;}
      if (!text && (existing.row?.input || existing.row?.value) &&
          (syncParameters.missingCompartmentRows!=='delete' || syncParameters.missingRelationships!=='delete')) {
        outcomes.push({status:'deferred',field,reason:'Clearing datatype definition requires both removal policies'});
        continue;
      }
      outcomes.push(await updateNamedBoxScalar(registry,id,'DataTypeDefinition',text,text,beforeWrite));
    } else {
      outcomes.push({status:'deferred',field,reason:'Unsupported named-box field'});
    }
  }
  return outcomes.map(o=>({...o,bucket,iri}));
}

export async function initializeNamedOntologyBox(task,registry,placed,prefixes,settings,
  beforeWrite,placementPolicy='near') {
  const created=await createNamedOntologyBox(task,registry,placed,prefixes,beforeWrite,placementPolicy);
  if (created.status!=='created') return [created];
  const id=created.elementId,entity=task.entity;
  const results=[created];
  if (task.bucket==='annotationProperties') {
    for (const [field,root] of [['domain','Domain'],['range','Range']]) {
      const items=[...new Set(asArray(entity[field]))];
      if (items.length && await annotationPropertyUsesEndpointRows(id, root)) {
        for (const iri of items) {
          results.push(await addAnnotationPropertyEndpoint(registry, id, root, iri, prefixes, beforeWrite));
        }
        continue;
      }
      if (items.length>1) {results.push({status:'deferred',field,reason:'Multiple values cannot fit one scalar'});continue;}
      if (items.length===1) {
        const text=annotationPropertyEndpointName(items[0],root,prefixes);
        if (!text) {results.push({status:'deferred',field,reason:'Unresolved IRI'});continue;}
        results.push(await updateNamedBoxScalar(registry,id,root,text,`${root}: ${text}`,beforeWrite));
      }
    }
    for (const sp of [...new Set(asArray(entity.superProperties))]) {
      if (typeof sp!=='string' || !sp || sp.startsWith('_:')) {
        results.push({status:'deferred',field:'superProperties',reason:'Invalid IRI'});continue;}
      const wrapper=registry.wrappers.get(id);
      beforeWrite();
      await wrapper.addCompartmentSubCompartments2('SuperProperties',[
        {name:'SuperProperty',value:graphicalNameFromIri(sp,prefixes)}]);
      results.push({status:'submitted',field:'superProperties',elementId:id});
    }
    if (asArray(entity.superProperties).length) {
      const wrapper=registry.wrappers.get(id);
      if (typeof wrapper.setHorizontalLine==='function') {
        await wrapper.setHorizontalLine('HorizontalLine7');
        await wrapper.setHorizontalLine('HorizontalLine8');
      }
    }
  } else {
    const def=datatypeBoxDefinition(entity,prefixes);
    if (def===null) results.push({status:'deferred',field:'datatypeDefinition',reason:'Unsupported definition'});
    else if (def) results.push(await updateNamedBoxScalar(registry,id,'DataTypeDefinition',def,def,beforeWrite));
  }
  for (const annotation of namedBoxAnnotationSet(entity)) {
    if (!classAnnotationIdentity(annotation) || String(annotation.v??'')==='') {
      results.push({status:'deferred',field:'annotations',reason:'Invalid or empty annotation'});continue;}
    const wrapper=registry.wrappers.get(id);
    beforeWrite();
    results.push(await addClassRow(wrapper,'annotations',annotation,prefixes));
  }
  return results.map(o=>({...o,bucket:task.bucket,iri:task.iri}));
}

/** Sync-only renderer: preview by default; execute supported Class operations. */
function canRemoveSyncBox(task, settings, policy = {}) {
  const unit = task.boxDeletion;
  const graphic = unit?.box?.graphic;
  if (unit?.reviewedBox || unit?.reviewedPropertyBox) policy = {...policy,
    missingElements:policy.missingElements==='review'?'delete':policy.missingElements,
    missingRelationships:policy.missingRelationships==='review'?'delete':policy.missingRelationships,
    missingCompartmentRows:policy.missingCompartmentRows==='review'?'delete':policy.missingCompartmentRows};
  if (!graphic || task.target?.status !== 'unique' || task.target.elementId !== graphic.elementId ||
      policy.missingElements !== 'delete' || policy.updateExistingElements !== true) return false;
  if ((unit.links.length || unit.hasCompartmentRelationships) && policy.missingRelationships !== 'delete') return false;
  if ((unit.protectedRowIds.length || unit.reviewedBox && unit.hasLineRows) && policy.missingCompartmentRows !== 'delete') return false;
  if (asArray(unit.dataAttributeIds).length && !classAttributeVisible(settings, 'data')) return false;
  if (asArray(unit.independentLineIds).length &&
      (policy.missingRelationships !== 'delete' || !associationsVisible(settings))) return false;
  if (asArray(unit.classNameReplacements).length &&
      (policy.missingRelationships !== 'delete' || policy.missingCompartmentRows !== 'delete' ||
        !individualBoxesVisible(settings) || objectListVisible(settings) || !individualTextClassVisible(settings)))
    return false;
  if (task.bucket === 'classes' && (settings.showClasses ?? true) !== true) return false;
  if (task.bucket === 'individuals' && (!individualBoxesVisible(settings) || objectListVisible(settings))) return false;
  if (['annotationProperties', 'dataTypes'].includes(task.bucket) && !namedBoxVisible(task.bucket, settings)) return false;
  if (task.bucket === 'objectProperties' && (settings.showObjectProperties ?? true) !== true) return false;
  if (task.bucket === 'dataProperties' && (settings.showDataProperties ?? true) !== true) return false;
  return unit.links.every(link =>
    link.graphic.elementTypeName === 'Generalization' ? graphicalSuperClassesVisible(settings) :
    link.graphic.elementTypeName === 'InstanceOf' ? instanceOfGraphicsVisible(settings) :
    link.graphic.elementTypeName === 'Association' ? associationsVisible(settings) :
    ['objectProperties','dataProperties'].includes(task.bucket) &&
      ['linePropertyClass','GeneralizationProperty'].includes(link.graphic.elementTypeName));
}

function activeBoxDeletionContext(context) {
  return Session.get('activeDiagram') === context.diagramId &&
    Session.get('activeProject') === context.projectId &&
    Session.get('versionId') === context.versionId;
}

function standaloneOntologyAnnotation(graphic, rows, neighbors, prefixes) {
  if (graphic?.elementTypeName !== 'Annotation' || graphic.type !== 'Box' ||
      graphic.targetId || neighbors.length) return null;
  if (rows.some(row => !['AnnotationType','Value','Language','Property'].includes(row.name) ||
      row.subCompartments != null)) return null;
  const input = name => rows.find(row=>row.name===name)?.input ?? rows.find(row=>row.name===name)?.value;
  if (input('Property') || new Set(rows.map(row=>row.name)).size !== rows.length) return null;
  const p = resolveGraphicalName(input('AnnotationType'),prefixes,{annotation:true});
  const v = input('Value');
  return p && typeof v === 'string' && v
    ? {p,v,lang:input('Language') || null} : null;
}

const versionResourceProperties = new Set(['versionIRI','priorVersion','backwardCompatibleWith',
  'incompatibleWith'].map(name=>OWL_IRI+name));

function graphAnnotationSupported(value) {
  if (value?.unsupported || typeof value?.v !== 'string' || !value.v ||
      !/^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/u.test(value?.p || '') ||
      value.p === OWL_IRI+'imports') return false;
  if (versionResourceProperties.has(value.p))
    return !value.lang && /^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/u.test(value.v);
  return !value.lang || /^[a-z]+(?:-[a-z0-9]+)*$/i.test(value.lang);
}

async function synchronizeOntologyAnnotation(task, registry, context, settings, policy, prefixes, placed, beforeWrite) {
  const {action,value,oldValue,field} = task;
  const result = {field,action,propertyIri:value?.p,annotationValue:value?.v};
  const blocked = reason => ({...result,status:'deferred',reason});
  if ((settings.showOntoAnnotations ?? true) !== true)
    return {...result,status:'skipped',reason:'Ontology annotation display is disabled'};
  if (!context?.diagramId || !activeBoxDeletionContext(context) || !graphAnnotationSupported(value))
    return blocked('The active diagram or Annotation value could not be verified');
  if (action==='add' ? policy.addNewElements===false || policy.newElementPlacement==='none' :
      policy.updateExistingElements===false || (action==='remove' && policy.missingCompartmentRows!=='delete'))
    return {...result,status:'skipped',reason:'Current sync parameters preserve the ontology annotation'};
  const identity = classAnnotationIdentity(action==='update' ? oldValue : value);
  const links = Object.values(registry.diagramElements).filter(g=>g.type==='Line');
  const matches = Object.values(registry.diagramElements).flatMap(graphic => {
    if (graphic.elementTypeName!=='Annotation' || registry.deletedLineIds.has(graphic.elementId)) return [];
    const rows = registry.compartmentIndex[graphic.elementId]?.all ?? [];
    const neighbors = links.filter(line=>line.startElement===graphic.elementId || line.endElement===graphic.elementId);
    const annotation = standaloneOntologyAnnotation(graphic, rows, neighbors, prefixes);
    return annotation && classAnnotationIdentity(annotation)===identity ? [{graphic,rows}] : [];
  });
  if (action!=='add') {
    if (matches.length!==1) return blocked('The unconnected ontology Annotation box is missing or ambiguous');
    if (action==='update' && (!graphAnnotationSupported(oldValue) || value.p!==oldValue.p ||
        (value.lang||null)!==(oldValue.lang||null)))
      return blocked('The change requires a different Annotation representation');
    beforeWrite();
    const outcome = await Meteor.callAsync('owlgred.sync.updateOntologyAnnotation', {
      ...context, ...matches[0], action, ...(action==='update' ? {value:value.v} : {})
    });
    if (outcome?.status==='removed') registry.deletedLineIds.add(matches[0].graphic.elementId);
    return outcome?.status ? {...result, ...outcome, elementId:matches[0].graphic.elementId}
      : blocked('The server did not confirm the Annotation edit');
  }
  if (matches.length) return {...result,status:'preserved',reason:'The same ontology Annotation already exists'};
  const type = await ElementTypes.findOneAsync({name:'Annotation',diagramTypeId:context.diagramTypeId});
  if (!type?._id) return blocked('The diagram has no Annotation box definition');
  const types = await Promise.all(['AnnotationType','Value','Language','Property'].map(name =>
    CompartmentTypes.findOneAsync({name,elementTypeId:type._id})));
  if (types.some(type=>!type?._id)) return blocked('The Annotation box fields are unavailable');
  const [typeField,valueField,languageField,propertyField] = types;
  const boxes = await Elements.find({diagramId:context.diagramId,elementTypeId:type._id}).fetchAsync();
  // Check the published boxes again so rerunning a completed addition cannot
  // create a duplicate from a stale snapshot.
  for (const box of boxes) {
    const rows = await Compartments.find({elementId:box._id}).fetchAsync();
    const input = field => rows.find(row=>row.compartmentTypeId===field._id)?.input;
    const annotation = {p:resolveGraphicalName(input(typeField),prefixes,{annotation:true}),
      v:input(valueField),lang:input(languageField)};
    const matchesValue = classAnnotationIdentity(annotation)===identity;
    const sameVersionProperty = value.p===OWL_IRI+'versionIRI' && annotation.p===value.p;
    if ((matchesValue || sameVersionProperty) && !input(propertyField) &&
        !(await classGraphConnectedIds(box._id)).length) {
      if (matchesValue) return {...result,status:'preserved',reason:'The same ontology Annotation already exists'};
      return blocked('The diagram already has a different version IRI');
    }
  }
  if (!activeBoxDeletionContext(context)) return blocked('The active diagram changed');
  const location = findFreeClassLocation(registry,placed);
  const name = graphicalNameFromIri(value.p,prefixes,{annotation:true});
  if (!name || resolveGraphicalName(name,prefixes,{annotation:true})!==value.p)
    return blocked('The annotation property name cannot be represented safely');
  beforeWrite();
  const box = await createTrackedSyncElement(registry,location,'Annotation',false);
  const elementId = box?._id?.();
  if (!elementId) throw new Error('Ontology Annotation insertion did not return an element ID');
  placed.push(location);
  for (const [field,input,display] of [
    ['AnnotationType', name, '<<'+name+'>>'],
    ['Value', value.v, 'Value: "'+value.v+'"'],
    ...(value.lang ? [['Language',value.lang,'Language: '+value.lang]] : [])
  ]) {
    if (!activeBoxDeletionContext(context)) throw new Error('The active diagram changed writing an Annotation box');
    const saved = await box.setCompartmentValue(field,input,display);
    if (saved===false || saved===0) throw new Error('Ontology Annotation '+field+' could not be written');
  }
  return {...result,status:'submitted',elementId};
}

// Use the dimensions of visible shapes, including text that enlarged a box
// since its stored location was read. The editor must agree on the origin.
function renderedBoxBounds(graphic, editorElement) {
  const stored = graphic?.location;
  if (!validBoxRectangle(stored)) return null;
  const rendered = editorElement?.getElementPosition?.();
  return validBoxRectangle(rendered) && Math.abs(stored.x-rendered.x)<=1 && Math.abs(stored.y-rendered.y)<=1
    ? rendered : stored;
}

function connectedAnnotationSize(annotation) {
  const lines = [`<<${annotation.name}>>`, annotation.display,
    ...(annotation.language ? [`Language: ${annotation.language}`] : [])].flatMap(row=>row.split(/\r?\n/));
  const fontSize = 12;
  const sample = typeof Konva==='undefined' ? null : new Konva.Text({fontSize,fontFamily:'Arial'});
  try {
    const widthOf = line => sample ? sample.measureSize(line).width : Array.from(line).length * 7;
    const textWidth = lines.reduce((largest,line)=>Math.max(largest,widthOf(line)),0);
    // Note reserves the right edge for the fold. Size to wrapped text plus
    // room above and below the visible compartment rows.
    const width = Math.min(290,Math.max(145,Math.ceil((textWidth+16)/0.9)));
    const usable = Math.floor(width*0.9)-16;
    const rows = lines.reduce((total,line)=>{
      if (!sample) return total + Math.max(1,Math.ceil(widthOf(line)/usable));
      sample.setAttrs({text:line,width:usable});
      return total + Math.max(1,Math.ceil(sample.height()/fontSize));
    },0);
    return {width,height:Math.max(36,rows*(fontSize+3)+12)};
  } finally {
    sample?.destroy();
  }
}

function orthogonalBoxRoute(from, to) {
  if (!validBoxRectangle(from) || !validBoxRectangle(to) || collides(from,to,0)) return null;
  const rough = computeOrthogonalLinePointsFromBoxes(from,to);
  const points = [];
  for (let i=0; i<rough.length; i+=2) {
    const x=Math.round(rough[i]), y=Math.round(rough[i+1]);
    const n=points.length;
    if (points[n-2]===x && points[n-1]===y) continue;
    if (n>=4 && ((points[n-4]===x && points[n-2]===x) || (points[n-3]===y && points[n-1]===y))) {
      points[n-2]=x;
      points[n-1]=y;
    } else points.push(x,y);
  }
  return points.length>=4 && !routeCrossesAnnotationObstacles(points,[from,to],0) ? points : null;
}

function routeCrossesAnnotationObstacles(points, obstacles, padding=5) {
  for (let i=0; i<points.length-2; i+=2) {
    const [x,y,endX,endY] = points.slice(i,i+4);
    const segment = {x:Math.min(x,endX),y:Math.min(y,endY),
      width:Math.abs(endX-x),height:Math.abs(endY-y)};
    if (obstacles.some(box=>collides(segment,box,padding))) return true;
  }
  return false;
}

function placeConnectedAnnotation(graphics, editorElements, target, targetBounds, size, placed, replacedId) {
  const boxes = Object.values(graphics).filter(item=>item.type==='Box' && item.elementId!==replacedId)
    .map(item=>[item.elementId,renderedBoxBounds(item,editorElements[item.elementId])])
    .filter(([,location])=>!!location);
  const labels = [];
  for (const graphic of Object.values(graphics)) {
    if (graphic.type!=='Line') continue;
    for (const {group} of Object.values(editorElements[graphic.elementId]?.compartments?.placements ?? {})) {
      const layer=group?.getLayer?.();
      const rect=layer && group.getClientRect({relativeTo:layer});
      if (validBoxRectangle(rect)) labels.push(rect);
    }
  }
  const pending = placed.filter(rect=>!boxes.some(([,known])=>known.x===rect.x && known.y===rect.y));
  const occupied = [...boxes.map(([,rect])=>rect),...labels,...pending];
  const routeObstacles = [...boxes.filter(([id])=>id!==target.elementId).map(([,rect])=>rect),...labels,...pending];
  const {x,y,width,height} = targetBounds;
  const left = x+(width-size.width)/2, top = y+(height-size.height)/2;
  let fallback;
  for (let ring=0; ring<24; ring++) {
    const gap=32+ring*65;
    for (const offset of [0,-0.5,0.5,-1,1]) {
      const dx=offset*size.width, dy=offset*size.height;
      for (const [px,py] of [[left+dx,y+height+gap],[left+dx,y-gap-size.height],
        [x+width+gap,top+dy],[x-gap-size.width,top+dy]]) {
        const location={x:Math.round(px),y:Math.round(py),...size};
        if (location.x<0 || location.y<0 || occupied.some(rect=>collides(location,rect))) continue;
        const points=orthogonalBoxRoute(location,targetBounds);
        if (!points) continue;
        const placement={location,points};
        if (!routeCrossesAnnotationObstacles(points,routeObstacles)) return placement;
        fallback ??= placement;
      }
    }
  }
  return fallback;
}

async function synchronizeConnectedAnnotation(task,registry,context,settings,policy,prefixes,editor,placed,beforeWrite) {
  const {bucket,iri,action,value,oldValue,field} = task;
  const previous = action==='remove' ? value : oldValue;
  const result = {field,bucket,iri,action,propertyIri:value?.p,annotationValue:value?.annotation?.value};
  const blocked = reason => ({...result,status:'deferred',reason});
  const skip = reason => ({...result,status:'skipped',reason});
  if (!connectedAnnotationVisible(bucket,settings,!!previous || value?.existingProperty===true))
    return skip('Graphical entity annotations are disabled by import settings');
  if (action==='add' ? policy.addNewElements===false || policy.newElementPlacement==='none' ||
      (!value?.newTarget && policy.updateExistingElements===false) :
      policy.updateExistingElements===false || (action==='remove' &&
        ['missingElements','missingRelationships','missingCompartmentRows'].some(key=>policy[key]!=='delete')))
    return skip('Sync parameters preserve the existing Annotation representation');
  const identity = connectedAnnotationIdentity(value?.annotation);
  if (!context?.diagramId || !activeBoxDeletionContext(context) || !identity || !value.p)
    return blocked('The active diagram or RDF Annotation value could not be verified');

  const targetType = bucket==='classes' ? 'Class' : 'Individual';
  const key = graphicalSemanticKey(targetType,iri);
  const known = registry.findByKey(key);
  const live = await readExistingDiagram(context);
  const graphics = live._diagramElements, compartments = live._compartmentIndex;
  const targetId = live._semanticIndex[key];
  const target = graphics[targetId];
  const targetNames = compartments[targetId]?.all.filter(row=>row.name==='Name') ?? [];
  if (!target || targetNames.length!==1 || known.status!=='unique' ||
      known.elementId!==targetId || (previous && previous.targetId!==targetId) ||
      resolveGraphicalName(targetNames[0].input??targetNames[0].value,prefixes)!==iri)
    return blocked('The Class or Individual Annotation target is missing, changed or ambiguous');
  if (live.classes[iri] && live.individuals[iri]) return blocked('The annotation subject has both a Class and an Individual box');
  const peers = asArray(live._connectedAnnotations).filter(item=>item.bucket===bucket &&
    item.iri===iri && (item.p===value.p || !item.p));
  if (peers.some(item=>item.ambiguous) ||
      new Set(peers.map(item=>connectedAnnotationIdentity(item.annotation))).size!==peers.length)
    return blocked('The attached Annotation boxes require Review');

  const matching = peers.filter(item=>connectedAnnotationIdentity(item.annotation)===identity);
  if (action==='add' && matching.length===1)
    return {...result,status:'preserved',elementId:matching[0].boxId,connectorId:matching[0].connectorId};
  if (action==='update' && matching.some(item=>item.boxId!==previous.boxId))
    return blocked('Another connected Annotation already has this value');

  const request = {...context,action,target:{graphic:target,name:targetNames[0]},
    ...(task.kind==='reviewed-annotation' && action==='remove' ? {reviewed:true} : {})};
  if (previous) {
    const current = peers.find(item=>item.boxId===previous.boxId && item.connectorId===previous.connectorId);
    if (!current || connectedAnnotationIdentity(current.annotation)!==connectedAnnotationIdentity(previous.annotation))
      return blocked('The Annotation value or its Connector changed after planning');
    const box = registry.diagramElements[previous.boxId], connector = registry.diagramElements[previous.connectorId];
    if (!box || !connector ||
        !storedRowsMatch(registry.compartmentIndex[targetId]?.all.filter(row=>row.name==='Name') ?? [],targetNames))
      return blocked('The named Annotation target or box snapshot changed');
    request.existing = {box,connector,rows:registry.compartmentIndex[previous.boxId]?.all ?? []};
  }

  if (action!=='remove') {
    const nameRow = previous && request.existing.rows.find(row=>row.name==='AnnotationType');
    const name = nameRow?.input ?? nameRow?.value ?? graphicalNameFromIri(value.p,prefixes,{annotation:true});
    const encoded = encodeConnectedAnnotationValue(value.annotation);
    if (!name || !encoded || resolveGraphicalName(name,prefixes,{annotation:true})!==value.p)
      return blocked('The annotation property or RDF value cannot be displayed safely');
    const names = [name,value.p,'<'+value.p+'>',
      ...peers.flatMap(item=>asArray(compartments[item.boxId]?.all)
        .filter(row=>row.name==='AnnotationType').map(row=>row.input??row.value))]
      .filter(name=>name && resolveGraphicalName(name,prefixes,{annotation:true})===value.p);
    request.annotation = {name,...encoded};
    request.names = [...new Set(names)];
    request.identity = identity;
    request.propertyIri = value.p;
  }
  if (action==='add' || action==='repair') {
    const elements = editor?.getElements?.() ?? {};
    const editorElements = elements instanceof Map ? Object.fromEntries(elements) : elements;
    const bounds = renderedBoxBounds(target,editorElements[targetId]);
    if (!bounds) return blocked('The annotation target has no usable position');
    request.targetBounds = bounds;
    request.placement = placeConnectedAnnotation(graphics,editorElements,target,bounds,
      connectedAnnotationSize(request.annotation),placed,previous?.boxId);
    if (action==='add' && !request.placement) return blocked('No free position for the connected Annotation');
    if (action==='repair') {
      const box = renderedBoxBounds(graphics[previous.boxId],editorElements[previous.boxId]);
      request.currentRoute = box && {location:box,points:orthogonalBoxRoute(box,bounds)};
    }
  }
  if (!activeBoxDeletionContext(context)) return blocked('The active diagram changed');
  beforeWrite();
  const outcome = await Meteor.callAsync('owlgred.sync.connectedAnnotation',request);
  if (validBoxRectangle(outcome?.location)) placed.push(outcome.location);
  if (['added','repaired'].includes(outcome?.status)) {
    registry.serverLayoutElementIds.add(outcome.elementId);
    registry.serverLayoutElementIds.add(outcome.connectorId);
  }
  if (outcome?.status==='removed') {
    registry.deletedLineIds.add(outcome.elementId);
    registry.deletedLineIds.add(outcome.connectorId);
  }
  return outcome?.status ? {...result,...outcome,rdfValueIdentity:identity} :
    blocked('The server did not confirm the connected Annotation edit');
}

function propertyConnectorField(point, box, all) {
  const from = point.startElement === box.elementId ? box : all[point.startElement];
  const to = point.endElement === box.elementId ? box : all[point.endElement];
  if (!from || !to || from.elementId===to.elementId) return null;
  const outgoing = from.elementId===box.elementId;
  const peer = outgoing ? to : from;
  const peerType = peer.elementTypeName;
  if (point.elementTypeName==='linePropertyClass') {
    if (!outgoing && peerType==='Class') return {field:'domain',peer};
    if (outgoing && peerType===(box.elementTypeName==='DataProperty' ? 'DataType' : 'Class'))
      return {field:'range',peer};
  }
  if (point.elementTypeName==='GeneralizationProperty' &&
      (peerType===box.elementTypeName || box.elementTypeName==='ObjectProperty' && peerType==='Association'))
    return {field:outgoing?'superProperties':'incomingHierarchy',peer};
  return null;
}

function namedGraphicIri(graphic) {
  try { return JSON.parse(graphic.semanticKey)[3]; }
  catch { return null; }
}

async function propertyEndpoint(registry, type, iri, prefixes) {
  if (type==='Class') {
    const found = registry.findByKey(graphicalSemanticKey(type,iri));
    if (found.status!=='unique') return null;
    await verifyClassBoxForGeneralization(found,registry);
    return found;
  }
  const bucket = Object.keys(NAMED_BOX_TYPES).find(key=>NAMED_BOX_TYPES[key]===type);
  const found = bucket && await verifyNamedBoxLive(registry,bucket,iri,prefixes);
  return found?.status==='unique' ? found : null;
}

async function propertyBoxTopology(registry, box, prefixes) {
  const id = box.elementId;
  const current = {...registry.diagramElements,...Object.fromEntries(registry.insertedPropertyConnectors)};
  const candidates = Object.values(current).filter(line=>(line.startElement===id || line.endElement===id) &&
      !registry.deletedLineIds.has(line.elementId));
  const linked = await classGraphConnectedIds(id);
  if (JSON.stringify(linked)!==JSON.stringify(candidates.map(line=>line.elementId).sort()))
    throw new Error('Property connectors changed since the diagram was read');
  const relevant = [];
  for (const line of candidates) {
    const role = propertyConnectorField(line,box,registry.diagramElements);
    if (!role) {
      if (['linePropertyClass','GeneralizationProperty'].includes(line.elementTypeName))
        throw new Error('An existing property connector has unsupported endpoints');
      continue;
    }
    const iri = namedGraphicIri(role.peer);
    let peerVerified = false;
    if (role.peer.elementTypeName==='Association') {
      const id = role.peer.elementId;
      const name = associationFieldIri(registry,id,'Name',prefixes);
      const inverse = associationFieldIri(registry,id,'NameInv',prefixes);
      if (name.status==='unique' && name.iri===iri && inverse.status!=='ambiguous' && !inverse.name) {
        const check = await verifyNamedBoxCompartmentRoots(registry,id,['Name','NameInv']);
        if (check.status==='ok') {
          await verifyClassGraphElementLive(role.peer);
          peerVerified = true;
        }
      }
    } else peerVerified = !!await propertyEndpoint(registry,role.peer.elementTypeName,iri,prefixes);
    if (line.semanticKeyStatus!=='unique' || !iri || !peerVerified)
      throw new Error('An existing property connector is ambiguous');
    await verifyClassGraphElementLive(line);
    relevant.push({...role,iri,line});
  }
  return relevant;
}

async function reconcilePropertyConnectors(field, edges, next, box, task, registry, context,
    settings, policy, prefixes, beforeWrite) {
  const base = {field,bucket:task.bucket,iri:task.iri,elementId:box.elementId};
  const outcome = (status,reason,extra) => ({...base,status,reason,...extra});
  const current = edges.filter(edge=>edge.field===field);
  const old = new Set(current.map(edge=>edge.iri));
  if (current.length!==old.size || next.some(iri=>!instanceOfNamedIri(iri) || !/^[A-Za-z][A-Za-z0-9+.-]*:/.test(iri)))
    return [outcome('deferred','Property connector identities or incoming IRIs are ambiguous')];
  const removals = current.filter(edge=>!next.includes(edge.iri));
  const additions = next.filter(iri=>!old.has(iri));
  if (!removals.length && !additions.length) return [];
  if (removals.length && (policy.missingRelationships!=='delete' ||
      field==='superProperties' && policy.missingCompartmentRows!=='delete'))
    return [outcome('skipped','Removal policies keep the existing property connectors')];
  if (additions.length && (policy.addNewElements===false || policy.newElementPlacement==='none'))
    return [outcome('skipped','New connector placement is disabled')];
  if (field==='range' && task.bucket==='dataProperties' && additions.length)
    return [outcome('deferred','Datatype ranges use the existing Range compartment')];
  const type = field==='superProperties' ? 'GeneralizationProperty' : 'linePropertyClass';
  if (!await ElementTypes.findOneAsync({name:type,diagramTypeId:context.diagramTypeId}))
    return [outcome('deferred',type+' is not configured in this diagram')];
  const owner = await propertyEndpoint(registry,box.elementTypeName,task.iri,prefixes);
  if (!owner) return [outcome('deferred','Property box changed before writing a connector')];
  const peerType = field==='superProperties' ? box.elementTypeName : 'Class';
  const create = [];
  for (const iri of additions) {
    const endpoint = await propertyEndpoint(registry,peerType,iri,prefixes);
    if (!endpoint || endpoint.elementId===box.elementId)
      return [outcome('deferred','No unique connector endpoint for '+iri)];
    const [start,end] = field==='domain' ? [endpoint,owner] : [owner,endpoint];
    const points = generalizationPoints(start.graphic.location,end.graphic.location);
    if (!points) return [outcome('deferred','Property connector geometry could not be resolved')];
    create.push({iri,start,end,points});
  }
  const requests = [];
  for (const edge of removals) {
    let rows = [];
    if (type==='GeneralizationProperty') {
      const known = await annotationsForRelationshipRemoval(registry,edge.line.elementId,
        ['Annotation'],[],task.bucket==='dataProperties'?'SubDataPropertyOf':'SubObjectPropertyOf');
      if (known.reason) return [outcome('deferred',known.reason)];
      rows = known.rows;
    }
    const payload = {...context,source:{graphic:edge.line,rows:task.reviewed ?
      registry.compartmentIndex[edge.line.elementId]?.all ?? [] : rows},allowAnnotationRemoval:rows.length>0,
      reviewed:!!task.reviewed};
    const checked = await Meteor.callAsync('owlgred.sync.retirePropertyGraphic',{...payload,checkOnly:true});
    if (checked?.status!=='verified')
      return [outcome('deferred',checked?.reason || 'Property connector removal could not be verified')];
    requests.push({edge,payload});
  }
  const writes = [], inserted = [];
  for (const {iri,start,end,points} of create) {
    if (!activeBoxDeletionContext(context)) throw new Error('The active property diagram changed');
    const src = registry.wrappers.get(start.elementId) ?? await registry.loadExistingElement(start.elementId);
    const dst = registry.wrappers.get(end.elementId) ?? await registry.loadExistingElement(end.elementId);
    beforeWrite();
    const created = await createTrackedSyncElement(registry,points,type,true,src,dst);
    const id = created?._id?.();
    const live = id && await Elements.findOneAsync({_id:id});
    if (!live || live.startElement!==start.elementId || live.endElement!==end.elementId)
      throw new Error('Property connector insert could not be verified');
    registry.insertedPropertyConnectors.set(id,{...live,elementId:id,elementTypeName:type,
      semanticKeyStatus:'unique'});
    inserted.push(id);
    writes.push(outcome('added',null,{propertyIri:task.iri,endpointIri:iri,lineElementId:id}));
  }
  for (const {edge,payload} of requests) {
    beforeWrite();
    const removed = await Meteor.callAsync('owlgred.sync.retirePropertyGraphic',payload);
    if (removed?.status!=='removed') {
      if (writes.some(item=>item.status==='removed'))
        throw new Error(removed?.reason || 'Property connector removal failed after a write');
      for (const id of inserted) {
        const graphic = registry.insertedPropertyConnectors.get(id);
        const cleaned = await Meteor.callAsync('owlgred.sync.retirePropertyGraphic',
          {...context,source:{graphic,rows:[]}});
        if (cleaned?.status!=='removed')
          throw new Error('The old connector changed and the replacement could not be rolled back');
        registry.deletedLineIds.add(id);
      }
      return [outcome('deferred',removed?.reason || 'Property connector removal failed')];
    }
    registry.deletedLineIds.add(edge.line.elementId);
    writes.push(outcome('removed',null,{propertyIri:task.iri,endpointIri:edge.iri,lineElementId:edge.line.elementId}));
  }
  return writes;
}

async function updateStandaloneProperty(task, registry, context, settings, policy, prefixes, beforeWrite, removeRow) {
  const {bucket,iri,value} = task;
  const data = bucket==='dataProperties';
  const found = await verifyNamedBoxLive(registry,bucket,iri,prefixes);
  const result = (status,field,reason) => ({bucket,iri,field,status,reason,elementId:value.elementId});
  if (!context?.diagramId || !activeBoxDeletionContext(context) || found.status!=='unique' ||
      found.elementId!==value.elementId)
    return [result('deferred',task.field,found.reason || 'The standalone property box changed')];
  if (policy.updateExistingElements===false ||
      (settings[data?'showDataProperties':'showObjectProperties']??true)!==true)
    return [result('skipped',task.field,'Import or sync settings preserve the existing property box')];
  const {before} = value;
  const id = found.elementId;
  const outcomes = [];
  const differs = field => JSON.stringify(before[field])!==JSON.stringify(value[field]);
  const verified = async root => {
    const roots = await verifyNamedBoxCompartmentRoots(registry,id,[root]);
    if (roots.status==='ok') return true;
    outcomes.push(result('deferred',root,roots.reason));
    return false;
  };
  let topology = [];
  if (['domain','range','superProperties','rangeExpression','domainExpressions','rangeExpressions'].some(differs)) {
    try { topology = await propertyBoxTopology(registry,found.graphic,prefixes); }
    catch (error) { return [result('deferred',task.field,error.message)]; }
  }
  for (const field of ['domain','range']) {
    const expressions = field+'Expressions';
    if (!differs(field) && !differs(expressions) && !(data && field==='range' && differs('rangeExpression'))) continue;
    const output = reason => outcomes.push(result('deferred',field,reason));
    if (asArray(value[expressions]).length || asArray(before[expressions]).length) {
      output('An anonymous Class endpoint requires Review'); continue;
    }
    const root = field==='domain' ? 'Domain' : 'Range';
    if (!await verified(root)) continue;
    const scalar = namedBoxScalarSnapshot(registry,id,root);
    if (scalar.status!=='ok') {output(scalar.reason);continue;}
    const oldText = scalar.row?.input || '';
    const edges = topology.filter(edge=>edge.field===field);
    const dataRange = data && field==='range';
    if (!oldText && !dataRange) {
      outcomes.push(...await reconcilePropertyConnectors(field,topology,value[field],found.graphic,task,
        registry,context,settings,policy,prefixes,beforeWrite));
      continue;
    }
    if (edges.length && !dataRange) {output('Both text and connectors represent this endpoint');continue;}
    const replaces = !!oldText && (differs(field) || differs('rangeExpression'));
    if (replaces && (policy.missingRelationships!=='delete' || policy.missingCompartmentRows!=='delete')) {
      outcomes.push(result('skipped',field,'Missing relationship and compartment settings keep the old endpoint'));continue;
    }
    if (value[field].length>1 || (dataRange && (value.rangeExpressionIssue ||
        (before.rangeExpression && !before.canonicalRangeExpression) ||
        value.rangeExpression && (!value.canonicalRangeExpression || value.range.length)))) {
      output('The single compartment cannot represent the incoming endpoint set');continue;
    }
    const target = value[field][0];
    const text = dataRange && value.canonicalRangeExpression
      ? classExpressionDisplayText(value.canonicalRangeExpression,prefixes,true)
      : target ? (dataRange ? namedBoxBuiltinDatatype(target) : null) || graphicalNameFromIri(target,prefixes) : '';
    if (target && !text) {output('The property endpoint cannot be displayed');continue;}
    if (edges.length) {
      // Legacy datatype connectors can be retired, but a replacement range
      // belongs in the standard scalar compartment.
      if (policy.missingRelationships!=='delete') {
        outcomes.push(result('skipped',field,'Missing relationships is keeping a legacy datatype connector'));continue;
      }
      if (edges.length===1 && edges[0].iri===target && !oldText) continue;
      if (!await ElementTypes.findOneAsync({name:'linePropertyClass',diagramTypeId:context.diagramTypeId})) {
        output('Legacy datatype connector type is unavailable');continue;
      }
      let blocked = false;
      for (const edge of edges) {
        const status = await Meteor.callAsync('owlgred.sync.retirePropertyGraphic',
          {...context,source:{graphic:edge.line,rows:[]},checkOnly:true});
        if (status?.status!=='verified') {output(status?.reason || 'Legacy range could not be verified');blocked=true;break;}
      }
      if (blocked) continue;
    }
    outcomes.push({...await updateNamedBoxScalar(registry,id,root,text,text?`${root}: ${text}`:'',beforeWrite),field});
    if (edges.length) outcomes.push(...await reconcilePropertyConnectors(field,topology,[],found.graphic,task,
      registry,context,settings,policy,prefixes,beforeWrite));
  }
  if (differs('multiplicity') && await verified('Multiplicity'))
    outcomes.push(await updateNamedBoxScalar(registry,id,'Multiplicity',value.multiplicity,value.multiplicity,beforeWrite));
  for (const [flag,[root]] of Object.entries(ASSOCIATION_CHARACTERISTIC_FIELDS)) {
    if (before.characteristics[flag]===value.characteristics[flag]) continue;
    if (data ? flag!=='FunctionalProperty' || (settings.showDataPropertiesIsFunctional??true)!==true :
        !associationCharacteristicVisible(flag,settings)) {
      outcomes.push(result('skipped',flag,'The property characteristic is hidden or unsupported'));continue;
    }
    const field = data ? 'IsFunctional' : root;
    if (await verified(field)) {
      const [input,display] = associationCharacteristicWriteValues(flag,value.characteristics[flag]===true);
      outcomes.push({...await updateNamedBoxScalar(registry,id,field,input,display,beforeWrite),field:flag});
    }
  }
  for (const relation of ATTR_RELATIONS) {
    const {field:root,source:field} = relation;
    if (!differs(field)) continue;
    if ((settings[attributeSetting(relation,data?'data':'object')]??true)!==true) {
      outcomes.push(result('skipped',field,'The property hierarchy or relation is hidden'));continue;
    }
    if (!await verified(root)) continue;
    const spec = ASSOCIATION_PROPERTY_RELATION_SPECS[field];
    const stored = registry.getCompartmentRows(id,root);
    const textRows = stored.map(row=>({row,iri:resolveGraphicalName(graphicalRowInput(row,root,spec.child),prefixes)}));
    const represented = new Set(textRows.map(item=>item.iri));
    if (textRows.some(item=>!item.iri) || represented.size!==textRows.length) {
      outcomes.push(result('deferred',field,'Existing property relation rows are ambiguous'));continue;
    }
    const removedRows = textRows.filter(item=>!value[field].includes(item.iri));
    const edges = topology.filter(edge=>edge.field===field);
    if (field==='superProperties' &&
        JSON.stringify([...new Set([...represented,...edges.map(edge=>edge.iri)])].sort())!==JSON.stringify(before[field])) {
      outcomes.push(result('deferred',field,'The property hierarchy changed since planning'));continue;
    }
    if ((removedRows.length && (policy.missingCompartmentRows!=='delete' || policy.missingRelationships!=='delete')) ||
        (edges.some(edge=>!value[field].includes(edge.iri)) && policy.missingRelationships!=='delete')) {
      outcomes.push(result('skipped',field,'Removal policies keep existing property relations'));continue;
    }
    const edgeValues = new Set(edges.map(edge=>edge.iri));
    const addText = [], expectedEdges = edges.filter(edge=>value[field].includes(edge.iri)).map(edge=>edge.iri);
    for (const peer of value[field].filter(iri=>!represented.has(iri)&&!edgeValues.has(iri))) {
      // The export configuration supports GeneralizationProperty lines
      // between ObjectProperty boxes. Data hierarchies use SuperProperties rows.
      const peerBox = field==='superProperties' && !data && !stored.length &&
        policy.addNewElements!==false && policy.newElementPlacement!=='none' &&
        registry.findByKey(graphicalSemanticKey('ObjectProperty',peer)).status==='unique';
      if (peerBox) expectedEdges.push(peer);
      else addText.push(peer);
    }
    const appliedEdges = field==='superProperties' ? await reconcilePropertyConnectors(field,topology,
      expectedEdges,found.graphic,task,registry,context,settings,policy,prefixes,beforeWrite) : [];
    outcomes.push(...appliedEdges);
    if (appliedEdges.some(item=>['deferred','skipped'].includes(item.status))) continue;
    const wrapper = await registry.loadExistingElement(id);
    for (const item of removedRows) {
      beforeWrite();
      await removeRow(item.row.compartmentId,{field:'annotationPropertySuperProperties',elementId:id,
        compartmentTypeId:item.row.compartmentTypeId,nestedType:root,nestedField:spec.child,
        expectedValue:item.iri,expectedRow:item.row,prefixes});
      if (await Compartments.findOneAsync({_id:item.row.compartmentId}))
        throw new Error('Property relation row removal could not be verified');
      outcomes.push(result('removed',field));
    }
    for (const peer of addText) {
      const name = graphicalNameFromIri(peer,prefixes);
      if (!name || resolveGraphicalName(name,prefixes)!==peer) {
        outcomes.push(result('deferred',field,'Cannot resolve a property relation name'));continue;
      }
      beforeWrite();await wrapper.addCompartmentSubCompartments2(root,[{name:spec.child,value:name}]);
      outcomes.push(result('submitted',field));
    }
  }
  if (differs('annotations') && (settings[data?'showDataPropertyAnnotations':'showObjectPropertyAnnotations']??true)===true &&
      await verified('Annotation')) {
    const a = new Map(before.annotations.map(row=>[classAnnotationIdentity(row),row]));
    const b = new Map(value.annotations.map(row=>[classAnnotationIdentity(row),row]));
    const edits = [...value.annotations.filter(row=>!a.has(classAnnotationIdentity(row)) && graphAnnotationSupported(row))
      .map(value=>({action:'add',value})),
      ...(policy.missingCompartmentRows==='delete' ? before.annotations
        .filter(row=>!b.has(classAnnotationIdentity(row))).map(value=>({action:'remove',value})) : [])];
    outcomes.push(...await updateNamedBoxAnnotations(edits,registry,id,prefixes,beforeWrite,removeRow));
  }
  for (const field of ['qualifiers','inverseOf'])
    if (differs(field)) outcomes.push(result('deferred',field,'The standalone box has no supported writer for this field'));
  return outcomes.map(item=>({...item,bucket,iri}));
}

async function currentPropertySnapshot(id, context, compartmentId = null) {
  const element = await Elements.findOneAsync({_id:id,diagramId:context.diagramId,
    projectId:context.projectId,versionId:context.versionId});
  if (!element) return null;
  const type = await ElementTypes.findOneAsync({_id:element.elementTypeId});
  if (!type?.name) return null;
  const {type:kind,elementTypeId} = element;
  const graphic = {...element,elementId:id,elementTypeName:type.name,type:kind,elementTypeId};
  const rows = await Compartments.find({elementId:id}).fetchAsync();
  const snapshot = [];
  for (const row of rows.filter(row=>!compartmentId || row._id===compartmentId)) {
    const definition = await CompartmentTypes.findOneAsync({_id:row.compartmentTypeId});
    if (!definition?.name) return null;
    snapshot.push(storedRowSnapshot(row,definition.name));
  }
  return {graphic,rows:snapshot,...(compartmentId ? {compartmentId} : {})};
}

async function migratePropertyRepresentation(task, registry, context, settings, policy, prefixes, beforeWrite) {
  const {iri,bucket,value,field} = task;
  const result = (status,reason,more) => [{field,bucket,iri,status,reason,...more}];
  if (!context?.diagramId || !activeBoxDeletionContext(context))
    return result('deferred','The active property diagram changed');
  if (policy.updateExistingElements===false || policy.addNewElements===false ||
      policy.newElementPlacement==='none' || policy.missingRelationships!=='delete' ||
      policy.missingCompartmentRows!=='delete' ||
      (value.source.type==='box' && policy.missingElements!=='delete'))
    return result('skipped','Property migration requires permission to create and retire its representations');
  const kind = bucket==='dataProperties' ? 'data' : 'object';
  const graph = value.target==='association';
  if (graph ? !associationsVisible(settings) : !classAttributeVisible(settings,kind))
    return result('skipped','The replacement representation is hidden');
  const [domain] = value.state.domain, [range] = value.state.range;
  const sourceClass = await propertyEndpoint(registry,'Class',domain,prefixes);
  const rangeClass = kind==='object' ? await propertyEndpoint(registry,'Class',range,prefixes) : null;
  if (!sourceClass || (kind==='object' && !rangeClass))
    return result('deferred','The property has no unique Class endpoint for migration');
  const identity = {iri,domain,range,domainId:sourceClass.elementId,
    rangeId:rangeClass?.elementId ?? null,kind,prefixes};
  const sourceId = value.source.elementId;
  const graphic = registry.diagramElements[sourceId];
  const oldRows = registry.compartmentIndex[sourceId];
  if (!graphic || graphic.semanticKeyStatus!=='unique' || !Array.isArray(oldRows?.all))
    return result('deferred','The old property representation is ambiguous');
  const source = {graphic,rows:oldRows.all};
  if (value.source.compartmentId) {
    source.compartmentId = value.source.compartmentId;
    source.rows = source.rows.filter(row=>row.compartmentId===source.compartmentId);
    if (source.rows.length!==1) return result('deferred','The source Attribute row is missing');
  } else if (value.source.type==='box') {
    source.links = Object.values(registry.diagramElements).filter(line=>
      line.startElement===sourceId || line.endElement===sourceId).map(line=>
        ({graphic:line,rows:registry.compartmentIndex[line.elementId]?.all}));
    if (source.links.some(link=>!Array.isArray(link.rows) || link.graphic.semanticKeyStatus!=='unique'))
      return result('deferred','A source property connector is ambiguous');
  }
  const retire = (source,replacement,extra={}) => Meteor.callAsync('owlgred.sync.retirePropertyGraphic',
    {...context,source,replacement,identity,reviewed:!!task.reviewed,...extra});
  const checked = await retire(source,null,{checkOnly:true});
  if (checked?.status!=='verified') return result('deferred',checked?.reason || 'The old representation could not be verified');

  const attribute = {kind,iri,property:value.property};
  let replacement;
  if (graph) {
    const appearance = {propertyIri:iri,domainIri:domain,rangeIri:range};
    const association = await ElementTypes.findOneAsync({name:'Association',diagramTypeId:context.diagramTypeId});
    const nameType = association && await CompartmentTypes.findOneAsync({name:'Name',elementTypeId:association._id});
    if (!nameType?._id) return result('deferred','The diagram has no readable Association Name');
    const peers = await Elements.find({diagramId:context.diagramId,elementTypeId:association._id,
      startElement:sourceClass.elementId,endElement:rangeClass.elementId}).fetchAsync();
    for (const peer of peers) {
      const row = await Compartments.findOneAsync({elementId:peer._id,compartmentTypeId:nameType._id});
      if (resolveGraphicalName(row?.input??row?.value,prefixes)===iri)
        return result('deferred','A replacement Association appeared since the diagram read');
    }
    const added = await addAssociationName(appearance,registry,prefixes,beforeWrite,
      policy.newElementPlacement ?? 'near',{mergeInverse:false,importSettings:settings});
    if (added.status!=='added') return result('deferred',added.reason || 'The Association replacement was not created');
    replacement = {elementId:added.lineElementId};
  } else {
    const owner = sourceClass.elementId;
    const definition = await CompartmentTypes.findOneAsync({name:'Attributes',elementTypeId:sourceClass.graphic.elementTypeId});
    if (!definition?._id) return result('deferred','The Class has no Attributes compartment definition');
    const readRows = async()=>Compartments.find({elementId:owner,compartmentTypeId:definition._id}).fetchAsync();
    const liveRows = await readRows();
    if (liveRows.some(row=>attributeNameIri(row,prefixes)===iri))
      return result('deferred','A replacement Attribute appeared since the diagram read');
    const wrapper = registry.wrappers.get(owner) ?? await registry.loadExistingElement(owner);
    beforeWrite();
    const added = await addClassAttribute(wrapper,attribute,prefixes,settings,{showDivider:!task.reviewed});
    if (added.status!=='added') return result('deferred',added.reason || 'The Attribute replacement was not created');
    const old = new Set(liveRows.map(row=>row._id));
    const appended = (await readRows()).filter(row=>!old.has(row._id) && attributeNameIri(row,prefixes)===iri);
    if (appended.length!==1) throw new Error('The new Attribute could not be verified before retiring its predecessor');
    replacement = {elementId:owner,compartmentId:appended[0]._id};
  }

  if (!activeBoxDeletionContext(context))
    throw new Error('The diagram changed after creating the replacement. Read it again before resuming.');
  const created = task.reviewed && await currentPropertySnapshot(replacement.elementId,context,replacement.compartmentId);
  if (task.reviewed && !created) throw new Error('The saved replacement property could not be verified');
  const retired = await retire(source,replacement);
  if (retired?.status!=='removed') {
    const snapshot = created || await currentPropertySnapshot(replacement.elementId,context,replacement.compartmentId);
    const restored = snapshot && await retire(snapshot,{elementId:sourceId,
      compartmentId:source.compartmentId,links:source.links},task.reviewed?{edit:'rollbackMigration'}:{});
    if (restored?.status!=='removed')
      throw new Error('The old property representation changed and the replacement could not be rolled back');
    for (const id of restored.elementIds) registry.deletedLineIds.add(id);
    return result('deferred',retired?.reason || 'Migration was rolled back because its source changed');
  }
  for (const id of retired.elementIds) registry.deletedLineIds.add(id);
  for (const id of retired.compartmentIds) registry.deletedCompartmentIds.add(id);
  if (task.reviewed && !graph) {
    const wrapper = await registry.loadExistingElement(replacement.elementId);
    if (typeof wrapper.setHorizontalLine==='function') await wrapper.setHorizontalLine('HorizontalLine6');
  }
  return result('updated',null,{representation:graph?'Association':'Class Attribute',
    elementId:replacement.elementId,propertyIri:iri});
}

const reviewedAnnotationOwnerRoots = [
  'Name','NameInv','Property','InvProperty','IsNegativeAssertion','InvIsNegativeAssertion','EquivalentClasses'
];

async function executeReviewedAnnotation(task,registry,context,settings,policy,prefixes,addedNamespaceRows,
    editor,placed,applied,removeRow,beforeWrite,removedBoxIds) {
  const {annotationReview,field,bucket,iri,value,replacement,operation,elementId,root,rowId,attributeItem,anchorIds} = task;
  const base = {field,bucket,iri,annotationReview,action:operation};
  const defer = reason=>({...base,status:'deferred',reason});
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context) || !policy.updateExistingElements ||
      !reviewedAnnotationVisible(task,settings) || !['review','delete'].includes(policy.missingCompartmentRows) ||
      !await classExpressionNamespacesUnchanged(registry,addedNamespaceRows))
    return defer('The active diagram, namespaces, or annotation settings changed');
  if (operation==='remove' && (registry.deletedLineIds.has(elementId) || removedBoxIds.has(elementId) ||
      registry.deletedCompartmentIds.has(rowId)))
    return {...base,status:'preserved',reason:'The annotation was removed with its owner'};
  const approved = {...policy,missingCompartmentRows:'delete'};
  const live = await readExistingDiagram(context);
  const match = savedReviewedAnnotation(live,task);
  if (!match || JSON.stringify(match)!==JSON.stringify({elementId,root,
      ...(rowId?{rowId}:{}),...(attributeItem?{attributeItem}:{}),anchorIds}))
    return defer('The saved annotation or its owner changed after Review');

  const edit = {...task,action:operation,value:replacement ?? value,oldValue:replacement?value:null};
  if (field==='connectedAnnotation') {
    if (operation==='remove') {
      if (![policy.missingElements,policy.missingRelationships].every(value=>['review','delete'].includes(value)))
        return defer('The sync settings keep the connected Annotation box or Connector');
      Object.assign(approved,{missingElements:'delete',missingRelationships:'delete'});
    }
    const result = await synchronizeConnectedAnnotation(edit,registry,context,settings,approved,prefixes,editor,placed,beforeWrite);
    return {...result,annotationReview};
  }
  if (field==='ontologyAnnotation') {
    const result = await synchronizeOntologyAnnotation(edit,registry,context,settings,approved,prefixes,placed,beforeWrite);
    return {...result,annotationReview};
  }
  if (field==='axiomAnnotation' && operation==='update') {
    const result = await synchronizeAxiomAnnotation(edit,registry,context,settings,approved,prefixes,applied,removeRow,beforeWrite);
    return {...result,annotationReview};
  }

  const graphic = live._diagramElements[elementId];
  const row = live._compartmentIndex[elementId]?.byId?.[rowId];
  const original = registry.compartmentIndex[elementId]?.byId?.[rowId];
  const exactGraphic = (a,b)=>a && b &&
    ['elementTypeId','type','location','points','style','styleId','data','targetId','startElement','endElement','layoutSettings']
      .every(key=>JSON.stringify(a[key]??null)===JSON.stringify(b[key]??null));
  if (!exactGraphic(graphic,registry.diagramElements[elementId]) || !original || !row ||
      (!attributeItem && !storedRowsMatch([original],[row])) ||
      (attributeItem && !savedAnnotationList(original.subCompartments?.Attributes?.Attributes?.Annotation)
        ?.some(item=>JSON.stringify(item)===JSON.stringify(attributeItem))))
    return defer('The selected annotation row changed after Review');

  const rowsFor = (index,id,roots)=>asArray(index[id]?.all).filter(row=>roots.includes(row.name));
  const evidence = [...new Set([elementId,...anchorIds])].map(id=>{
    const current = live._diagramElements[id];
    const roots = reviewedAnnotationOwnerRoots;
    const rows = rowsFor(live._compartmentIndex,id,roots);
    return exactGraphic(current,registry.diagramElements[id]) &&
      storedRowsMatch(rowsFor(registry.compartmentIndex,id,roots),rows) ? {graphic:current,roots,rows} : null;
  });
  if (evidence.includes(null)) return defer('An annotation owner or axiom endpoint changed after Review');
  const annotationRoots = field==='annotations'?['Annotation','Comment']:[root];
  const expected = rowsFor(live._compartmentIndex,elementId,annotationRoots);
  const dependencies = field==='axiomAnnotation' || field==='associationAnnotation' ?
    Object.values(live._diagramElements).filter(g=>[g.startElement,g.endElement,g.targetId].includes(elementId)) : undefined;
  let attributeEdit;
  if (attributeItem) {
    const definition = await CompartmentTypes.findOneAsync({_id:row.compartmentTypeId});
    if (definition?.name!=='Attributes' || definition.elementTypeId!==graphic.elementTypeId)
      return defer('The Attributes compartment definition changed');
    const next = buildUpdatedClassAttributeRow(row.subCompartments,[],[],
      [{action:'remove',subfield:'annotations',item:value.item}],prefixes);
    attributeEdit = {item:attributeItem,subCompartments:next.subCompartments,input:next.fullText,
      value:Dialog.buildCompartmentValue(definition,next.fullText)};
  }
  beforeWrite();
  const outcome = await Meteor.callAsync('owlgred.sync.removeAxiomAnnotationRow',{
    ...context,graphic,row,review:{evidence,annotationRoots,expected,dependencies,attributeEdit}
  });
  if (outcome?.status==='deferred') return defer(outcome.reason);
  if (outcome?.status!=='removed' || outcome.compartmentId!==rowId)
    throw new Error('The server did not confirm the reviewed annotation edit');
  if (root!=='Comment' && !attributeEdit) registry.deletedCompartmentIds.add(rowId);
  return {...base,status:'removed',elementId,compartmentId:rowId};
}

async function executeReviewedIndividualFact(task,registry,context,settings,policy,prefixes,addedNamespaceRows,beforeWrite) {
  const {value:selection} = task;
  const bases = selection.map(item=>({field:item.field,iri:item.factReview.subject,factReview:item.factReview}));
  const defer = reason=>bases.map(item=>({...item,status:'deferred',reason}));
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context) || !policy.updateExistingElements ||
      !await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) return defer('The diagram or its namespace bindings changed');
  const current = await readExistingDiagram(context);
  const allow = mode=>['review','delete'].includes(mode);
  const first = selection[0];
  const text = first.kind!=='link';
  const members = first.kind==='relation'?first.value:text?[first.iri]:[first.iri,first.value.object];
  const rowsFor = (diagram,id)=>diagram._compartmentIndex?.[id]?.all ?? [];
  const original = {_compartmentIndex:registry.compartmentIndex,_diagramElements:registry.diagramElements};
  const exactRows = (id,roots)=> {
    const filter = row=>!roots || roots.includes(row.name);
    return storedRowsMatch(rowsFor(original,id).filter(filter),rowsFor(current,id).filter(filter));
  };
  if (selection.some(item=>!individualFactReviewVisible(item.field,item.value,settings) ||
      item.kind!=='data' && !allow(policy.missingRelationships) ||
      (text || item.other || item.annotations?.length) && !allow(policy.missingCompartmentRows) ||
      item.annotations?.length && settings.showIndividualAnnotations===false))
    return defer('The current import or sync settings keep the assertion');
  for (const {factReview,iri,field,value,...saved} of selection) {
    const live = savedIndividualFactReview(current,iri,field,value);
    if (!live || JSON.stringify(live)!==JSON.stringify(saved))
      return defer('The assertion or its other representations changed after Review');
    if (text) {
      for (const {id,compartmentId} of saved.rows) {
        const one = row=>row.compartmentId===compartmentId;
        if (!storedRowsMatch(rowsFor(original,id).filter(one),rowsFor(current,id).filter(one)))
          return defer('The selected assertion row changed after Review');
      }
    } else {
      const expected = original._diagramElements[saved.lineId];
      const graphic = current._diagramElements[saved.lineId];
      if (!expected || !exactRows(saved.lineId) ||
          ['elementTypeId','type','location','points','style','styleId','data','targetId','startElement','endElement','layoutSettings']
            .some(key=>JSON.stringify(graphic[key]??null)!==JSON.stringify(expected[key]??null)))
        return defer('The selected LinkObject changed after Review');
    }
  }
  if (first.ownerIds.some(id=>!exactRows(id,['Name'])))
    return defer('An individual name changed after Review');
  const owners = first.ownerIds.map((id,index)=>({
    graphic:current._diagramElements[id],iri:members[index],
    rows:rowsFor(current,id).filter(row=>row.name==='Name' || row.name===first.root)
  }));
  const adjacent = Object.values(current._diagramElements).filter(item=>
    [item.startElement,item.endElement,item.targetId].some(id=>first.ownerIds.includes(id)));
  const links = text ? [] : adjacent.filter(g=>g.elementTypeName==='LinkObject' &&
    first.ownerIds.includes(g.startElement) && first.ownerIds.includes(g.endElement))
    .map(graphic=>({graphic,rows:rowsFor(current,graphic.elementId)}));
  const evidence = text ? {text:{kind:first.kind,root:first.root,rows:first.rows,value:first.value}} :
    {lineId:first.lineId,roles:selection.map(item=>({side:item.side,iri:item.iri,value:item.value,
      allowAnnotations:!!item.annotations?.length}))};
  beforeWrite();
  const outcome = await Meteor.callAsync('owlgred.sync.removeReviewedIndividualFact',{
    ...context,owners,adjacent,links,prefixes,...evidence
  });
  if (outcome?.status==='deferred') return defer(outcome.reason);
  const expectedLine = !text && (selection.length===2 || !first.other) ? first.lineId : undefined;
  const expectedTextRows = text && first.rows.map(row=>row.compartmentId);
  if (outcome?.status!=='removed' || !Array.isArray(outcome.compartmentIds) ||
      expectedLine!==(outcome.lineId ?? undefined) || text && !storedIdsEqual(expectedTextRows,outcome.compartmentIds))
    throw new Error('The server did not confirm the reviewed individual assertion removal');
  for (const id of outcome.compartmentIds) registry.deletedCompartmentIds.add(id);
  if (expectedLine) registry.deletedLineIds.add(expectedLine);
  return bases.map(item=>({...item,status:'removed'}));
}

async function executeReviewedProperty(task,registry,context,settings,policy,prefixes,addedNamespaceRows,beforeWrite,removeRow) {
  const {kind,action,iri,bucket,value,propertyReview} = task;
  const base = {field:'propertyReview',iri,bucket,action,representation:propertyReview.representation,propertyReview};
  const defer = reason=>[{...base,status:'deferred',reason}];
  const done = (status,extra)=>[{...base,status,...extra}];
  if (!context?.diagramTypeId || !activeBoxDeletionContext(context) || !policy.updateExistingElements ||
      !await classExpressionNamespacesUnchanged(registry,addedNamespaceRows))
    return defer('The diagram, update setting, or namespace bindings changed');
  const data = bucket==='dataProperties';
  if (settings[data?'showDataProperties':'showObjectProperties']===false)
    return defer('The import settings hide this property representation');
  const approved = {...policy,
    missingRelationships:policy.missingRelationships==='review'?'delete':policy.missingRelationships,
    missingCompartmentRows:policy.missingCompartmentRows==='review'?'delete':policy.missingCompartmentRows,
    missingElements:policy.missingElements==='review'?'delete':policy.missingElements};
  const rel = approved.missingRelationships==='delete', rows = approved.missingCompartmentRows==='delete';
  const keep = 'The current sync settings keep this property change';
  const rpc = payload=>Meteor.callAsync('owlgred.sync.retirePropertyGraphic',{...context,...payload,reviewed:true});
  if (kind==='migration') {
    return (await migratePropertyRepresentation({...task,field:'propertyMigration',reviewed:true},
      registry,context,settings,approved,prefixes,beforeWrite)).map(item=>({...base,...item}));
  }
  if (kind==='standaloneEndpoint') {
    const current = propertyReview.field==='Domain'?'domain':'range';
    const roots = registry.getCompartmentRows(value.elementId,propertyReview.field);
    const needsRows = data && current==='range' || roots.some(row=>String(row.input??row.value??'').trim());
    if (!rel || needsRows && !rows) return defer(keep);
    if (!needsRows && action==='replace') {
      if (!policy.addNewElements || policy.newElementPlacement==='none') return defer(keep);
      const owner = await propertyEndpoint(registry,data?'DataProperty':'ObjectProperty',iri,prefixes);
      if (owner?.elementId!==value.elementId) return defer('The standalone property box changed');
      const next = await propertyEndpoint(registry,'Class',value[current][0],prefixes);
      let topology;
      try { topology = await propertyBoxTopology(registry,owner.graphic,prefixes); }
      catch (error) { return defer(error.message); }
      const edges = topology.filter(edge=>edge.field===current);
      if (!next || edges.length!==1 || edges[0].iri!==value.before[current][0])
        return defer('The reviewed connector or its replacement Class changed');
      const [{line,iri:oldPeer}] = edges;
      const [start,end] = current==='domain'?[next,owner]:[owner,next];
      const points = orthogonalBoxRoute(start.graphic.location,end.graphic.location);
      if (!points) return defer('The replacement property connector route could not be computed');
      const source = {graphic:line,rows:registry.compartmentIndex[line.elementId]?.all};
      beforeWrite();
      const result = await rpc({source,edit:'rerouteEndpoint',endpoint:current,oldPeer,
        nextPeer:{id:next.elementId,iri:value[current][0]},identity:{iri,kind:data?'data':'object',prefixes},points});
      if (result?.status==='deferred') return defer(result.reason);
      if (result?.status!=='updated' || result.elementId!==line.elementId)
        throw new Error('The server did not verify the property connector change');
      registry.serverLayoutElementIds.add(line.elementId);
      registry.insertedPropertyConnectors.set(line.elementId,{...line,startElement:start.elementId,endElement:end.elementId,points});
      return done('updated',{lineElementId:line.elementId,elementId:owner.elementId});
    }
    return (await updateStandaloneProperty({...task,field:'standaloneProperty',reviewed:true},registry,context,
      settings,approved,prefixes,beforeWrite,removeRow)).map(item=>({...item,...base}));
  }
  if (kind==='hierarchyRows') {
    if (!rel || !rows) return defer(keep);
    const result = await removeReviewedPropertyGroup({...task,field:task.relationField,groupReview:{
      members:task.pairs.flat(),representation:propertyReview.representation
    }},registry,context,settings,policy,prefixes,beforeWrite);
    return [{...result,...base}];
  }

  const endpoint = async(name,expected='Class')=>{
    const verified = await propertyEndpoint(registry,expected,name,prefixes);
    return verified && {id:verified.elementId,iri:name,graphic:verified.graphic};
  };
  const id = task.source?.elementId ?? task.elementId;
  const graphic = registry.diagramElements[id];
  const index = registry.compartmentIndex[id];
  if (!graphic || !Array.isArray(index?.all) || graphic.semanticKeyStatus!=='unique')
    return defer('The reviewed graphic is no longer uniquely owned');
  const source = {graphic,rows:index.all};
  if (kind.startsWith('attribute')) {
    if (!classAttributeVisible(settings,data?'data':'object') || settings.showClasses===false || !rows ||
        kind!=='attributeRemove' && !rel) return defer(keep);
    source.compartmentId = task.source.compartmentId;
    source.rows = [index.byId?.[source.compartmentId]].filter(Boolean);
    const row = source.rows[0];
    const domain = await endpoint(task.source.classIri);
    const oldType = graphicalRowInput(row,'Attributes','Type');
    const oldRange = data && typeof oldType==='string' && isBuiltInDatatype(XSD_ATTR_IRI+oldType) ? XSD_ATTR_IRI+oldType : resolveGraphicalName(oldType,prefixes);
    const range = task.range ?? oldRange;
    const target = !data && await endpoint(range);
    if (!row || !domain || domain.id!==id || !range || !data && !target)
      return defer('The reviewed Attribute endpoints could not be verified');
    const identity = {iri,kind:data?'data':'object',domain:domain.iri,domainId:id,
      range,rangeId:target?.id ?? null,prefixes};
    const request = {source,identity,edit:'remove'};
    if (kind==='attributeMove') {
      if (!policy.addNewElements || policy.newElementPlacement==='none') return defer(keep);
      const next = await endpoint(task.destination);
      if (next?.id!==task.toId) return defer('The destination Class changed');
      Object.assign(request,{edit:'moveAttribute',nextDomain:next});
    } else if (kind==='attributeRange') {
      const nextIri = asArray(value.property?.range)[0];
      const next = data ? {iri:nextIri ?? null} : await endpoint(nextIri);
      const definition = await CompartmentTypes.findOneAsync({_id:row.compartmentTypeId});
      if (!next || definition?.name!=='Attributes' || definition.elementTypeId!==graphic.elementTypeId)
        return defer('The Attribute Type or its replacement could not be verified');
      const updated = buildUpdatedClassAttributeRow(row.subCompartments,
        serializeClassAttributeForOWLGrEd(value,prefixes,settings),['type'],[],prefixes);
      Object.assign(request,{edit:'attributeRange',nextRange:next,after:{input:updated.fullText,
        value:Dialog.buildCompartmentValue(definition,updated.fullText),subCompartments:updated.subCompartments}});
    }
    beforeWrite();
    const result = await rpc(request);
    if (result?.status==='deferred') return defer(result.reason);
    if (kind==='attributeRemove') {
      if (result?.status!=='removed' || !result.compartmentIds.includes(row.compartmentId))
        throw new Error('The server did not verify the Attribute removal');
      registry.deletedCompartmentIds.add(row.compartmentId);
      return done('removed',{elementId:id,compartmentId:row.compartmentId});
    }
    if (result?.status!=='updated' || result.compartmentId!==row.compartmentId)
      throw new Error('The server did not verify the Attribute change');
    if (kind==='attributeMove') {
      if (result.elementId!==task.toId) throw new Error('The Attribute moved to an unexpected Class');
      await (await registry.loadExistingElement(task.toId)).setHorizontalLine('HorizontalLine6');
    }
    return done('updated',{elementId:result.elementId,compartmentId:row.compartmentId});
  }

  if (kind==='hierarchyLink') {
    if (!rel || !rows || !propertyRelationDisplayForReview(settings,bucket,'Super')) return defer(keep);
    const [from,to] = await Promise.all(task.members.map(name=>endpoint(name,data?'DataProperty':'ObjectProperty')));
    if (!from || !to || graphic.startElement!==from.id || graphic.endElement!==to.id)
      return defer('The reviewed hierarchy endpoints changed');
    const allowAnnotationRemoval = propertyReview.annotations?.length>0 &&
      settings.showObjectPropertyAnnotations!==false;
    beforeWrite();
    const result = await rpc({source,allowAnnotationRemoval});
    if (result?.status==='deferred') return defer(result.reason);
    if (result?.status!=='removed' || !result.elementIds.includes(id))
      throw new Error('The server did not verify the hierarchy connector removal');
    registry.deletedLineIds.add(id);
    return done('removed',{lineElementId:id});
  }

  if (!associationsVisible(settings) || !rel || kind==='inverse' && !rows) return defer(keep);
  const inverse = kind==='inverse';
  if (inverse && settings.showObjectPropertiesMergeInverse===false) return defer(keep);
  const oldDomain = inverse?value.rangeIri:value.domainIri, oldRange = inverse?value.domainIri:value.rangeIri;
  const [domain,range] = await Promise.all([endpoint(oldDomain),endpoint(oldRange)]);
  if (!domain || !range || graphic.startElement!==domain.id || graphic.endElement!==range.id)
    return defer('The reviewed Association endpoints changed');
  const identity = {iri:inverse?value.inversePartnerIri:iri,kind:'object',domain:oldDomain,range:oldRange,
    domainId:domain.id,rangeId:range.id,prefixes};
  const request = {source,identity,edit:inverse?'inverse':'remove',...(inverse?{obsolete:iri}:{})};
  if (action==='replace') {
    if (!policy.addNewElements || policy.newElementPlacement==='none') return defer(keep);
    const [nextDomain,nextRange] = await Promise.all([endpoint(task.next.domainIri),endpoint(task.next.rangeIri)]);
    const points = nextDomain && nextRange &&
      orthogonalBoxRoute(nextDomain.graphic.location,nextRange.graphic.location);
    if (!points) return defer('The replacement Association route could not be computed');
    Object.assign(request,{edit:'reroute',nextDomain,nextRange,points});
  }
  beforeWrite();
  const result = await rpc(request);
  if (result?.status==='deferred') return defer(result.reason);
  if (request.edit==='remove') {
    if (result?.status!=='removed' || !result.elementIds.includes(id))
      throw new Error('The server did not verify the Association removal');
    registry.deletedLineIds.add(id);
    return done('removed',{lineElementId:id});
  }
  if (result?.status!=='updated' || result.elementId!==id)
    throw new Error('The server did not verify the Association change');
  if (request.edit==='reroute') registry.serverLayoutElementIds.add(id);
  return done('updated',{lineElementId:id});
}

function propertyRelationDisplayForReview(settings,bucket,relation) {
  const family = bucket==='dataProperties'?'Data':'Object';
  return settings[`show${family}Properties${relation}${family}Properties`]!==false;
}

const annotationGraphTypes = {
  EquivalentClass: ['Class','equivalentClasses'], Disjoint: ['Class','disjointWith'],
  ComplementOf: ['Class','complementOf'],
  SameAsIndivid: ['Individual',OWL_IRI+'sameAs'], DifferentIndivid: ['Individual',OWL_IRI+'differentFrom']
};

const configuredAxiomVisibility = {
  SubClassOf: settings=>graphicalSuperClassesVisible(settings) && classRowVisible('annotations',settings),
  AnonymousSubClassOf: (settings,_key,operand)=>settings.showClasses!==false &&
    graphicalSuperClassesVisible(settings) && classRowVisible('annotations',settings) &&
    (!operand.restriction || settings.showPropertyRestrictions!==false) &&
    (!operand.dataValue || settings.showDataProperties!==false),
  DisjointClasses: settings=>classGraphVisible('disjointWith',settings) && classRowVisible('annotations',settings),
  DifferentIndivids: settings=>individualGraphVisible(OWL_IRI+'differentFrom',settings) && settings.showIndividualAnnotations!==false,
  EquivalentClasses: settings=>classGraphVisible('equivalentClasses',settings) && classRowVisible('annotations',settings),
  ClassAssertion: settings=>instanceOfGraphicsVisible(settings) && settings.showIndividualAnnotations!==false,
  SubObjectPropertyOf: settings=>settings.showObjectProperties!==false &&
    settings.showObjectPropertiesSubObjectProperties!==false && settings.showObjectPropertyAnnotations!==false,
  ObjectAssertion: (settings,key)=>linkObjectFactVisible({p:key[2],object:key[3],negative:key[4]},settings) &&
    settings.showIndividualAnnotations!==false,
  SameAsIndivids: settings=>individualGraphVisible(OWL_IRI+'sameAs',settings) &&
    settings.showSameIndividualsGraphicsGroupAsBoxes!==false && settings.showIndividualAnnotations!==false
};

function configuredAxiomWasAdded(applied, id, key, root) {
  const [kind,a,b,c,negative] = key;
  return applied.some(item=>{
    if (kind==='SubClassOf' && item.field==='forkDefinition' && item.iri===b)
      return asArray(item.addedBranches).some(branch=>branch.elementId===id && branch.iri===a);
    if ((item.lineElementId ?? item.elementId)!==id || !['added','submitted'].includes(item.status)) return false;
    if (kind==='SubClassOf') return item.field==='superClasses' && item.subclassIri===a && item.superclassIri===b;
    if (kind==='DisjointClasses' || kind==='DifferentIndivids') return item.representation===kind &&
      classGroupKey(asArray(item.members))===classGroupKey(key.slice(1));
    if (kind==='ClassAssertion') return item.field==='types' && item.individualIri===a && item.classIri===b;
    if (kind==='SubObjectPropertyOf') return item.field==='superProperties' && item.propertyIri===a && item.endpointIri===b;
    if (kind==='ObjectAssertion') return item.field==='objFacts' && item.subjectIri===a && item.fact?.p===b &&
      item.fact.object===c && (item.fact.negative===true)===negative &&
      item.representation===(root==='AnnotationInv'?'InvProperty':'Property');
    return item.representation==='SameAsIndivids' && JSON.stringify(asArray(item.members).slice().sort())===JSON.stringify(key.slice(1));
  });
}

async function deleteConfiguredAnnotationRow(context, graphic, row, endpointEvidence) {
  const receipt = await Meteor.callAsync('owlgred.sync.removeAxiomAnnotationRow',{...context,graphic,row,...endpointEvidence});
  return receipt?.status==='removed';
}

async function writeLegacySameAs(task, owner, registry, context, prefixes, beforeWrite) {
  const {elementId:id} = owner;
  const annotation = task.value.annotation;
  const identity = classAnnotationIdentity(annotation);
  const old = owner.annotations[0];
  const result = (status,reason) => ({status,reason,elementId:id});
  if (task.action==='remove' && classAnnotationIdentity(old)!==identity)
    return result('deferred','The legacy SameAs annotation changed');
  if (task.action==='add' && old)
    return classAnnotationIdentity(old)===identity ? result('preserved') :
      result('deferred','The legacy SameAs group has one annotation slot');
  const raw = task.action==='remove' ? '' :
    annotation.lang ? JSON.stringify(annotation.v)+'@'+annotation.lang : annotation.v;
  if (task.action==='add' && !annotation.lang && /^(?:<|_:|")|@[^\s]+$/.test(raw))
    return result('deferred','This annotation value needs the repeated SameAs Annotation compartment');
  const edits = task.action==='remove' ? [['ValueLanguage','','']] : [
    ['AnnotationType',graphicalNameFromIri(annotation.p,prefixes,{annotation:true})],
    ['ValueLanguage',raw,'('+raw+')']
  ];
  for (const [name,input,value=input] of edits) {
    const write = await updateNamedBoxScalar(registry,id,name,input,value,beforeWrite);
    if (!['submitted','preserved'].includes(write.status)) return write;
  }
  const fresh = await readExistingDiagram({...context,axiomAnnotationsOnly:true});
  const after = fresh._axiomAnnotationRows[JSON.stringify(task.value.key)];
  if (after?.ambiguous || after?.elementId!==id ||
      (task.action==='remove' ? after.annotations.length!==0 : classAnnotationIdentity(after.annotations[0])!==identity))
    throw new Error('The legacy SameAs annotation write could not be verified');
  const rows = fresh._compartmentIndex[id].all.filter(row=>['AnnotationType','ValueLanguage'].includes(row.name));
  registry.updatedLegacyAxiomRows ??= new Map();
  registry.updatedLegacyAxiomRows.set(id,rows);
  return result(task.action==='add'?'added':'removed');
}

async function synchronizeConfiguredAxiom(task, registry, context, settings, policy, prefixes,
    applied, removeRow, beforeWrite, result, visibility) {
  const {key, annotation, target, pairs, anonymousSubclass} = task.value;
  const replacing = task.action==='update';
  const blocked = reason => ({...result,status:'deferred',reason});
  if (!visibility(settings,key,anonymousSubclass) || policy.updateExistingElements===false ||
      ((task.action==='remove' || replacing) && policy.missingCompartmentRows!=='delete'))
    return {...result,status:'skipped',reason:'Import or sync parameters preserve the axiom Annotation'};
  const live = await readExistingDiagram({...context,axiomAnnotationsOnly:!anonymousSubclass});
  const owner = anonymousSubclass ? savedAnonymousSubclassAnnotationOwner(live,anonymousSubclass.key) :
    live._axiomAnnotationRows[JSON.stringify(key)];
  if (!owner && key[0]==='SubObjectPropertyOf')
    return blocked('The hierarchy annotation needs a GeneralizationProperty line between the two standalone ObjectProperty boxes');
  if (!owner || owner.ambiguous) return blocked('The axiom has no unique, exact graphical owner');
  const {elementId:id,root,type} = owner;
  const graphic = live._diagramElements[id];
  const endpointEvidence = anonymousSubclass ? {anonymousEndpoints:[graphic.startElement,graphic.endElement].map(id=>({
    id,elementTypeId:live._diagramElements[id].elementTypeId,
    rows:live._compartmentIndex[id].all.filter(row=>['Name','EquivalentClasses'].includes(row.name))
  }))} : {};
  // The active diagram publication scopes its query by project and version
  // but omits those fields from published element documents.
  const scopedOwner = await Elements.findOneAsync({_id:id,diagramId:context.diagramId});
  if (!scopedOwner || (scopedOwner.projectId != null && scopedOwner.projectId!==context.projectId) ||
      (scopedOwner.versionId != null && scopedOwner.versionId!==context.versionId))
    return blocked('The axiom owner is outside the active project version');
  if (scopedOwner.type!==graphic.type || scopedOwner.elementTypeId!==graphic.elementTypeId ||
      ['points','location','startElement','endElement'].some(field=>
        JSON.stringify(scopedOwner[field]??null)!==JSON.stringify(graphic[field]??null)))
    return blocked('The graphical axiom changed before writing');
  const original = registry.diagramElements[id];
  const pairsKey = edges=>JSON.stringify(asArray(edges).map(pair=>JSON.stringify(pair)).sort());
  if ((pairs && pairsKey(pairs)!==pairsKey(owner.pairs)) ||
      (target && (target.elementId!==id || target.type!==type || target.root!==root ||
        target.parentLineId!==owner.parentLineId)) ||
      (!target && (task.action!=='add' || !configuredAxiomWasAdded(applied,id,key,root))))
    return blocked('The axiom owner or relationship changed since planning');
  if (original && ['type','elementTypeId','points','location','startElement','endElement'].some(
      field=>JSON.stringify(original[field]??null)!==JSON.stringify(graphic[field]??null)))
    return blocked('The graphical axiom changed since the diagram was read');
  if (!activeBoxDeletionContext(context)) return blocked('The active diagram changed');
  const fields = type==='SameAsIndivids' ? [root,'AnnotationType','ValueLanguage'] : [root];
  const legacyChanges = registry.updatedLegacyAxiomRows?.get(id);
  const inserted = asArray(registry.insertedAxiomAnnotationRows.get(id));
  const baseline = fields.flatMap(name=>legacyChanges && name!==root
    ? legacyChanges.filter(row=>row.name===name) : registry.getCompartmentRows(id,name));
  const baselineById = new Map(baseline.map(row=>[row.compartmentId,row]));
  const insertedIds = new Set(inserted.map(row=>row.compartmentId));
  const expected = [...baseline.filter(row=>!insertedIds.has(row.compartmentId)),
    ...inserted.filter(row=>row.name===root)].filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId));
  const current = live._compartmentIndex[id].all.filter(row=>fields.includes(row.name));
  const waiting = new Map(inserted.filter(row=>row.name===root).map(row=>[row.compartmentId,row]));
  const publishedExpected = expected.flatMap(row=>{
    if (!waiting.has(row.compartmentId)) return [row];
    const visible = current.find(liveRow=>liveRow.compartmentId===row.compartmentId);
    if (!visible) return [];
    const old = baselineById.get(row.compartmentId);
    return [old && emptyConfiguredAxiomRow(old,root) && storedRowsMatch([old],[visible]) ? old : row];
  });
  if (!storedRowsMatch(publishedExpected,current)) return blocked('Axiom Annotation rows changed since the diagram was read');
  const compartment = await CompartmentTypes.findOneAsync({name:root,elementTypeId:graphic.elementTypeId});
  if (!compartment?._id || owner.legacy?.populated) {
    const legacyType = type==='SameAsIndivids' && await CompartmentTypes.findOneAsync({
      name:'ValueLanguage',elementTypeId:graphic.elementTypeId});
    const legacyPropertyType = legacyType && await CompartmentTypes.findOneAsync({
      name:'AnnotationType',elementTypeId:graphic.elementTypeId});
    if (!legacyPropertyType || current.some(row=>row.name===root))
      return blocked('This diagram type has no usable axiom Annotation compartment');
    const legacyRegistry = {
      wrappers:registry.wrappers, loadExistingElement:registry.loadExistingElement.bind(registry),
      getCompartmentRows:(_id,name)=>current.filter(row=>row.name===name)
    };
    const outcome = await writeLegacySameAs(task,owner,legacyRegistry,context,prefixes,beforeWrite);
    if (legacyRegistry.updatedLegacyAxiomRows) {
      registry.updatedLegacyAxiomRows ??= new Map();
      registry.updatedLegacyAxiomRows.set(id,legacyRegistry.updatedLegacyAxiomRows.get(id));
    }
    return {...result,...outcome};
  }
  const readRows = async () => (await Compartments.find({elementId:id,compartmentTypeId:compartment._id,
    diagramId:context.diagramId,projectId:context.projectId,versionId:context.versionId})
    .fetchAsync()).map(row=>storedRowSnapshot(row,root));
  const rows = await readRows();
  if (!activeBoxDeletionContext(context)) return blocked('The active diagram changed');
  if (!storedRowsMatch(current.filter(row=>row.name===root),rows))
    return blocked('Axiom Annotation rows changed before writing');
  const decode = row=>classAnnotationIdentity(readConfiguredAxiomRow(row,root,prefixes));
  const identity = classAnnotationIdentity(annotation);
  const matches = rows.filter(row=>decode(row)===identity);
  if (task.action==='add' || replacing) {
    if (matches.length===1 && !replacing) return {...result,status:'preserved',elementId:id};
    if (matches.length) return blocked('The requested Annotation is already present');
    let replaceId;
    if (replacing) {
      const previousIdentity = classAnnotationIdentity(task.oldValue?.annotation);
      const old = rows.filter(row=>decode(row)===previousIdentity);
      if (!anonymousSubclass || !previousIdentity || old.length!==1)
        return blocked('The Annotation to update is absent or duplicated');
      replaceId = old[0].compartmentId;
    }
    const wrapper = registry.wrappers.get(id) ?? await Create_OWLGrEd_Element(id);
    if (!wrapper?.addCompartmentSubCompartments2) return blocked('Could not open the Annotation row owner');
    beforeWrite();
    const receipt = await wrapper.addCompartmentSubCompartments2(root,
      serializeClassRowForOWLGrEd('annotations',annotation,prefixes),
      draft=>Meteor.callAsync('owlgred.sync.writeAxiomAnnotationRow',
        {...context,graphic,root,draft,...endpointEvidence,...(replaceId ? {replaceId} : {}),
          expected:expected.filter(row=>row.name===root)}));
    if (receipt?.status==='deferred') return blocked(receipt.reason);
    if (receipt?.status!=='written' || !receipt.row || receipt.row.elementId!==id ||
        receipt.row.compartmentTypeId!==compartment._id || decode(receipt.row)!==identity ||
        (replaceId && receipt.row._id!==replaceId))
      throw new Error('The server did not confirm the requested axiom Annotation value');
    const added = storedRowSnapshot(receipt.row,root);
    registry.insertedAxiomAnnotationRows.set(id,[...inserted.filter(row=>row.compartmentId!==added.compartmentId),added]);
  } else {
    if (matches.length!==1) return blocked('The axiom Annotation is absent or duplicated');
    const row = matches[0];
    beforeWrite();
    const removed = removeRow && removeRow!==removeCompartmentViaMeteor
      ? await removeRow(row.compartmentId,{elementId:id,compartmentTypeId:compartment._id,
        field:'associationAnnotation',expectedValue:annotation,expectedRow:row,nestedType:root,prefixes})
      : await deleteConfiguredAnnotationRow(context,graphic,row,endpointEvidence);
    if (removed===false) return blocked('The server could not verify the axiom Annotation removal');
    if (await Compartments.findOneAsync({_id:row.compartmentId}))
      throw new Error('The axiom Annotation row could not be removed');
    registry.deletedCompartmentIds.add(row.compartmentId);
  }
  return {...result,status:replacing?'updated':task.action==='add'?'added':'removed',elementId:id};
}

async function synchronizeAxiomAnnotation(task, registry, context, settings, policy, prefixes, applied, removeRow, beforeWrite) {
  const key = asArray(task.value?.key);
  const [ownerType,...members] = key;
  const annotation = task.value?.annotation;
  const result = {field:task.field,action:task.action,propertyIri:annotation?.p,annotationValue:annotation?.v,
    representation:ownerType,members};
  const blocked = reason => ({...result,status:'deferred',reason});
  const visibility = configuredAxiomVisibility[ownerType];
  if (visibility) {
    const scoped = context?.diagramId && activeBoxDeletionContext(context);
    const valid = annotation && graphAnnotationSupported(annotation) && !versionResourceProperties.has(annotation.p) &&
      (ownerType!=='AnonymousSubClassOf' || task.value.anonymousSubclass && task.value.target);
    if (!scoped || !valid) return blocked('The axiom Annotation or active diagram could not be verified');
    return synchronizeConfiguredAxiom(task,registry,context,settings,policy,prefixes,
      applied,removeRow,beforeWrite,result,visibility);
  }
  const spec = annotationGraphTypes[ownerType];
  if (!context?.diagramId || !activeBoxDeletionContext(context) || !spec || members.length<2 ||
      !graphAnnotationSupported(annotation) || versionResourceProperties.has(annotation.p))
    return blocked('The axiom Annotation or active diagram could not be verified');
  const [endpointType,relation] = spec;
  if (!(endpointType==='Class' ? classGraphVisible(relation,settings) : individualGraphVisible(relation,settings)) ||
      policy.updateExistingElements===false ||
      (task.action==='remove' && policy.missingCompartmentRows!=='delete'))
    return {...result,status:'skipped',reason:'Import or sync parameters preserve the axiom Annotation'};
  const keyParts = members.map(iri=>graphicalSemanticKey(endpointType,iri)).sort();
  const match = registry.findByKey(graphicalSemanticKey(ownerType,...keyParts));
  const additions = applied.filter(item=>item.status==='added' && item.field!=='axiomAnnotation' &&
    item.representation===ownerType &&
    Array.isArray(item.members) && JSON.stringify([...item.members].sort())===JSON.stringify(members));
  if (additions.length>1 || (additions.length && match.status!=='missing'))
    return blocked('Multiple graphical elements own this axiom');
  const inserted = additions[0];
  const id = inserted?.elementId ?? match.elementId;
  if ((!inserted && match.status!=='unique') || !id || registry.deletedLineIds.has(id) ||
      (inserted && task.action!=='add')) return blocked('The axiom has no unique, exact graphical owner');
  const expected = [...registry.getCompartmentRows(id,'Annotation'),
    ...asArray(registry.insertedAxiomAnnotationRows.get(id))]
    .filter(row=>!registry.deletedCompartmentIds.has(row.compartmentId));
  const live = await Elements.findOneAsync({_id:id,diagramId:context.diagramId});
  const type = live && await ElementTypes.findOneAsync({_id:live.elementTypeId,name:ownerType});
  if (!type || live.projectId!==context.projectId || live.versionId!==context.versionId)
    return blocked('The live axiom owner changed');
  const root = await CompartmentTypes.findOneAsync({name:'Annotation',elementTypeId:live.elementTypeId});
  if (!root?._id) return blocked('This diagram type has no axiom Annotation row');
  for (const iri of members) {
    const endpoint = registry.findByKey(graphicalSemanticKey(endpointType,iri));
    if (endpoint.status!=='unique') return blocked('An axiom endpoint is ambiguous');
    if (endpointType==='Class') await verifyClassBoxForGeneralization(endpoint,registry);
    else await verifyIndividualEndpointForGraph(endpoint,registry);
  }
  const ids = members.map(iri=>registry.findByKey(graphicalSemanticKey(endpointType,iri)).elementId).sort();
  if (live.type==='Line') {
    const [left,right] = ids;
    const peers = await Elements.find({diagramId:context.diagramId,elementTypeId:live.elementTypeId,
      $or:[{startElement:left,endElement:right},{startElement:right,endElement:left}]}).fetchAsync();
    if (JSON.stringify([live.startElement,live.endElement].sort())!==JSON.stringify(ids) ||
        peers.length!==1 || peers[0]._id!==id || (await classGraphConnectedIds(id)).length)
      return blocked('The axiom line endpoints or dependencies changed');
  } else {
    const connectors = await Elements.find({diagramId:context.diagramId,
      $or:[{startElement:id},{endElement:id}]}).fetchAsync();
    const endpoints = connectors.map(line=>line.startElement===id ? line.endElement : line.startElement).sort();
    if (live.type!=='Box' || JSON.stringify(endpoints)!==JSON.stringify(ids))
      return blocked('Axiom group membership changed');
    for (const connector of connectors) {
      const lineType = await ElementTypes.findOneAsync({_id:connector.elementTypeId,name:'Line'});
      if (!lineType || connector.type!=='Line' || (await classGraphConnectedIds(connector._id)).length)
        return blocked('Axiom group connectors changed');
    }
  }
  const readRows = async () => (await Compartments.find({elementId:id,compartmentTypeId:root._id}).fetchAsync())
    .map(row=>storedRowSnapshot(row,'Annotation'));
  const current = await readRows();
  if (!storedRowsMatch(expected,current) ||
      current.some(row=>!decodeClassRepeatedRow(row,'annotations',prefixes)))
    return blocked('Axiom Annotation rows changed or cannot be read');
  if (!activeBoxDeletionContext(context)) return blocked('The active diagram changed');
  const identity = classAnnotationIdentity(annotation);
  const matches = current.filter(row=>classAnnotationIdentity(decodeClassRepeatedRow(row,'annotations',prefixes))===identity);
  if (task.action==='add') {
    if (matches.length===1) return {...result,status:'preserved',reason:'The axiom Annotation already exists',elementId:id};
    if (matches.length) return blocked('Axiom Annotation rows are ambiguous');
    const wrapper = inserted ? await Create_OWLGrEd_Element(id) : await registry.loadExistingElement(id);
    if (!wrapper?.addCompartmentSubCompartments2) return blocked('Could not open the Annotation row owner');
    beforeWrite();
    await wrapper.addCompartmentSubCompartments2('Annotation',serializeClassRowForOWLGrEd('annotations',annotation,prefixes));
    const after = await readRows();
    const afterIds = new Set(current.map(row=>row.compartmentId));
    const newRows = after.filter(row=>!afterIds.has(row.compartmentId));
    if (newRows.length!==1 || !storedRowsMatch(current,after.filter(row=>afterIds.has(row.compartmentId))) ||
        classAnnotationIdentity(decodeClassRepeatedRow(newRows[0],'annotations',prefixes))!==identity)
      throw new Error('The exact inserted axiom Annotation row could not be verified');
    registry.insertedAxiomAnnotationRows.set(id,[...asArray(registry.insertedAxiomAnnotationRows.get(id)),newRows[0]]);
    return {...result,status:'added',elementId:id};
  }
  if (matches.length!==1) return blocked('Axiom Annotation row is missing or duplicated');
  const row = matches[0];
  beforeWrite();
  const deleted = await removeRow(row.compartmentId,{elementId:id,compartmentTypeId:root._id,
    field:'annotations',expectedValue:annotation,prefixes});
  if (deleted===false || await Compartments.findOneAsync({_id:row.compartmentId}))
    throw new Error('The axiom Annotation row could not be removed');
  registry.deletedCompartmentIds.add(row.compartmentId);
  return {...result,status:'removed',elementId:id};
}

const NAMESPACE_DECLARATIONS = 'Namespaces declarations';
const NAMESPACE_DEFAULT = 'Dafault Namespace';

function storedRowSnapshot(row, name) {
  return {
    elementId: row.elementId, compartmentId: row._id, compartmentTypeId: row.compartmentTypeId, name,
    index: row.index ?? null, input: row.input ?? null, value: row.value ?? null,
    style: row.style ?? null, styleId: row.styleId ?? null, subCompartments: row.subCompartments ?? null
  };
}

function storedRowsMatch(expected, actual) {
  const current = new Map(actual.map(row => [row.compartmentId, row]));
  return expected.length === actual.length && expected.every(row => {
    const live = current.get(row.compartmentId);
    return live && ['name', 'compartmentTypeId', 'index', 'input', 'value', 'style', 'styleId', 'subCompartments']
      .every(field => JSON.stringify(live[field] ?? null) === JSON.stringify(row[field] ?? null));
  });
}

async function appendSyncNamespaces(task, registry, context, policy, prefixes, added, applied, deferred, beforeWrite) {
  const report = (reason, prefix) => deferred.push({kind: 'namespaces', prefix, elementId: task.target.elementId, reason});
  if (asArray(task.changes.remove).length || Object.keys(asObject(task.changes.set)).length)
    report('Namespace removal and mapping replacement require a separate verification step');
  const additions = Object.entries(asObject(task.changes.add));
  if (!additions.length) return;
  if (task.target.status === 'ambiguous') throw new Error('The diagram has multiple Namespaces owners');
  if (task.state !== 'namespace-add-supported' || !context?.diagramId ||
      !['merge', 'replace'].includes(policy.namespacePolicy) || !policy.updateExistingElements) {
    report('Namespace insertion needs a unique existing Namespaces box and an enabled sync policy');
    return;
  }
  if (!activeBoxDeletionContext(context)) throw new Error('The active diagram, project or version changed');
  const id = task.target.elementId;
  const graphic = registry.diagramElements[id];
  if (!graphic?.elementTypeId || graphic.elementTypeName !== 'Namespaces' ||
      typeof Elements?.find !== 'function' || typeof CompartmentTypes?.findOneAsync !== 'function' ||
      typeof Compartments?.find !== 'function') {
    report('Namespace insertion requires live element and compartment queries');
    return;
  }
  const [declarationType, defaultType] = await Promise.all(
    [NAMESPACE_DECLARATIONS, NAMESPACE_DEFAULT].map(name =>
      CompartmentTypes.findOneAsync({name, elementTypeId: graphic.elementTypeId})));
  if (!declarationType?._id || !defaultType?._id) {
    report('The Namespaces compartment definitions could not be verified');
    return;
  }
  const readRows = async () => {
    const owners = await Elements.find({diagramId: context.diagramId, elementTypeId: graphic.elementTypeId}).fetchAsync();
    if (owners.length !== 1 || owners[0]._id !== id || owners[0].type !== 'Box' ||
        !activeBoxDeletionContext(context)) throw new Error('The live Namespaces box or diagram changed');
    const rows = await Compartments.find({diagramId: context.diagramId}).fetchAsync();
    const bindings = rows.filter(row => row.elementId === id &&
      [declarationType._id, defaultType._id].includes(row.compartmentTypeId)).map(row =>
      storedRowSnapshot(row, row.compartmentTypeId === declarationType._id ? NAMESPACE_DECLARATIONS : NAMESPACE_DEFAULT));
    return {bindings, content: rows.filter(row => row.elementId !== id)};
  };
  const before = [...registry.getCompartmentRows(id, NAMESPACE_DECLARATIONS),
    ...registry.getCompartmentRows(id, NAMESPACE_DEFAULT)];
  let live = await readRows();
  if (!storedRowsMatch(before, live.bindings))
    throw new Error('Namespace bindings changed since the diagram was read');
  const existing = new Set();
  for (const row of live.bindings.filter(row => row.name === NAMESPACE_DECLARATIONS)) {
    const prefix = graphicalRowInput(row, NAMESPACE_DECLARATIONS, 'Prefix');
    if (typeof prefix !== 'string' || !prefix || existing.has(prefix) ||
        !graphicalRowInput(row, NAMESPACE_DECLARATIONS, 'Namespace'))
      throw new Error('Stored namespace bindings are ambiguous');
    existing.add(prefix);
  }
  if (live.bindings.filter(row => row.name === NAMESPACE_DEFAULT).length > 1)
    throw new Error('Stored default namespace is ambiguous');
  const wrapper = await registry.loadExistingElement(id);
  if (typeof wrapper?.addCompartmentSubCompartments2 !== 'function') {
    report('The existing Namespaces box cannot insert a declaration');
    return;
  }
  for (const [prefix, iri] of additions) {
    if (!/^[A-Za-z_][\w.-]*$/.test(prefix) || ['__proto__', 'constructor', 'prototype'].includes(prefix) ||
        typeof iri !== 'string' || !/^[A-Za-z][A-Za-z0-9+.-]*:[^\s<>]+$/.test(iri) ||
        own(DEFAULT_PREFIXES, prefix) || own(prefixes, prefix) || existing.has(prefix)) {
      report('The prefix or namespace IRI is already bound or unsafe to add', prefix);
      continue;
    }
    const escapedPrefix = prefix.replaceAll('.', '\\.');
    const prefixPattern = new RegExp(`(?:^|[^\\w.:-])${escapedPrefix}:`);
    const usesPrefix = value => typeof value === 'string' ? prefixPattern.test(value) :
      value != null && typeof value === 'object' && Object.values(value).some(usesPrefix);
    if (live.content.some(row => [row.input, row.value, row.subCompartments].some(usesPrefix))) {
      report('An unresolved use of this prefix already exists in the diagram', prefix);
      continue;
    }
    if (!activeBoxDeletionContext(context)) throw new Error('The active diagram, project or version changed');
    const knownIds = new Set(live.bindings.map(row => row.compartmentId));
    beforeWrite();
    await wrapper.addCompartmentSubCompartments2(NAMESPACE_DECLARATIONS, [
      {name: 'Prefix', value: prefix}, {name: 'Namespace', value: iri}
    ]);
    live = await readRows();
    const rows = live.bindings.filter(row => !knownIds.has(row.compartmentId));
    if (!storedRowsMatch([...before, ...added],
      live.bindings.filter(row => knownIds.has(row.compartmentId))) || rows.length !== 1 ||
        rows[0].name !== NAMESPACE_DECLARATIONS ||
        graphicalRowInput(rows[0], NAMESPACE_DECLARATIONS, 'Prefix') !== prefix ||
        graphicalRowInput(rows[0], NAMESPACE_DECLARATIONS, 'Namespace') !== iri)
      throw new Error(`Prefix ${prefix} was not confirmed with its approved namespace`);
    prefixes[prefix] = iri;
    existing.add(prefix);
    added.push(rows[0]);
    applied.push({kind: 'namespaces', action: 'add', prefix, iri, elementId: id,
      compartmentId: rows[0].compartmentId});
  }
}

async function removeSyncBox(task, removedIds, prefixes, addedNamespaceRows, beforeWrite) {
  const unit = task.boxDeletion;
  const elementId = unit.box.graphic.elementId;
  const base = {iri: task.iri, elementId, action: 'delete', representation: unit.box.graphic.elementTypeName,
    propertyReview:unit.propertyReview,boxReview:unit.boxReview};
  if (task.state !== 'box-deletion-supported')
    return {...base, status: 'deferred', reason: 'The box or a dependency is disabled by the current policies or import settings'};
  if (!activeBoxDeletionContext(unit.context))
    return {...base, status: 'deferred', reason: 'The active diagram, project or version changed'};
  const links = unit.links.filter(link => !removedIds.has(link.graphic.elementId));
  const graphics = [...links, unit.box].map(snapshot => snapshot.graphic);
  const classNameReplacements = asArray(unit.classNameReplacements).map(replacement => ({
    ...replacement, input: graphicalNameFromIri(replacement.replacementIri, prefixes)
  }));
  if (classNameReplacements.some(replacement => !replacement.input ||
      resolveGraphicalName(replacement.input, prefixes) !== replacement.replacementIri))
    return {...base, status: 'deferred', reason: 'A replacement ClassName cannot be displayed unambiguously'};
  beforeWrite();
  // Preserve Meteor's error when an earlier dependency has already been removed.
  const {diagramId, projectId, versionId} = unit.context;
  const result = await Meteor.callAsync('owlgred.sync.deleteReviewedBox', {
    elements: graphics.map(graphic => graphic.elementId),
    elementNames: graphics.map(graphic => graphic.elementTypeName),
    diagramId,
    projectId,
    versionId,
    syncBoxDeletion: {...unit, links, classNameReplacements, prefixes,
      namespaces: unit.namespaces.map(snapshot => ({...snapshot, rows: [...snapshot.rows,
        ...addedNamespaceRows.filter(row => row.elementId === snapshot.graphic.elementId)]}))}
  });
  if (result?.status === 'deferred') return {...base, ...result};
  if (result?.status !== 'removed' ||
      JSON.stringify(result.elementIds) !== JSON.stringify(graphics.map(graphic => graphic.elementId)))
    throw new Error('Server did not confirm the exact box deletion. Read the current diagram again.');
  result.elementIds.forEach(id => removedIds.add(id));
  return {...base, status: 'removed', lineElementIds: links.map(link => link.graphic.elementId),
    compartmentIds: unit.box.rows.map(row => row.compartmentId)};
}

export async function visualizeOntologySync(deltaOntology, importSettings = {}, options = {}) {
  const plan = buildSyncRenderPlan(deltaOntology, importSettings);
  if (options?.execute !== true) return plan;
  if (executionAttempted.has(deltaOntology)) {
    const error = new Error('This reviewed delta already attempted graphical writes. ' +
      'Read the current diagram and run synchronization again before retrying.');
    error.code = 'SYNC_RENDER_ALREADY_ATTEMPTED';
    throw error;
  }

  const registry = new SyncGraphRegistry(deltaOntology._graphics);
  registry.editor = options.layout?.editor;
  const placed = [], applied = [], skipped = [], deferred = [], failures = [];
  const warnings = [...plan.warnings];
  const showClasses = (importSettings.showClasses ?? true) === true;
  const processedAttributePatches = new Set();
  const processedAssociationRelationGroups = new Set();
  const processedAssociationAnnotationGroups = new Set();
  const processedAssociationChainGroups = new Set();
  const processedClassKeyGroups = new Set();
  const processedClassGraphRelations = new Set();
  const processedIndividualGraphRelations = new Set();
  const reconciledIndividualGraphRelations = new Set();
  const mixedIndividualRelationRemovals = new Set();
  const instanceOfOwnersWithFailedRemovals = new Set();
  const lastExistingTypeTask=new Map();
  for (const task of plan.tasks) {
    if (isInstanceOfTask(task) && task.kind==='field') lastExistingTypeTask.set(task.iri,task);
  }
  const instanceOfOwnersWithFailedAdditions = new Set();
  const linkObjectOwnersWithFailedAdditions = new Set();
  const handledStandaloneAssertionTasks = new Map();
  const processedNamedBoxFields = new Set();
  const processedObjectListClasses = new Set();
  const validatedIndividualTextBoxes = new Set();
  const forkGroups = forkGroupOperations(plan.tasks);
  const processedForkPasses = new Set();
  const prefixes = {...asObject(deltaOntology.prefixes)};
  const syncParameters = asObject(asObject(deltaOntology._sync).syncParameters);
  const incomingPrefixes = deltaOntology._sync.incomingPrefixes;
  const expressionSafe = expression => expressionNamespacesCompatible(expression, incomingPrefixes, prefixes);
  const unsafeExpressionTask = task => {
    if (task.field === 'datatypeDefinition' && task.action === 'set')
      return !task.value?.canonicalDefinition && !expressionSafe(task.value?.definitionExpression);
    if (task.kind === 'entity' && task.bucket === 'dataTypes' && task.action === 'add')
      return !task.entity?.canonicalDefinition && !expressionSafe(task.entity?.definitionExpression);
    return isClassAttributeTask(task) &&
      (task.action === 'add' || (task.action === 'set' && asArray(task.value?.changedFields).includes('type'))) &&
      !task.value?.property?.canonicalRangeExpression && !expressionSafe(task.value?.property?.rangeExpression);
  };
  registry.axiomRemoval = {policy:syncParameters,settings:importSettings,prefixes,
    context:deltaOntology._sync.namespaceContext};
  const placementPolicy = syncParameters.newElementPlacement ?? 'near';
  const inverseOptions={
    importSettings,
    mergeInverse:(importSettings.showObjectPropertiesMergeInverse ?? true)===true,
    updateExistingElements:(syncParameters.updateExistingElements ?? true)===true,
    missingRelationships:syncParameters.missingRelationships,
    missingCompartmentRows:syncParameters.missingCompartmentRows,
    approvedAppearanceIds:new Set(plan.tasks.filter(t=>isAssociationNameTask(t) && t.action==='add')
      .map(t=>associationOccurrenceId(t.value))),
    removedAppearanceIds:new Set(plan.tasks.filter(t=>isAssociationNameTask(t) && t.action==='remove')
      .map(t=>associationOccurrenceId(t.value)))
  };
  const expressionGroups = new Map();
  for (const task of plan.tasks.filter(t=>t.kind==='class-expression-row')) {
    const key = JSON.stringify([task.iri,task.field]);
    if (!expressionGroups.has(key)) expressionGroups.set(key,[]);
    expressionGroups.get(key).push(task);
  }
  const failedTextualRestrictions = new Set();
  let aborted = false;
  const removedBoxDependencyIds = new Set();
  const addedNamespaceRows = [];
  const executionContext = plan.tasks.find(task => task.boxDeletion)?.boxDeletion.context ||
    deltaOntology._sync.namespaceContext;

  for (const task of plan.tasks) {
    if (executionContext && !activeBoxDeletionContext(executionContext)) {
      deferred.push({iri: task.iri, phase: task.phase, reason: 'The active diagram, project or version changed'});
      aborted = true;
      break;
    }
    if (task.kind==='reviewed-annotation') {
      try {
        const outcome = await executeReviewedAnnotation(task,registry,executionContext,importSettings,syncParameters,
          prefixes,addedNamespaceRows,options.layout?.editor,placed,applied,
          options.removeCompartment ?? removeCompartmentViaMeteor,()=>executionAttempted.add(deltaOntology),removedBoxDependencyIds);
        if (outcome.status==='deferred') deferred.push(outcome);
        else if (['skipped','preserved'].includes(outcome.status)) skipped.push(outcome);
        else applied.push(outcome);
      } catch (error) {
        failures.push({field:task.field,iri:task.iri,annotationReview:task.annotationReview,error:error.message});
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind==='reviewed-individual-fact') {
      try {
        const outcomes = await executeReviewedIndividualFact(task,registry,executionContext,importSettings,
          syncParameters,prefixes,addedNamespaceRows,()=>executionAttempted.add(deltaOntology));
        for (const item of outcomes) (item.status==='deferred'?deferred:applied).push(item);
      } catch (error) {
        failures.push(...task.value.map(item=>({field:item.field,iri:item.iri,factReview:item.factReview,error:error.message})));
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind==='reviewed-property') {
      try {
        const outcomes = await executeReviewedProperty({...task,kind:task.reviewedKind},registry,executionContext,
          importSettings,syncParameters,prefixes,addedNamespaceRows,()=>executionAttempted.add(deltaOntology),
          options.removeCompartment ?? removeCompartmentViaMeteor);
        for (const item of outcomes) {
          if (item.status==='deferred') deferred.push(item);
          else if (['skipped','preserved'].includes(item.status)) skipped.push(item);
          else applied.push(item);
        }
      } catch (error) {
        failures.push({field:task.field,iri:task.iri,propertyReview:task.propertyReview,error:error.message});
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind==='existing-property') {
      try {
        const beforeWrite = () => executionAttempted.add(deltaOntology);
        if (!await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
          deferred.push({field:task.field,iri:task.iri,reason:'Namespace bindings changed since the diagram was read'});
          continue;
        }
        const context = deltaOntology._sync.namespaceContext;
        const outcomes = task.field==='standaloneProperty'
          ? await updateStandaloneProperty(task,registry,context,importSettings,syncParameters,prefixes,
            beforeWrite,options.removeCompartment ?? removeCompartmentViaMeteor)
          : await migratePropertyRepresentation(task,registry,context,importSettings,syncParameters,
            prefixes,beforeWrite);
        for (const item of outcomes) {
          if (item.status==='deferred') deferred.push(item);
          else if (['skipped','preserved'].includes(item.status)) skipped.push(item);
          else applied.push(item);
        }
      } catch (error) {
        failures.push({field:task.field,iri:task.iri,error:error.message});
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind === 'annotation-sync') {
      const beforeWrite = () => executionAttempted.add(deltaOntology);
      try {
        if (!await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
          deferred.push({field:task.field,action:task.action,
            reason:'The namespace bindings changed since the diagram was read'});
          continue;
        }
        const outcome = task.field==='connectedAnnotation'
          ? await synchronizeConnectedAnnotation(task,registry,deltaOntology._sync.namespaceContext,
            importSettings,syncParameters,prefixes,options.layout?.editor,placed,beforeWrite)
          : task.field === 'ontologyAnnotation'
          ? await synchronizeOntologyAnnotation(task,registry,deltaOntology._sync.namespaceContext,
            importSettings,syncParameters,prefixes,placed,beforeWrite)
          : await synchronizeAxiomAnnotation(task,registry,deltaOntology._sync.namespaceContext,
            importSettings,syncParameters,prefixes,applied,options.removeCompartment ?? removeCompartmentViaMeteor,
            beforeWrite);
        if (outcome.status==='deferred') deferred.push(outcome);
        else if (['skipped','preserved'].includes(outcome.status)) skipped.push(outcome);
        else applied.push(outcome);
      } catch (error) {
        failures.push({field:task.field,action:task.action,error:error.message,
          ...(task.field==='connectedAnnotation' ? {bucket:task.bucket,iri:task.iri,
            propertyIri:task.value?.p,annotationValue:task.value?.annotation?.value} : {}),
          ...(task.field==='axiomAnnotation' ? {members:task.value?.key?.slice(1),
            propertyIri:task.value?.annotation?.p,annotationValue:task.value?.annotation?.v} : {})});
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind === 'namespaces') {
      try {
        await appendSyncNamespaces(task, registry, deltaOntology._sync.namespaceContext, syncParameters,
          prefixes, addedNamespaceRows, applied, deferred, () => executionAttempted.add(deltaOntology));
      } catch (error) {
        failures.push({kind: 'namespaces', elementId: task.target.elementId, error: error.message});
        warnings.push(`Namespace sync halted before dependent writes: ${error.message}`);
        aborted = true;
        break;
      }
      continue;
    }
    if (['verified-direct-line','reviewed-class-name','reviewed-class-axiom'].includes(task.kind)) {
      try {
        const edit = task.kind==='reviewed-class-name' ? writeReviewedClassName :
          task.kind==='reviewed-class-axiom' ? removeReviewedClassAxiom : synchronizeVerifiedDirectLine;
        const outcome = await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)
          ? await edit(task,registry,executionContext,importSettings,syncParameters,
            ()=>executionAttempted.add(deltaOntology),prefixes)
          : {status:'deferred',field:task.field,iri:task.iri,expression:task.value?.definition,
            reason:'The namespace bindings changed since the diagram was read'};
        if (outcome.status==='deferred') deferred.push(outcome);
        else if (['skipped','preserved'].includes(outcome.status)) skipped.push(outcome);
        else applied.push(outcome);
      } catch (error) {
        failures.push({field:task.field,iri:task.iri,expression:task.value?.definition,error:error.message});
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind==='fork-definition') {
      try {
        const outcome = !task.reviewed || await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)
          ? await synchronizeForkDefinition(task,registry,executionContext,
            importSettings,syncParameters,prefixes,placed,()=>executionAttempted.add(deltaOntology))
          : {status:'deferred',field:task.field,iri:task.iri,forkReview:task.forkReview,
            reason:'The namespace bindings changed since the diagram was read'};
        if (outcome.status==='deferred') deferred.push(outcome);
        else applied.push(outcome);
      } catch (error) {
        failures.push({field:task.field,iri:task.iri,error:error.message});
        aborted=true;
        break;
      }
      continue;
    }
    if (task.kind==='reviewed-property-group') {
      try {
        const outcome = await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)
          ? await removeReviewedPropertyGroup(task,registry,executionContext,importSettings,syncParameters,prefixes,
            ()=>executionAttempted.add(deltaOntology))
          : {status:'deferred',field:'propertyGroup',members:task.groupReview.members,reason:'The namespace bindings changed'};
        (outcome.status==='removed'?applied:deferred).push(outcome);
      } catch (error) {
        failures.push({field:'propertyGroup',members:task.groupReview.members,error:error.message});
        aborted = true;
        break;
      }
      continue;
    }
    if (isNamedGroupTask(task)) {
      try {
        const outcome = !task.reviewedGroup || await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)
          ? await synchronizeNamedGroup(task,registry,executionContext,
            importSettings,syncParameters,prefixes,placed,()=>executionAttempted.add(deltaOntology))
          : {status:'deferred',field:task.field,members:task.value,reason:'The namespace bindings changed'};
        if (outcome.status==='deferred') deferred.push(outcome);
        else if (outcome.status==='skipped') skipped.push(outcome);
        else applied.push(outcome);
      } catch (error) {
        failures.push({field:task.field,action:task.action,members:task.value,error:error.message});
        aborted = true;
        break;
      }
      continue;
    }
    if (task.kind==='class-expression-row') {
      const key = JSON.stringify([task.iri,task.field]);
      const group = expressionGroups.get(key);
      if (!group) continue;
      expressionGroups.delete(key);
      try {
        const result = await applyClassExpressionRows(group,registry,importSettings,syncParameters,
          prefixes,addedNamespaceRows,()=>executionAttempted.add(deltaOntology),
          options.removeCompartment ?? removeCompartmentViaMeteor);
        applied.push(...result.applied);
        skipped.push(...result.skipped);
        deferred.push(...result.deferred);
        for (const failed of result.additionFailures) {
          if (failed.field==='superClassExpressions' && failed.value.restrictionPropertyIri)
            failedTextualRestrictions.add(JSON.stringify([failed.iri,failed.value.restrictionPropertyIri]));
        }
      } catch (error) {
        failures.push({iri:task.iri,field:task.field,error:error.message});
        warnings.push(`Graphical sync halted for ${task.iri}: ${error.message}`);
        aborted = true;
        break;
      }
      continue;
    }
    if (task.boxDeletion) {
      try {
        const outcome = await removeSyncBox(task, removedBoxDependencyIds, prefixes, addedNamespaceRows,
          () => executionAttempted.add(deltaOntology));
        if (outcome.status === 'removed') applied.push(outcome);
        else deferred.push(outcome);
      } catch (error) {
        failures.push({iri: task.iri, elementId: task.target?.elementId, error: error.message});
        warnings.push(`Graphical sync halted for ${task.iri}: ${error.message}`);
        aborted = true;
        break;
      }
      continue;
    }
    const writesDatatypeRange = task.entity?.canonicalDefinition || task.value?.canonicalDefinition ||
      (isClassAttributeTask(task) && (task.action==='add' || task.value?.changedFields?.includes('type')) &&
        task.value?.property?.canonicalRangeExpression);
    if (writesDatatypeRange && !await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
      deferred.push({iri:task.iri,field:task.field,reason:'The live namespace bindings changed after the diagram read'});
      continue;
    }
    if (unsafeExpressionTask(task)) {
      deferred.push({kind: task.kind, bucket: task.bucket, field: task.field, iri: task.iri,
        reason: 'An expression depends on a namespace spelling that cannot be preserved'});
      continue;
    }
    if (!isAssociationNameTask(task) && !isAssociationMultiplicityTask(task) &&
        !isAssociationCharacteristicTask(task) && !isAssociationPropertyRelationTask(task) &&
        !isAssociationAnnotationTask(task) && !isAssociationPropertyChainTask(task) &&
        !isRestrictionLineTask(task) && !isClassGraphTask(task) &&
        !isIndividualGraphTask(task) && !isInstanceOfTask(task) &&
        !isLinkObjectTask(task) &&
        !isObjectListTask(task) &&
        !isNamedBoxTask(task) && !isIndividualBoxTask(task) && !isIndividualClassNameTask(task) &&
        !isIndividualTextRelationTask(task) &&
        !isClassAddTask(task) && !isClassRowTask(task) &&
        !isClassAttributeTask(task) && !isClassAttributeItemTask(task) &&
        !isTextSuperClassTask(task) && !isNewClassSuperclassTask(task)) {
      deferred.push({phase:task.phase,kind:task.kind,bucket:task.bucket,
        iri:task.iri,action:task.action,field:task.field,
        reason:'Graphical write handler not implemented yet.'});
      continue;
    }
    if ((isAssociationNameTask(task) || isAssociationMultiplicityTask(task) ||
         isAssociationCharacteristicTask(task) || isAssociationPropertyRelationTask(task) ||
         isAssociationAnnotationTask(task) ||
         (isAssociationPropertyChainTask(task) && task.value.ownerRole!=='ObjectProperty')) &&
        !associationsVisible(importSettings)) {
      skipped.push({field:'associationLinks',action:task.action,appearance:task.value,
        reason:'Import settings disable ObjectProperties as graphical Associations.'});
      continue;
    }
    if (isBuiltInDatatypeBoxAddition(task)) {
      skipped.push({bucket:task.bucket,iri:task.iri,reason:'Built-in datatypes are displayed where they are used.'});
      continue;
    }
    const definition = task.entity?.canonicalDefinition ?? task.value?.canonicalDefinition;
    if (isNamedBoxTask(task) && task.bucket==='dataTypes' && importSettings.showAsClassifiers===true &&
        importSettings.showAsClassifiersDataTypes===true && typeof definition==='string' &&
        /^\(\{\s*"(?:\\.|[^"\\])*"(?:\s*,\s*"(?:\\.|[^"\\])*")*\s*\}\)$/u.test(definition)) {
      deferred.push({field:'datatypeDefinition',iri:task.iri,
        reason:'Import settings select a datatype Classifier, whose Values are not synchronized'});
      continue;
    }
    if (isNamedBoxTask(task) && !namedBoxVisible(task.bucket,importSettings)) {
      skipped.push({bucket:task.bucket,iri:task.iri,field:task.field,
        reason:`Import settings disable ${NAMED_BOX_TYPES[task.bucket]} boxes.`});
      continue;
    }
    if (isObjectListTask(task) && !objectListVisible(importSettings)) {
      skipped.push({field:'objectListRow',iri:task.iri,action:task.action,
        reason:'ObjectList mode is disabled by import parameters.'});
      continue;
    }
    if (objectListVisible(importSettings) && (isIndividualBoxTask(task) || isIndividualClassNameTask(task))) {
      skipped.push({bucket:'individuals',iri:task.iri,field:task.field,
        reason:'Individual Object boxes are disabled in ObjectList mode; rows have independent synchronization.'});
      continue;
    }
    if (isIndividualBoxTask(task) && !individualBoxesVisible(importSettings)) {
      skipped.push({bucket:'individuals',iri:task.iri,field:task.field,
        reason:'Import settings disable named individual Object boxes.'});
      continue;
    }
    if (!showClasses && !isNamedBoxTask(task) && !isIndividualBoxTask(task) && !isIndividualClassNameTask(task) &&
        !isObjectListTask(task) && !isIndividualTextRelationTask(task) &&
        !isLinkObjectTask(task)) {
      skipped.push({iri:task.iri,reason:'importSettings.showClasses is disabled.'});
      continue;
    }
    if (isTextSuperClassTask(task) && !textSuperClassesVisible(importSettings) &&
        !graphicalSuperClassesVisible(importSettings)) {
      skipped.push({iri:task.iri,field:'superClasses',action:task.action,
        reason:'Import settings disable both textual and graphical superclass display.'});
      continue;
    }
    if (isClassRowTask(task) && !classRowVisible(task.field,importSettings)) {
      skipped.push({iri:task.iri,field:task.field,
        reason:`Import display setting for ${task.field} is disabled.`});
      continue;
    }
    if ((isClassAttributeTask(task) || isClassAttributeItemTask(task)) &&
        !classAttributeVisible(importSettings,task.value?.kind)) {
      skipped.push(skippedClassAttribute(task.iri,task.action,task.field,task.value,importSettings));
      continue;
    }
    if ((isClassRowTask(task) || isClassAttributeTask(task) ||
         isClassAttributeItemTask(task) || isTextSuperClassTask(task)) &&
        task.target?.status !== 'unique') {
      deferred.push({iri:task.iri,field:task.field,action:task.action,
        reason:`Unsafe graphical target: ${task.target?.status || 'missing'}`});
      continue;
    }

    try {
      // Existing standalone assertion boxes own their exact OWL facts. New
      // boxes are never created: unowned changes use pre-existing routes.
      if(isStandaloneAssertionTask(task)) {
        const outcome=await synchronizeStandaloneAssertionTask(task,plan.tasks,registry,
          prefixes,importSettings,syncParameters,handledStandaloneAssertionTasks,
          ()=>executionAttempted.add(deltaOntology),options.deleteStandaloneAssertionElements);
        if(outcome) {
          if(['submitted','removed','added','updated'].includes(outcome.status))applied.push(outcome);
          else if(['preserved','skipped'].includes(outcome.status))skipped.push(outcome);
          else deferred.push(outcome);
          continue;
        }
      }
      // Reconcile BOTH symmetric graphical relation types before processing
      // their textual rows. This avoids false stale-compartment warnings when
      // both graphical and textual representation are requested.
      if (isIndividualGraphTask(task) && !processedIndividualGraphRelations.size) {
        for (const field of Object.keys(INDIVIDUAL_GRAPH_RELATIONS)) {
          processedIndividualGraphRelations.add(field);
          const candidates=plan.tasks.filter(t=>isIndividualGraphTask(t) && t.field===field);
          const graphVisible=individualGraphVisible(field,importSettings);
          const textVisible=individualTextRelationVisible(field,importSettings);
          const verifyTextRemoval=syncParameters.missingCompartmentRows==='delete' &&
            syncParameters.missingRelationships==='delete' && syncParameters.updateExistingElements!==false;
          const operations=[];
          for (const candidate of candidates) {
            if (candidate.action==='remove' && (graphVisible || textVisible)) {
              const {ends,matches,reason}=individualTextRelationSnapshot(candidate,registry,prefixes);
              if (matches?.length) {
                const ownership=individualPairGraphOwnership(registry,field,ends);
                if (ownership==='missing') continue;
                // In a mixed binary pair the display radio buttons govern
                // creation. An approved removal can clean up both saved
                // representations, even if one mode is currently hidden.
                const mixed=verifyTextRemoval && (ownership==='line' ||
                  (ownership==='group' && graphVisible && textVisible));
                if (mixed) {
                  const issue=await verifyIndividualTextRelationOwners(
                    ends,registry,INDIVIDUAL_TEXT_RELATIONS[field].row,prefixes,validatedIndividualTextBoxes);
                  if (issue) {
                    deferred.push({field,members:candidate.value,reason:issue});
                    continue;
                  }
                  mixedIndividualRelationRemovals.add(candidate);
                }
              } else if (reason && verifyTextRemoval && graphVisible) {
                deferred.push({field,members:candidate.value,reason});
                continue;
              }
            }
            if (graphVisible || mixedIndividualRelationRemovals.has(candidate)) operations.push(candidate);
          }
          if (!operations.length) continue;
          const spec=INDIVIDUAL_GRAPH_RELATIONS[field];
          const settings=graphVisible ? importSettings : {...importSettings,[spec.graph]:true,[spec.grouping]:false};
          const outcomes=await reconcileIndividualRelationGraphics(field,operations,registry,
            settings,syncParameters,options,()=>executionAttempted.add(deltaOntology));
          if (outcomes.every(outcome=>!['deferred','skipped'].includes(outcome.status)))
            reconciledIndividualGraphRelations.add(field);
          for(const outcome of outcomes) {
            if(['added','updated','removed'].includes(outcome.status))applied.push(outcome);
            else if(['preserved','skipped'].includes(outcome.status))skipped.push(outcome);
            else deferred.push(outcome);
          }
        }
      }
      // A LinkObject line carries Property (start -> end) and optionally
      // InvProperty (end -> start). Deletions must protect an occupied other end.
      if (isLinkObjectTask(task)) {
        const fact=task.value;
        if (!linkObjectFactVisible(fact,importSettings)) {
          skipped.push({field:'objFacts',iri:task.iri,action:task.action,
            reason:'Object-property assertion is hidden by import settings'});
        } else if (task.action==='remove' && linkObjectOwnersWithFailedAdditions.has(task.iri)) {
          deferred.push({field:'objFacts',iri:task.iri,action:'remove',
            reason:'A replacement LinkObject was not created; preserving the old assertion'});
        } else if (task.kind==='field' && syncParameters.updateExistingElements===false) {
          skipped.push({field:'objFacts',iri:task.iri,action:task.action,
            reason:'updateExistingElements=false'});
        } else if (task.action==='add' && syncParameters.addNewElements===false &&
            !findLinkObjectFact(registry,task.iri,fact,prefixes).vacant) {
          linkObjectOwnersWithFailedAdditions.add(task.iri);
          skipped.push({field:'objFacts',iri:task.iri,action:'add',
            reason:'addNewElements=false: cannot create a new LinkObject line'});
        } else if (task.action==='remove' && (syncParameters.missingRelationships!=='delete' ||
            syncParameters.missingCompartmentRows!=='delete')) {
          skipped.push({field:'objFacts',iri:task.iri,action:'remove',
            reason:'Both missingRelationships and missingCompartmentRows must be delete'});
        } else {
          const outcome=task.action==='add'
            ? await addLinkObjectFact(task.iri,fact,registry,prefixes,
                ()=>executionAttempted.add(deltaOntology),placementPolicy)
            : await removeLinkObjectFact(task.iri,fact,registry,prefixes,
                ()=>executionAttempted.add(deltaOntology),options.deleteLinkObjectLine);
          if (task.action==='add' && !['added','submitted','preserved'].includes(outcome.status))
            linkObjectOwnersWithFailedAdditions.add(task.iri);
          if (['added','submitted','removed'].includes(outcome.status))applied.push(outcome);
          else if (['preserved','skipped'].includes(outcome.status))skipped.push(outcome);
          else deferred.push(outcome);
        }
        continue;
      }
      if (isIndividualClassNameTask(task)) {
        if (!individualTextClassVisible(importSettings) || syncParameters.updateExistingElements === false) {
          skipped.push({field:task.field,iri:task.iri,reason:'Object.ClassName is hidden or locked by import settings'});
          continue;
        }
        if (task.action!=='add' && (syncParameters.missingRelationships!=='delete' ||
            syncParameters.missingCompartmentRows!=='delete')) {
          skipped.push({field:task.field,iri:task.iri,reason:'Replacing or removing the assertion requires both Delete settings'});
          continue;
        }
        const result = await editIndividualClassExpression(task,registry,prefixes,addedNamespaceRows,
          ()=>executionAttempted.add(deltaOntology));
        if (['added','updated','removed'].includes(result.status)) applied.push(result);
        else if (['preserved','skipped'].includes(result.status)) skipped.push(result);
        else deferred.push(result);
        continue;
      }
      // The same rdf:type change may own TWO independent representations:
      // Object.ClassName (text) and Object -> Class InstanceOf (line).
      // Apply the graphical operation, then continue with the textual writer
      // for existing Object field tasks when text is enabled.
      if (isInstanceOfTask(task)) {
        const graphical=instanceOfGraphicsVisible(importSettings);
        if(!graphical) {
          if(task.kind==='new-individual-instanceof')continue;
        } else if(task.action==='remove' && instanceOfOwnersWithFailedAdditions.has(task.iri)) {
          deferred.push({field:'types',iri:task.iri,action:'remove',
            reason:'A replacement InstanceOf could not be added; preserving the old line'});
        } else if(task.action==='add' && syncParameters.addNewElements===false) {
          instanceOfOwnersWithFailedAdditions.add(task.iri);
          skipped.push({field:'types',iri:task.iri,action:task.action,
            reason:'addNewElements=false: no InstanceOf lines may be created'});
        } else if(task.action==='add' && syncParameters.newElementPlacement==='none') {
          instanceOfOwnersWithFailedAdditions.add(task.iri);
          deferred.push({field:'types',iri:task.iri,action:task.action,
            reason:'newElementPlacement=none prevents new InstanceOf lines'});
        } else if(task.kind==='field' && syncParameters.updateExistingElements===false) {
          skipped.push({field:'types',iri:task.iri,action:task.action,
            reason:'updateExistingElements=false: existing Object class assertions are unchanged'});
        } else if(task.action==='remove' && syncParameters.missingRelationships!=='delete') {
          skipped.push({field:'types',iri:task.iri,action:task.action,
            reason:'missingRelationships must be delete to remove InstanceOf'});
        } else {
          let textIssue;
          if (task.action==='remove' && individualTextClassVisible(importSettings) &&
              syncParameters.missingCompartmentRows==='delete') {
            const owner=registry.findByKey(graphicalSemanticKey('Individual',task.iri));
            const rows=registry.getCompartmentRows(owner.elementId,'ClassName');
            if (rows.length>1 || rows.some(row=>
                resolveSuperclassIri(row.input ?? row.value,prefixes)===task.value)) {
              const verified=await verifyIndividualBox(registry,task.iri,prefixes,['ClassName']);
              if (verified.status!=='unique' || rows.length>1)
                textIssue=verified.reason ?? 'Ambiguous ClassName roots';
            }
          }
          const outcome=textIssue ? {status:'deferred',field:'types',reason:textIssue}
            : task.action==='add' ? await addInstanceOfLine(task.iri,task.value,registry,
                ()=>executionAttempted.add(deltaOntology))
            : await removeInstanceOfLine(task.iri,task.value,registry,
                ()=>executionAttempted.add(deltaOntology),options.deleteInstanceOfLine);
          if (task.action==='add' && !['added','preserved'].includes(outcome.status))
            instanceOfOwnersWithFailedAdditions.add(task.iri);
          if (task.action==='remove' && outcome.status==='deferred') {
            const id=registry.findByKey(graphicalSemanticKey('Individual',task.iri)).elementId;
            const cls=registry.findByKey(graphicalSemanticKey('Class',task.value));
            if (textIssue || individualConnectedGraphTypes(registry,id).some(line=>
                !cls.elementId || [line.startElement,line.endElement].includes(cls.elementId)))
              instanceOfOwnersWithFailedRemovals.add(JSON.stringify([task.iri,task.value]));
          }
          if(['added','removed'].includes(outcome.status))applied.push(outcome);
          else if(['preserved','skipped'].includes(outcome.status))skipped.push(outcome);
          else deferred.push(outcome);
        }
        if(task.kind==='new-individual-instanceof')continue;
      }
      if (isIndividualTextRelationTask(task)) {
        const outcome=await synchronizeIndividualTextRelation(task,registry,prefixes,
          importSettings,syncParameters,validatedIndividualTextBoxes,
          ()=>executionAttempted.add(deltaOntology),
          options.removeCompartment??removeCompartmentViaMeteor,
          reconciledIndividualGraphRelations.has(task.field),mixedIndividualRelationRemovals.has(task));
        if(['submitted','removed'].includes(outcome.status)) applied.push(outcome);
        else if(['skipped','preserved'].includes(outcome.status)) skipped.push(outcome);
        else deferred.push(outcome);
      } else if (isIndividualBoxTask(task)) {
        if(task.kind==='field' && task.field==='types' &&
           !individualTextClassVisible(importSettings)) continue;
        if (task.action==='delete') {
          deferred.push({bucket:'individuals',iri:task.iri,action:'delete',
            reason:'Deleting an Object needs dependent InstanceOf/LinkObject/individual relationship checks.'});
          continue;
        }
        if (task.kind==='entity' && task.action==='add') {
          if (syncParameters.addNewElements===false) {
            skipped.push({bucket:'individuals',iri:task.iri,reason:'addNewElements=false'});
            continue;
          }
          const outcomes=await createIndividualObject(task,registry,placed,prefixes,
            importSettings,()=>executionAttempted.add(deltaOntology),placementPolicy);
          for (const outcome of outcomes) {
            if (['created','submitted','added'].includes(outcome.status)) applied.push(outcome);
            else if (['preserved','skipped'].includes(outcome.status)) skipped.push(outcome);
            else deferred.push(outcome);
          }
        } else {
          const typeTask=task.field==='types';
          if (typeTask && lastExistingTypeTask.get(task.iri)!==task) continue;
          const identity=JSON.stringify(['individuals',task.iri,typeTask]);
          if (processedNamedBoxFields.has(identity)) continue;
          processedNamedBoxFields.add(identity);
          const grouped=plan.tasks.filter(t=>isIndividualBoxTask(t) && t.kind==='field' &&
            t.iri===task.iri && (t.field==='types')===typeTask);
          if (typeTask && grouped.some(t=>t.action==='remove')) {
            const object=registry.findByKey(graphicalSemanticKey('Individual',task.iri));
            const row=namedBoxScalarSnapshot(registry,object.elementId,'ClassName').row;
            const stored=resolveSuperclassIri(row?.input ?? row?.value,prefixes);
            if (grouped.some(t=>t.action==='remove' && t.value===stored) &&
                (instanceOfOwnersWithFailedAdditions.has(task.iri) ||
                 instanceOfOwnersWithFailedRemovals.has(JSON.stringify([task.iri,stored])))) {
              deferred.push({field:'types',iri:task.iri,reason:'Preserving ClassName because its InstanceOf transition was deferred'});
              continue;
            }
          }
          const outcomes=await synchronizeIndividualObject(task.iri,grouped,registry,prefixes,
            importSettings,syncParameters,()=>executionAttempted.add(deltaOntology),
            options.removeCompartment ?? removeCompartmentViaMeteor);
          for (const outcome of outcomes) {
            if (['submitted','added','removed'].includes(outcome.status)) applied.push(outcome);
            else if (['preserved','skipped'].includes(outcome.status)) skipped.push(outcome);
            else deferred.push(outcome);
          }
        }
      } else if (isObjectListTask(task)) {
        if (processedObjectListClasses.has(task.iri)) continue;
        processedObjectListClasses.add(task.iri);
        const operations=plan.tasks.filter(op=>isObjectListTask(op)&&op.iri===task.iri);
        const outcomes=await synchronizeObjectListClass(task.iri,operations,registry,
          prefixes,importSettings,syncParameters,placed,
          ()=>executionAttempted.add(deltaOntology),placementPolicy,
          options.removeObjectListCompartment ?? options.removeCompartment ?? removeCompartmentViaMeteor,
          options.updateObjectListCompartment ?? updateObjectListRowViaDialog);
        for (const outcome of outcomes) {
          if (['created','added','removed','submitted','updated'].includes(outcome.status)) applied.push(outcome);
          else if (['preserved','skipped'].includes(outcome.status)) skipped.push(outcome);
          else deferred.push(outcome);
        }
      } else if (isNamedBoxTask(task)) {
        if (task.action==='delete') {
          deferred.push({bucket:task.bucket,iri:task.iri,action:'delete',
            reason:'Whole-box deletion needs connector/dependency validation and interactive review.'});
          continue;
        }
        if (task.kind==='entity' && task.action==='add') {
          if (syncParameters.addNewElements===false) {
            skipped.push({bucket:task.bucket,iri:task.iri,reason:'addNewElements=false'});
            continue;
          }
          const outcomes=await initializeNamedOntologyBox(task,registry,placed,prefixes,
            importSettings,()=>executionAttempted.add(deltaOntology),placementPolicy);
          for (const outcome of outcomes) {
            if (['created','added','submitted'].includes(outcome.status)) applied.push(outcome);
            else if (outcome.status==='preserved' || outcome.status==='skipped') skipped.push(outcome);
            else deferred.push(outcome);
          }
        } else {
          const identity=JSON.stringify([task.bucket,task.iri]);
          if (processedNamedBoxFields.has(identity)) continue;
          processedNamedBoxFields.add(identity);
          const grouped=plan.tasks.filter(t=>isNamedBoxTask(t) && t.kind==='field' &&
            t.bucket===task.bucket && t.iri===task.iri && !unsafeExpressionTask(t));
          const outcomes=await synchronizeNamedBoxFields(task.bucket,task.iri,grouped,
            registry,prefixes,importSettings,syncParameters,
            ()=>executionAttempted.add(deltaOntology),
            options.removeCompartment ?? removeCompartmentViaMeteor);
          for (const outcome of outcomes) {
            if (['removed','added','submitted'].includes(outcome.status)) applied.push(outcome);
            else if (outcome.status==='preserved' || outcome.status==='skipped') skipped.push(outcome);
            else deferred.push(outcome);
          }
        }
      } else if (isClassGraphTask(task)) {
        const field=task.field;
        if (processedClassGraphRelations.has(field)) continue;
        processedClassGraphRelations.add(field);
        const operations=plan.tasks.filter(other=>isClassGraphTask(other) && other.field===field);
        const outcomes=await reconcileClassRelationGraphics(field,operations,registry,
          importSettings,syncParameters,options,()=>executionAttempted.add(deltaOntology));
        for(const outcome of outcomes){
          if(['added','updated','removed'].includes(outcome.status)) applied.push(outcome);
          else if(['preserved','skipped'].includes(outcome.status)) skipped.push(outcome);
          else deferred.push(outcome);
        }
      } else if (isRestrictionLineTask(task)) {
        if (!restrictionLinesVisible(importSettings)) {
          skipped.push({field:'restrictionLine',action:task.action,
            reason:'Graphical property restrictions are hidden by import settings.'});
          continue;
        }
        if (task.action==='add' && syncParameters.addNewElements===false) {
          skipped.push({field:'restrictionLine',action:'add',reason:'addNewElements=false'});
          continue;
        }
        if (task.action==='remove' &&
            failedTextualRestrictions.has(JSON.stringify([task.iri,task.value.propertyIri]))) {
          deferred.push({field:'restrictionLine',iri:task.iri,action:'remove',
            reason:'The replacement textual restriction could not be written'});
          continue;
        }
        if (task.action==='update' && syncParameters.updateExistingElements===false) {
          skipped.push({field:'restrictionLine',action:'update',reason:'updateExistingElements=false'});
          continue;
        }
        const outcome=task.action==='add'
          ? (placementPolicy==='none' ? {status:'deferred',field:'restrictionLine',
              reason:'newElementPlacement=none: no new Restriction line may be placed'} :
            await addRestrictionLine(task.value,registry,prefixes,
              ()=>executionAttempted.add(deltaOntology)))
          : task.action==='update'
            ? await updateRestrictionLine(task.oldValue,task.value,registry,prefixes,
                ()=>executionAttempted.add(deltaOntology))
            : await removeRestrictionLine(task.value,registry,
                ()=>executionAttempted.add(deltaOntology),options.deleteRestrictionLine);
        if (['added','removed','submitted'].includes(outcome.status)) applied.push(outcome);
        else if (outcome.status==='preserved') skipped.push(outcome);
        else deferred.push({...outcome,action:task.action});
      } else if (isAssociationPropertyChainTask(task)) {
        if (!associationPropertyChainsVisible(importSettings) ||
            task.value.ownerRole!=='ObjectProperty' && !associationsVisible(importSettings)) {
          skipped.push({field:'associationPropertyChain',action:task.action,
            reason:'Import settings disable object-property chains.'});
          continue;
        }
        if (syncParameters.updateExistingElements===false) {
          skipped.push({field:'associationPropertyChain',action:task.action,
            reason:'updateExistingElements=false: existing Association is unchanged'});
          continue;
        }
        if (!await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
          deferred.push({field:task.field,iri:task.iri,reason:'Namespace bindings changed since the diagram was read'});
          continue;
        }
        const groupId=JSON.stringify([task.value.ownerElementId,task.value.ownerRole]);
        if (processedAssociationChainGroups.has(groupId)) continue;
        processedAssociationChainGroups.add(groupId);
        const group=plan.tasks.filter(other=>isAssociationPropertyChainTask(other) &&
          JSON.stringify([other.value.ownerElementId,other.value.ownerRole])===groupId);
        if (group.some(item=>item.action==='remove') &&
            (syncParameters.missingRelationships!=='delete' || syncParameters.missingCompartmentRows!=='delete')) {
          skipped.push({field:task.field,iri:task.iri,reason:'Removal policies keep existing property chains'});
          continue;
        }
        const outcomes=await updateAssociationPropertyChainGroup(group,registry,prefixes,
          importSettings,()=>executionAttempted.add(deltaOntology),
          options.removeCompartment ?? removeCompartmentViaMeteor);
        for (const outcome of outcomes) {
          if (outcome.status==='added' || outcome.status==='removed') applied.push(outcome);
          else if (outcome.status==='preserved' || outcome.status==='skipped') skipped.push(outcome);
          else deferred.push({...outcome,action:task.action});
        }
      } else if (isAssociationAnnotationTask(task)) {
        if (!associationAnnotationsVisible(importSettings)) {
          skipped.push({field:'associationAnnotation',action:task.action,
            reason:'Import settings disable object-property annotations.'});
          continue;
        }
        if (syncParameters.updateExistingElements===false) {
          skipped.push({field:'associationAnnotation',action:task.action,
            reason:'updateExistingElements=false: existing Association is unchanged'});
          continue;
        }
        const groupId=JSON.stringify([task.value.ownerElementId,task.value.ownerRole]);
        if (processedAssociationAnnotationGroups.has(groupId)) continue;
        processedAssociationAnnotationGroups.add(groupId);
        const group=plan.tasks.filter(other=>isAssociationAnnotationTask(other) &&
          JSON.stringify([other.value.ownerElementId,other.value.ownerRole])===groupId);
        const outcomes=await updateAssociationAnnotationGroup(group,registry,prefixes,
          importSettings,()=>executionAttempted.add(deltaOntology),
          options.removeCompartment ?? removeCompartmentViaMeteor);
        for (const outcome of outcomes) {
          if (outcome.status==='submitted' || outcome.status==='removed') applied.push(outcome);
          else if (outcome.status==='preserved' || outcome.status==='skipped') skipped.push(outcome);
          else deferred.push({...outcome,action:task.action});
        }
      } else if (isAssociationPropertyRelationTask(task)) {
        if (!associationPropertyRelationVisible(task.value?.relationField,importSettings)) {
          skipped.push({field:'associationPropertyRelation',action:task.action,
            reason:'Import settings disable this Association property relationship.'});
          continue;
        }
        if (syncParameters.updateExistingElements===false) {
          skipped.push({field:'associationPropertyRelation',action:task.action,
            reason:'updateExistingElements=false: existing Association is unchanged'});
          continue;
        }
        const groupId=JSON.stringify([task.value.propertyIri,task.value.domainIri,
          task.value.rangeIri,task.value.relationField]);
        if (processedAssociationRelationGroups.has(groupId)) continue;
        processedAssociationRelationGroups.add(groupId);
        const group=plan.tasks.filter(other=>isAssociationPropertyRelationTask(other) &&
          JSON.stringify([other.value.propertyIri,other.value.domainIri,
            other.value.rangeIri,other.value.relationField])===groupId);
        const outcomes=await updateAssociationPropertyRelationGroup(group,registry,prefixes,
          importSettings,()=>executionAttempted.add(deltaOntology),
          options.removeCompartment ?? removeCompartmentViaMeteor);
        for (const outcome of outcomes) {
          if (outcome.status==='submitted' || outcome.status==='removed') applied.push(outcome);
          else if (outcome.status==='preserved' || outcome.status==='skipped') skipped.push(outcome);
          else deferred.push({...outcome,action:task.action});
        }
      } else       if (isAssociationCharacteristicTask(task)) {
        if (!associationCharacteristicVisible(task.value?.characteristic,importSettings)) {
          skipped.push({field:'associationCharacteristic',action:task.action,
            reason:'Import settings disable this Association characteristic.'});
          continue;
        }
        if (syncParameters.updateExistingElements===false) {
          skipped.push({field:'associationCharacteristic',action:task.action,
            reason:'updateExistingElements=false: existing Association is unchanged'});
          continue;
        }
        const outcome=await updateAssociationCharacteristic(task,registry,prefixes,
          importSettings,()=>executionAttempted.add(deltaOntology));
        if (outcome.status==='submitted') applied.push(outcome);
        else if (outcome.status==='preserved' || outcome.status==='skipped') skipped.push(outcome);
        else deferred.push({...outcome,action:task.action});
      } else if (isAssociationMultiplicityTask(task)) {
        const outcome=await updateAssociationMultiplicity(task,registry,prefixes,
          ()=>executionAttempted.add(deltaOntology));
        if (outcome.status==='submitted') applied.push(outcome);
        else if (outcome.status==='preserved') skipped.push(outcome);
        else deferred.push({...outcome,action:task.action});
      } else if (isAssociationNameTask(task)) {
        const appearance=task.value;
        if (appearance.inversePartnerIri && !await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
          deferred.push({field:task.field,appearance,reason:'Namespace bindings changed since the diagram was read'});
          continue;
        }
        const outcome=task.action==='add'
          ? await addAssociationName(appearance,registry,prefixes,
              ()=>executionAttempted.add(deltaOntology),placementPolicy,inverseOptions)
          : await removeAssociationName(appearance,registry,prefixes,
              ()=>executionAttempted.add(deltaOntology),options.deleteAssociationLine,inverseOptions);
        if (outcome.status==='added' || outcome.status==='removed' || outcome.status==='submitted') applied.push(outcome);
        else if (outcome.status==='preserved') skipped.push(outcome);
        else deferred.push({...outcome,action:task.action});
      } else if (isClassAddTask(task)) {
        executionAttempted.add(deltaOntology);
        const outcome = await createClassNameOnly(task, registry, placed,
          {...options,placementPolicy,prefixes});
        if (outcome.status !== 'created') {
          skipped.push({iri:task.iri,...outcome});
          continue;
        }
        applied.push(outcome);
        // A NEW Class has no corresponding field tasks. Render its approved
        // compartments here; superclass lines are queued after all boxes exist.
        const wrapper = registry.wrappers.get(outcome.elementId);
        if (classRowVisible('annotations',importSettings)) {
          const values = asArray(task.entity.annotations);
          const annotations = task.entity.label != null && !values.some(v=>v?.p===RDFS_IRI+'label')
            ? [...values,{p:RDFS_IRI+'label',v:task.entity.label,lang:null}] : values;
          for (const value of annotations) {
            executionAttempted.add(deltaOntology);
            applied.push({...await addClassRow(wrapper,'annotations',value,prefixes),iri:task.iri});
          }
        }
        const keys = asArray(task.entity.keys);
        if (keys.length && classRowVisible('keys',importSettings)) {
          if (!await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
            deferred.push({iri:task.iri,field:'keys',reason:'Namespace bindings changed since the diagram was read'});
          } else {
            const group=keys.map(value=>({iri:task.iri,target:{elementId:outcome.elementId},action:'add',value}));
            const outcomes=await updateClassKeys(group,registry,prefixes,()=>executionAttempted.add(deltaOntology),
              options.removeCompartment ?? removeCompartmentViaMeteor,wrapper);
            for (const key of outcomes) {
              if (key.status==='added') applied.push(key);
              else deferred.push(key);
            }
          }
        }
        for (const attr of asArray(task.entity._sync?.add?.attributes)) {
          if (!classAttributeVisible(importSettings,attr.kind)) {
            skipped.push(skippedClassAttribute(task.iri,'add','attributes',attr,importSettings));
            continue;
          }
          if (attr.property?.rangeExpressionIssue ||
              (attr.property?.canonicalRangeExpression &&
                !await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) ||
              (!attr.property?.canonicalRangeExpression && !expressionSafe(attr.property?.rangeExpression))) {
            deferred.push({field: 'attributes', iri: task.iri, propertyIri: attr.iri,
              reason: 'The Attribute range is unresolved or uses a namespace spelling that cannot be preserved'});
            continue;
          }
          // A new Class receives only the approved attribute representations.
          executionAttempted.add(deltaOntology);
          const attrResult=await addClassAttribute(wrapper,attr,prefixes,importSettings);
          if (attrResult.status==='added') applied.push({...attrResult,iri:task.iri});
          else deferred.push({...attrResult,iri:task.iri});
        }
        // New Class entities arrive as complete semantic records; no separate
        // superClasses field tasks are generated for them.
        if (textSuperClassesVisible(importSettings)) {
          for (const superclassIri of asArray(task.entity.superClasses)) {
            const present = findExistingTextSuperClassRow(registry,outcome.elementId,superclassIri,prefixes);
            if (present.status !== 'missing') {
              deferred.push({iri:task.iri,field:'superClasses',action:'add',
                reason:`Superclass text row cannot safely be inserted: ${present.status}`});
              continue;
            }
            const result = await addTextSuperClassRow(wrapper,superclassIri,
              deltaOntology,registry,prefixes);
            if (result.status === 'added') applied.push({...result,iri:task.iri});
            else deferred.push({...result,iri:task.iri,action:'add'});
          }
        }
        // New-Class graphical relations are separate tasks in the relationship
        // phase, after ALL new Class boxes exist. Do not draw them here.
      } else if (isGraphicalSuperclassTask(task)) {
        // A named relation may have a textual and a graphical representation.
        // Its approval comes from syncOntology once, using missingRelationships;
        // each representation is applied only when its import setting is on.
        if (isTextSuperClassTask(task) && textSuperClassesVisible(importSettings)) {
          const elementId = task.target.elementId;
          const present = findExistingTextSuperClassRow(registry,elementId,task.value,prefixes);
          let result;
          if (task.action === 'add') {
            if (present.status !== 'missing') {
              deferred.push({iri:task.iri,field:'superClasses',action:'add',
                representation:'text',
                reason:`Expected a new SuperClasses text row but found ${present.status}`});
            } else {
              const wrapper = await registry.loadExistingElement(elementId);
              executionAttempted.add(deltaOntology);
              result = await addTextSuperClassRow(wrapper,task.value,deltaOntology,registry,prefixes);
            }
          } else {
            if (present.status === 'unique') executionAttempted.add(deltaOntology);
            result = await removeTextSuperClassRow(task,registry,prefixes,
              options.removeCompartment ?? removeCompartmentViaMeteor);
          }
          if (result) {
            if (result.status === 'added' || result.status === 'removed')
              applied.push({...result,iri:task.iri,representation:'text'});
            else deferred.push({...result,iri:task.iri,action:task.action,representation:'text'});
          }
        }
        if (graphicalSuperClassesVisible(importSettings)) {
          if (forkSuperClassesVisible(importSettings)) {
            const key=JSON.stringify([task.value,task.action]);
            if (!processedForkPasses.has(key)) {
              processedForkPasses.add(key);
              const group=forkGroups.get(task.value);
              const report=await synchronizeForkSuperclassGroup(group,task.action,registry,
                ()=>executionAttempted.add(deltaOntology),
                options.deleteForkLine ?? options.deleteGeneralizationLine,placementPolicy);
              applied.push(...report.applied);
              skipped.push(...report.skipped);
              deferred.push(...report.deferred);
            }
          } else {
            const result = task.action === 'add'
              ? (placementPolicy === 'none' ? {
                  status:'deferred',field:'superClasses',representation:'Generalization',
                  subclassIri:task.iri,superclassIri:task.value,
                  reason:'newElementPlacement=none: no new Generalization may be placed'
                } : await addDirectGeneralization(task.iri,task.value,registry,
                  ()=>executionAttempted.add(deltaOntology)))
              : await removeDirectGeneralization(task.iri,task.value,registry,
                  ()=>executionAttempted.add(deltaOntology),options.deleteGeneralizationLine);
            if (result.status === 'added' || result.status === 'removed')
              applied.push({...result,iri:task.iri});
            else if (result.status === 'preserved') skipped.push({...result,iri:task.iri,
              reason:'Identical Generalization line already exists; preserving line ID and points.'});
            else deferred.push({...result,iri:task.iri,action:task.action});
          }
        }
      } else if (attributePatchIri(task)) {
        // Exactly one Dialog update per Attribute, combining all approved
        // scalar and JSON-list edits. This prevents two writes from racing
        // against the same snapshot of its subCompartments tree.
        const propertyIri = attributePatchIri(task);
        const kind = task.value?.kind || 'data';
        const key = JSON.stringify([task.iri,kind,propertyIri]);
        if (processedAttributePatches.has(key)) continue;
        processedAttributePatches.add(key);
        const matching = plan.tasks.filter(t => t.bucket === 'classes' &&
          t.iri === task.iri && t.value?.kind === kind && attributePatchIri(t) === propertyIri && !unsafeExpressionTask(t));
        const scalarTask = matching.find(t=>isClassAttributeTask(t) && t.action === 'set');
        const itemOperations = matching.filter(isClassAttributeItemTask).map(t=>({
          action:t.action,...t.value
        }));
        const updateTask = scalarTask || {
          ...task, field:'attributes',action:'set',
          value:{iri:propertyIri,kind,changedFields:[],
            property:{prefixed:graphicalNameFromIri(propertyIri,prefixes)}}
        };
        const candidate = findExistingClassAttribute(registry,task.target.elementId,
          updateTask.value,prefixes);
        if (candidate.status === 'unique' &&
          (itemOperations.some(op=>attributeNestedVisible(op.subfield,importSettings,kind)) ||
           asArray(updateTask.value.changedFields).some(f=>
             f === 'type' || f === 'multiplicity' ||
             (f === 'functional' && (importSettings[attributeFunctionalSetting(kind)] ?? true) === true)))) {
          executionAttempted.add(deltaOntology);
        }
        const outcome = await updateClassAttribute(updateTask,registry,prefixes,importSettings,
          options.updateAttributeCompartment ?? updateAttributeCompartmentViaDialog,itemOperations);
        if (outcome.status === 'updated' || outcome.status === 'submitted') {
          applied.push({...outcome,iri:task.iri});
          if (outcome.deferredFields?.length || outcome.deferredNested?.length) {
            deferred.push({iri:task.iri,action:'set',field:'attributes',propertyIri,
              deferredFields:outcome.deferredFields || [],
              deferredNested:outcome.deferredNested || [],
              reason:'Some Attribute changes are hidden by import settings or unsupported.'});
          }
        } else deferred.push({...outcome,iri:task.iri,action:'set'});
      } else if (isClassAttributeTask(task)) {
        const elementId = task.target.elementId;
        const found = findExistingClassAttribute(registry,elementId,task.value,prefixes);
        if (task.action === 'add') {
          if (found.status !== 'missing') {
            deferred.push({iri:task.iri,field:'attributes',action:task.action,
              reason:`Expected missing Attribute but found ${found.status}`});
            continue;
          }
          const wrapper = await registry.loadExistingElement(elementId);
          executionAttempted.add(deltaOntology);
          const outcome=await addClassAttribute(wrapper,task.value,prefixes,importSettings);
          if (outcome.status==='added') applied.push({...outcome,iri:task.iri});
          else deferred.push({...outcome,iri:task.iri});
        } else if (task.action === 'remove') {
          if (found.status === 'unique') executionAttempted.add(deltaOntology);
          const outcome = await removeClassAttribute(task,registry,prefixes,
            options.removeCompartment ?? removeCompartmentViaMeteor);
          if (outcome.status === 'removed') applied.push({...outcome,iri:task.iri});
          else deferred.push({...outcome,iri:task.iri,action:task.action});
        } else if (task.action === 'set') {
          const writableFields = asArray(task.value?.changedFields).filter(field =>
            field === 'type' || field === 'multiplicity' ||
            (field === 'functional' &&
              (importSettings[attributeFunctionalSetting(task.value?.kind)] ?? true) === true));
          if (found.status === 'unique' && writableFields.length) {
            executionAttempted.add(deltaOntology);
          }
          const outcome = await updateClassAttribute(task,registry,prefixes,importSettings,
            options.updateAttributeCompartment ?? updateAttributeCompartmentViaDialog);
          if (outcome.status === 'updated' || outcome.status === 'submitted') {
            applied.push({...outcome,iri:task.iri});
            if (outcome.deferredFields?.length) deferred.push({iri:task.iri,
              action:task.action,field:'attributes',propertyIri:task.value.iri,
              deferredFields:outcome.deferredFields,
              reason:'Nested Attribute collections await per-item review handling.'});
          } else deferred.push({...outcome,iri:task.iri,action:task.action});
        }
      } else if (isClassRowTask(task) && task.field==='keys') {
        if (processedClassKeyGroups.has(task.iri)) continue;
        processedClassKeyGroups.add(task.iri);
        const group=plan.tasks.filter(item=>item.iri===task.iri && item.field==='keys' && isClassRowTask(item));
        if (syncParameters.updateExistingElements===false || group.some(item=>item.action==='remove') &&
            (syncParameters.missingRelationships!=='delete' || syncParameters.missingCompartmentRows!=='delete')) {
          skipped.push({iri:task.iri,field:'keys',reason:'Sync settings keep the existing Class keys'});
          continue;
        }
        if (!await classExpressionNamespacesUnchanged(registry,addedNamespaceRows)) {
          deferred.push({iri:task.iri,field:'keys',reason:'Namespace bindings changed since the diagram was read'});
          continue;
        }
        const outcomes=await updateClassKeys(group,registry,prefixes,()=>executionAttempted.add(deltaOntology),
          options.removeCompartment ?? removeCompartmentViaMeteor);
        for (const outcome of outcomes) {
          if (outcome.status==='added' || outcome.status==='removed') applied.push(outcome);
          else deferred.push(outcome);
        }
      } else if (task.action === 'add') {
        const elementId = task.target.elementId;
        // A repeated exact row must never be silently inserted twice when
        // the diagram snapshot already contains an identical row.
        const present = findExistingClassRow(registry,elementId,task.field,task.value,prefixes);
        if (present.status === 'unique' || present.status === 'ambiguous') {
          deferred.push({iri:task.iri,field:task.field,action:task.action,
            reason:`Expected new row, but ${present.status} row exists in diagram.`});
          continue;
        }
        if (present.status === 'invalid') {
          deferred.push({iri:task.iri,field:task.field,action:task.action,
            reason:present.reason});
          continue;
        }
        const wrapper = await registry.loadExistingElement(elementId);
        executionAttempted.add(deltaOntology);
        applied.push({...await addClassRow(wrapper,task.field,task.value,prefixes),iri:task.iri});
      } else if (task.action === 'remove') {
        // Mark before invoking the delete service: never retry this reviewed
        // snapshot after a partial asynchronous write or uncertain response.
        const found = findExistingClassRow(registry,task.target.elementId,task.field,task.value,prefixes);
        if (found.status === 'unique') executionAttempted.add(deltaOntology);
        const outcome = await removeClassRow(task,registry,prefixes,
          options.removeCompartment ?? removeCompartmentViaMeteor);
        if (outcome.status === 'removed') applied.push({...outcome,iri:task.iri});
        else deferred.push({...outcome,iri:task.iri,action:task.action});
      }
    } catch (error) {
      failures.push({iri:task.iri,field:task.field ?? null,
        elementId:error.elementId ?? task.target?.elementId ?? null,
        error:error.message});
      warnings.push(`Graphical sync halted for ${task.iri || task.value?.propertyIri || task.kind}: ${error.message}`);
      aborted = true;
      break; // Writes are not transactional: stop after a partial failure.
    }
  }
  // Layout runs once, after all approved writes have completed. Never run
  // against an aborted/partially failed synchronization. It is opt-in and its
  // failure does not turn successful ontology writes into a misleading rollback.
  let layout;
  if (aborted) {
    layout = {status:'skipped',reason:'Synchronization aborted; layout not attempted',boxIds:[],lineIds:[]};
  } else {
    layout = await executeSyncComputeLayout(registry, options.layout, removedBoxDependencyIds, executionContext);
  }
  if (layout.status==='deferred'||layout.status==='failed')
    warnings.push(`ComputeLayout was not completed: ${layout.reason}`);
  if (deferred.length) {
    warnings.push(`${deferred.length} approved operation(s) were NOT applied.`);
  }
  return {
    ...plan, mode:'sync-render-partial-execution', executed:true,
    readyForWrites:false, applied, skipped, deferred, failures,
    appliedCount:applied.length, aborted, layout, warnings
  };
}

// Optional local alias; this is NOT the normal/full ontology renderer.
export const visualizeOntology = visualizeOntologySync;
export default visualizeOntologySync;

/**
 * NEXT IMPLEMENTATION STEPS:
 * - Class Attributes: data-property add/remove, scalar and per-item JSON list updates supported.
 * - Class SuperClasses: named textual rows and direct Generalization lines add/remove supported; forks deferred.
 * - Class Annotation/Keys deletions use removeCompartment with the approved
 *   root ID, revalidating the current stored row before deleting.
 * - Shared fork and group deletion require whole-structure ownership checks.
 * - Association role Name/NameInv, Multiplicity/MultiplicityInv, annotations and seven characteristic flags per end.
 * - Restriction lines: named Class endpoints, Role/IsInverse/Some/Only/Multiplicity
 *   add/update/remove supported with live validation; ambiguous/textual forms deferred.
 * - Relationships: other role/compartment updates remain deferred.
 * - Deletions: only safely matched, confirmed, ontology-managed records.
 * - AnnotationProperty and standalone DataType boxes: creation and safe compartment updates
 *   supported. DataType connectors remain deferred.
 * - Individual Same/Different graphical lines and groups are supported for
 *   uniquely identified Object endpoints; imported binary sameAs has a known
 *   normal-importer wrong-type bug, which is intentionally not modified here.
 * - InstanceOf Object -> Class lines: approved add/remove with directed identity,
 *   live snapshot validation and independent text/graphics import policy.
 * - LinkObject positive/negative Property and InvProperty roles with live validation.
 * Deferred by user: Classifier Values, Qualifiers, standalone Annotation boxes
 * with Connector (these later belong to their respective target entities).
 */
