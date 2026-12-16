/**
 * readExistingDiagram_OWLGrEd.js
 *
 * SKELETON -- deliberately incomplete semantic conversion.
 *
 * Reads an existing OWLGrEd diagram and traverses EVERY configured element type,
 * EVERY instance of that type, and ALL stored compartments. It also makes the
 * recursive CompartmentTypes schema available to each element reader.
 *
 * The result has the same top-level shape as saveOntologyN3(). Namespaces, Class boxes, subclass links/forks, Association, equivalent/disjoint graphical links/groups, AnnotationProperty and DataType boxes, graphical Restriction lines, Object boxes, LinkObject lines, graphical same/different individual relationships, ObjectProperty and DataProperty boxes with domain/range connectors, and ObjectPropertyAssertion/DataPropertyAssertion boxes with linePropertyObject connectors are mapped so far.
 * DO NOT use the incomplete result to delete or synchronize ontology content.
 *
 * Graphical locations and line routes are read from Elements and retained in
 * ontology._diagramElements, with per-entity _graphics references where possible.
 * The config file owl gred_latest.json was used to enumerate handler names;
 * actual runtime IDs and definitions always come from Meteor collections.
 */

import {
  Diagrams,
  Elements,
  ElementTypes,
  Compartments,
  CompartmentTypes
} from '/imports/db/platform/collections';
import { namedClassNameTypes, normalizeClassExpression, savedDisjointClassGroups } from './syncOntology_OWLGrEd.js';
import { classKeyIdentity, decodeClassKeyCell } from '../shared/classKeys_OWLGrEd.js';
import { decodePropertyChainCell, propertyChainIdentity } from '../shared/propertyChains_OWLGrEd.js';
import { parse as parseDataRange } from '../grammars/data_range_grammar_parser_OWLGrEd.js';
import { annotationPropertyEndpointInput, annotationPropertyEndpointIri } from '../shared/annotationPropertyEndpoints_OWLGrEd.js';
import { decodeConnectedAnnotationValue, standardAnnotationIri } from '../shared/connectedAnnotation_OWLGrEd.js';
const QUALIFIER_IRI = 'http://lumii.lv/2011/1.0/extended#qualifier';

// Keep this in sync with makeState() in import_OWLGrEd.js.
export function makeOntologyReadState() {
  return {
    prefixes: {},
    classes: {},
    individuals: {},
    objectProperties: {},
    dataProperties: {},
    annotationProperties: {},
    dataTypes: {},
    allDisjointClasses: [],
    allDisjointProperties: [],
    allDifferent: [],
    unprocessedAxioms: [],
    _usedQuadKeys: new Set(),
    isAnnotationProp: new Set(),
    isObjectProp: new Set(),
    isDataProp: new Set(),
    qualifierAnnotationProperty: QUALIFIER_IRI,
    // Graphical metadata, NOT ontology axioms. Never compare this with
    // saveOntologyN3() when detecting ontology changes.
    _diagramElements: {},
    _semanticIndex: {},
    _elementIdsBySemanticKey: {},
    _compartmentIndex: {},
    _propertyRelationOwners: [],
    _inverseAssociationOwners: [],
    _anonymousInstanceOf: [],
    _propertyChainOwners: [],
    _classKeyOwners: [],
    _equivalentClassGroups: [],
    _namedEquivalentClassRows: [],
    _differentIndividualGroups: [],
    _differentIndividualTextPairs: [],
    _differentObjectListGroups: [],
    _sameIndividualGroups: [],
    _sameIndividualTextPairs: []
    // ontology is optional in saveOntologyN3(); add it when recovered.
  };
}

// "n0:Person" -> full IRI, using the current diagram's Namespace box.
// Returns null for unresolved prefixes rather than inventing an IRI.
export function expandOWLGrEdName(name, prefixes) {
  if (typeof name !== 'string') return null;
  const s = name.trim();
  if (!s) return null;
  if (/^https?:\/\//i.test(s) || /^urn:/i.test(s)) return s;
  const colon = s.indexOf(':');
  if (colon === 0) {
    const base = prefixes[''] ?? prefixes[':'];
    return base ? base + s.slice(1) : null;
  }
  if (colon > 0) {
    const prefix = s.slice(0, colon);
    const base = prefixes[prefix];
    return base ? base + s.slice(colon + 1) : null;
  }
  const base = prefixes[''] ?? prefixes[':'];
  return base ? base + s : null;
}

// Runtime CompartmentTypes embed their nested subCompartmentTypes recursively.
// Preserve repeated wrapper levels (e.g. Attributes -> Attributes -> Name).
export function compartmentTypeTree(ct) {
  if (!ct) return null;
  return {
    id: ct._id ?? null,
    name: ct.name ?? null,
    index: ct.index ?? null,
    inputType: ct.inputType?.type ?? null,
    children: (ct.subCompartmentTypes || []).map(compartmentTypeTree)
  };
}

// Most multiField rows are stored under
// compartment.subCompartments[compartmentName][compartmentName].
// Traverse this structure *without* flattening/deleting any actual data.
export function getNestedCompartmentInput(compartment, compartmentName, path) {
  let node = compartment?.subCompartments?.[compartmentName]?.[compartmentName];
  for (const part of path) {
    if (node == null) return null;
    node = node[part];
  }
  return node?.input ?? null;
}

function makeElementContext({ element, elementType, compartments, compartmentTypesById,
    elementsById, elementTypesById, compartmentsByElementId, linksByElementId }) {
  const rows = compartments
    .map(record => {
      const definition = compartmentTypesById.get(record.compartmentTypeId) || null;
      return {
        _id: record._id,
        name: definition?.name ?? null,
        definition,
        schema: compartmentTypeTree(definition),
        record  // complete raw MongoDB compartment document, including subCompartments
      };
    })
    .sort((a, b) => (a.record.index ?? 0) - (b.record.index ?? 0));

  const rowsByName = new Map();
  for (const row of rows) {
    if (!rowsByName.has(row.name)) rowsByName.set(row.name, []);
    rowsByName.get(row.name).push(row);
  }

  return {
    element,                    // complete MongoDB Element record: ID, location, style, endpoints
    elementType,                // complete MongoDB ElementType definition (includes exportAxioms)
    typeName: elementType.name,
    isLine: element.type === 'Line',
    rows,                       // ALL existing compartments for this element
    rowsByName,
    getRows(name) { return rowsByName.get(name) || []; },
    getInput(name) { return rowsByName.get(name)?.[0]?.record?.input ?? null; },
    getValue(name) { return rowsByName.get(name)?.[0]?.record?.value ?? null; },
    getNestedInput(name, rowIndex, path) {
      const row = (rowsByName.get(name) || [])[rowIndex];
      return row ? getNestedCompartmentInput(row.record, name, path) : null;
    },
    startElement: element.startElement ? elementsById.get(element.startElement) ?? null : null,
    endElement: element.endElement ? elementsById.get(element.endElement) ?? null : null,
    // Read-only lookup tables for relationships (Generalization and forks).
    elementsById,
    elementTypesById,
    compartmentTypesById,
    compartmentsByElementId,
    linksByElementId
  };
}

// Elements store positions directly: Boxes -> location {x,y,width,height},
// Lines -> points (their actual routing) plus startElement/endElement IDs.
// Clone geometry so later diagram edits cannot mutate the read snapshot.
function cloneDiagramGeometry(value) {
  return value == null ? null : JSON.parse(JSON.stringify(value));
}

function graphicalElementRecord(element, elementType) {
  const graphic = {
    elementId: element._id,
    elementTypeId: element.elementTypeId,
    elementTypeName: elementType?.name ?? null,
    type: element.type,
    style: cloneDiagramGeometry(element.style ?? null),
    styleId: element.styleId ?? null,
    data: cloneDiagramGeometry(element.data ?? null),
    targetId: element.targetId ?? null,
    layoutSettings: cloneDiagramGeometry(element.layoutSettings ?? null),
    startElement: element.startElement ?? null,
    endElement: element.endElement ?? null
  };
  if (element.type === 'Box') {
    // Preserve the stored shape, including any extra positioning fields.
    graphic.location = cloneDiagramGeometry(element.location);
  } else if (element.type === 'Line') {
    // Do not approximate or recalculate bend points.
    graphic.points = cloneDiagramGeometry(element.points);
    graphic.startElement = element.startElement ?? null;
    graphic.endElement = element.endElement ?? null;
  }
  return graphic;
}

// Link named entities to their physical boxes or Association lines. Every
// graphical element (including unnamed group boxes and special connectors)
// remains accessible via ontology._diagramElements[elementId].
function attachGraphicalEntities(ontology, elements, elementTypesById,
    compartmentsByElementId, compartmentTypesById) {
  const boxCollections = {
    Class: 'classes', Object: 'individuals',
    ObjectProperty: 'objectProperties', DataProperty: 'dataProperties',
    AnnotationProperty: 'annotationProperties', DataType: 'dataTypes'
  };
  const inputOf = (elementId, name) => {
    const c = (compartmentsByElementId.get(elementId) || []).find(record =>
      compartmentTypesById.get(record.compartmentTypeId)?.name === name);
    return c?.input ?? c?.value ?? null;
  };
  const attach = (collection, rawName, elementId) => {
    const iri = classAtomicNameIri(rawName, ontology.prefixes);
    const entity = iri && ontology[collection]?.[iri];
    if (!entity) return;
    const graphics = entity._graphics ||= [];
    if (!graphics.some(g => g.elementId === elementId)) {
      graphics.push(ontology._diagramElements[elementId]);
    }
  };

  for (const element of elements) {
    const typeName = elementTypesById.get(element.elementTypeId)?.name;
    const collection = boxCollections[typeName];
    if (collection) {
      attach(collection, inputOf(element._id, 'Name'), element._id);
    } else if (typeName === 'Association') {
      // One Association line can represent two distinct inverse properties.
      attach('objectProperties', inputOf(element._id, 'Name'), element._id);
      attach('objectProperties', inputOf(element._id, 'NameInv'), element._id);
    } else if (typeName === 'Classifier') {
      const mode = inputOf(element._id, 'ExportMode');
      const collection = typeof mode === 'string' &&
        (mode.includes('Datatype enumeration') || mode === 'Datatype_enumeration')
        ? 'dataTypes' : 'classes';
      attach(collection, inputOf(element._id, 'Name'), element._id);
    } else if (typeName === 'Namespaces' && ontology.ontology) {
      const graphics = ontology.ontology._graphics ||= [];
      if (!graphics.some(g => g.elementId === element._id)) {
        graphics.push(ontology._diagramElements[element._id]);
      }
    }
  }
}

// ---------------------------------------------------------------
// Synchronization metadata (read-only). The keys below describe graphical
// representations, not OWL axioms, and are intentionally kept in _* fields.
// A key is assigned only when its semantics can be resolved unambiguously.
// ---------------------------------------------------------------

// Root Compartments have real MongoDB _ids. Nested subCompartments generally
// live INSIDE that root document; their address is root ID + property path,
// not a fabricated MongoDB ID.
function diagramCompartmentMetadata(records, compartmentTypesById) {
  const byId = {};
  const byName = {};
  const all = [];
  for (const record of [...records].sort((a, b) =>
    (a.index ?? 0) - (b.index ?? 0))) {
    const definition = compartmentTypesById.get(record.compartmentTypeId);
    const name = definition?.name ?? null;
    const nested = [];
    const visit = (node, path, depth = 0) => {
      if (!node || typeof node !== 'object' || depth > 24) return;
      if (Object.prototype.hasOwnProperty.call(node, 'input') ||
          Object.prototype.hasOwnProperty.call(node, 'value')) {
        nested.push({
          rootCompartmentId: record._id,
          path: [...path],
          // Null means nested storage has no independent persisted _id.
          nestedId: node._id ?? null,
          input: cloneDiagramGeometry(node.input ?? null),
          value: cloneDiagramGeometry(node.value ?? null)
        });
      }
      for (const [part, child] of Object.entries(node)) {
        if (part === 'input' || part === 'value' || part === '_id' ||
            part === 'style' || part === 'styleId') continue;
        if (child && typeof child === 'object') {
          if (Array.isArray(child)) {
            child.forEach((entry, i) => visit(entry, [...path, part, i], depth + 1));
          } else {
            visit(child, [...path, part], depth + 1);
          }
        }
      }
    };
    visit(record.subCompartments, []);
    const entry = {
      compartmentId: record._id,
      compartmentTypeId: record.compartmentTypeId,
      name,
      index: record.index ?? null,
      style: cloneDiagramGeometry(record.style ?? null),
      styleId: record.styleId ?? null,
      input: cloneDiagramGeometry(record.input ?? null),
      value: cloneDiagramGeometry(record.value ?? null),
      // Preserve the original nested values for later fine-grained diffs.
      subCompartments: cloneDiagramGeometry(record.subCompartments ?? null),
      nested
    };
    all.push(entry);
    byId[record._id] = entry;
    if (name != null) (byName[name] ||= []).push(record._id);
  }
  return { all, byId, byName };
}

// JSON array keys avoid delimiter collisions when full IRIs contain |, :, #,
// and also make each component of a key inspectable in diagnostics.
function diagramSemanticKey(...parts) {
  return JSON.stringify(['OWLGrEd', 1, ...parts]);
}

function indexGraphicalSemantics(ontology, elements, elementTypesById,
    compartmentsByElementId, compartmentTypesById, linksByElementId,
    diagnostics) {
  const elementsById = new Map(elements.map(e => [e._id, e]));
  const typeOf = e => e && elementTypesById.get(e.elementTypeId)?.name;
  const valueOf = (e, name) => {
    if (!e) return null;
    const c = (compartmentsByElementId.get(e._id) || []).find(row =>
      compartmentTypesById.get(row.compartmentTypeId)?.name === name);
    return c?.input ?? c?.value ?? null;
  };
  const iriOf = (e, field = 'Name') =>
    classAtomicNameIri(valueOf(e, field), ontology.prefixes);
  const keyForNamed = (e, collectionType, field = 'Name') => {
    const iri = iriOf(e, field);
    return iri ? diagramSemanticKey(collectionType, iri) : null;
  };
  const g = id => ontology._diagramElements[id];
  const set = (e, key, reason = null) => {
    g(e._id).candidateSemanticKey = key;
    g(e._id).semanticKey = key;
    g(e._id).semanticKeyStatus = key ? 'candidate' : 'unresolved';
    if (!key) diagnostics.unresolvedSemanticKeys.push({
      elementId: e._id, type: typeOf(e) ?? null,
      reason: reason || 'could not derive a stable semantic identity'
    });
  };
  const endpointKey = e => e ? g(e._id)?.candidateSemanticKey ?? null : null;
  const asSortedKeys = list => [...new Set(list)].sort();
  const lineMembers = (box, expectedType) => {
    const keys = [];
    for (const line of linksByElementId.get(box._id) || []) {
      if (typeOf(line) !== expectedType) return null;
      const id = line.startElement === box._id ? line.endElement :
        line.endElement === box._id ? line.startElement : null;
      const other = elementsById.get(id);
      const otherKey = endpointKey(other);
      if (!otherKey) return null;
      keys.push(otherKey);
    }
    return asSortedKeys(keys);
  };
  const namesToCollection = {
    Class: 'Class', Object: 'Individual', ObjectProperty: 'ObjectProperty',
    DataProperty: 'DataProperty', AnnotationProperty: 'AnnotationProperty',
    DataType: 'DataType'
  };

  // First pass: boxes whose identity does not depend on graphical links.
  for (const e of elements) {
    if (e.type !== 'Box') continue;
    const type = typeOf(e);
    if (namesToCollection[type]) {
      set(e, keyForNamed(e, namesToCollection[type]));
    } else if (type === 'Namespaces') {
      // The default namespace is not a stable identity: it can be edited.
      // A diagram normally has one Namespaces box; multiple boxes collide.
      set(e, diagramSemanticKey('Namespaces'));
    } else if (type === 'Classifier') {
      const iri = iriOf(e);
      const mode = valueOf(e, 'ExportMode');
      set(e, iri ? diagramSemanticKey('Classifier', iri, String(mode ?? '')) : null);
    } else if (type === 'ObjectList') {
      // One class can have several ObjectList boxes. ClassName alone is
      // insufficient to match them safely; give an identity only when unique.
      const classIri = iriOf(e, 'ClassName');
      set(e, classIri ? diagramSemanticKey('ObjectList', classIri) : null);
    }
  }

  // Second pass: n-ary group boxes; connector direction is irrelevant.
  const classGroupTypes = new Set(['EquivalentClasses', 'DisjointClasses']);
  const individualGroupTypes = new Set(['SameAsIndivids', 'DifferentIndivids']);
  for (const e of elements) {
    const type = typeOf(e);
    if (!classGroupTypes.has(type) && !individualGroupTypes.has(type)) continue;
    const members = lineMembers(e, 'Line');
    set(e, members && members.length >= 2
      ? diagramSemanticKey(type, ...members) : null,
    'group members are missing, ambiguous or not linked by Line');
  }
  for (const e of elements) {
    if (typeOf(e) !== 'HorizontalFork') continue;
    const connections = linksByElementId.get(e._id) || [];
    const children = [];
    const parents = [];
    let invalid = false;
    for (const line of connections) {
      const t = typeOf(line);
      const otherId = line.startElement === e._id ? line.endElement :
        line.endElement === e._id ? line.startElement : null;
      const k = endpointKey(elementsById.get(otherId));
      if (!k) { invalid = true; break; }
      if (t === 'AssocToFork') children.push(k);
      else if (t === 'GeneralizationToFork') parents.push(k);
      else { invalid = true; break; }
    }
    set(e, !invalid && parents.length === 1 && children.length
      ? diagramSemanticKey('HorizontalFork', parents[0], ...asSortedKeys(children))
      : null, 'fork has unresolved or invalid connections');
  }

  // Third pass: standalone Annotation boxes (connectors point either way).
  for (const e of elements) {
    if (typeOf(e) !== 'Annotation') continue;
    const property = classAnnotationIri(valueOf(e, 'AnnotationType'), ontology.prefixes);
    const explicit = iriOf(e, 'Property');
    const connectorTargets = [];
    let invalid = false;
    for (const line of linksByElementId.get(e._id) || []) {
      if (typeOf(line) !== 'Connector') { invalid = true; break; }
      const otherId = line.startElement === e._id ? line.endElement :
        line.endElement === e._id ? line.startElement : null;
      const k = endpointKey(elementsById.get(otherId));
      if (!k) { invalid = true; break; }
      connectorTargets.push(k);
    }
    const targets = explicit ? [diagramSemanticKey('EntityIRI', explicit)] :
      connectorTargets.length ? asSortedKeys(connectorTargets) :
      [diagramSemanticKey('Ontology', ontology.ontology?.iri ?? null)];
    // The annotation Value and Language are intentionally NOT part of the
    // identity: editing them should normally update the same box. Duplicate
    // identical property/target boxes are marked ambiguous below.
    set(e, property && !invalid ? diagramSemanticKey('Annotation', property, ...targets) : null,
      'annotation property or target is unresolved');
  }

  // Fourth pass: lines, using stable endpoint identities when available.
  const symmetricLineTypes = new Set([
    'EquivalentClass', 'Disjoint', 'ComplementOf',
    'SameAsIndivid', 'DifferentIndivid'
  ]);
  const endpointOnlyTypes = new Set([
    'Generalization', 'InstanceOf', 'GeneralizationProperty',
    'AssocToFork', 'GeneralizationToFork', 'Line',
    'Connector', 'linePropertyClass', 'linePropertyObject'
  ]);
  for (const e of elements) {
    if (e.type !== 'Line') continue;
    const type = typeOf(e);
    // Assertion boxes are resolved later from these connectors; defer the
    // connector identity until both assertion-box semantic keys exist.
    if (type === 'linePropertyObject') continue;
    const start = endpointKey(elementsById.get(e.startElement));
    const end = endpointKey(elementsById.get(e.endElement));
    if (!start || !end) { set(e, null, 'one or both endpoints have no semantic key'); continue; }
    if (symmetricLineTypes.has(type)) {
      set(e, diagramSemanticKey(type, ...[start, end].sort()));
    } else if (type === 'Association') {
      const fwd = iriOf(e, 'Name');
      const inv = iriOf(e, 'NameInv');
      set(e, (fwd || inv) ? diagramSemanticKey('Association', fwd || null,
        fwd ? null : inv, start, end) : null,
        'Association has neither Name nor NameInv');
    } else if (type === 'Restriction') {
      const roleRaw = valueOf(e, 'Role');
      const roleName = typeof roleRaw === 'string'
        ? roleRaw.replace(/^(?:inverse|inv)\s*\(\s*(.*?)\s*\)$/i, '$1') : null;
      const role = classAtomicNameIri(roleName, ontology.prefixes);
      const invRole = /^(?:inverse|inv)\s*\(/i.test(String(roleRaw ?? ''));
      const inverse = invRole || associationTruthy(valueOf(e, 'IsInverse'));
      // One graphical line is one restriction record. Two lines with the
      // same subject, filler and role are ambiguous until explicitly mapped.
      set(e, role ? diagramSemanticKey('Restriction', start, end, role, inverse) : null,
        'Restriction Role could not be resolved');
    } else if (type === 'LinkObject') {
      const fwd = iriOf(e, 'Property');
      const inv = iriOf(e, 'InvProperty');
      set(e, fwd || inv ? diagramSemanticKey('LinkObject', start, end, fwd, inv) : null,
        'LinkObject lacks Property / InvProperty');
    } else if (endpointOnlyTypes.has(type)) {
      // Connector orientation is irrelevant for generic Line, Connector.
      const endpoints = ['Line', 'Connector'].includes(type) ? [start, end].sort() : [start, end];
      // The two configured Line ElementTypes must not be conflated.
      set(e, diagramSemanticKey(type, ...(type === 'Line' ? [e.elementTypeId] : []), ...endpoints));
    } else {
      set(e, null, `no semantic key rule for graphical line type ${String(type)}`);
    }
  }

  // Fifth pass: assertion boxes derive their identity from connector
  // topology. A DataPropertyAssertion may have several values for the same
  // individual/property; collisions are flagged rather than matched by ID.
  for (const e of elements) {
    const type = typeOf(e);
    if (type !== 'ObjectPropertyAssertion' && type !== 'DataPropertyAssertion') continue;
    const prop = iriOf(e, 'Property');
    const incoming = [];
    const outgoing = [];
    let bad = false;
    for (const line of linksByElementId.get(e._id) || []) {
      if (typeOf(line) !== 'linePropertyObject') { bad = true; break; }
      if (line.endElement === e._id) incoming.push(endpointKey(elementsById.get(line.startElement)));
      else if (line.startElement === e._id) outgoing.push(endpointKey(elementsById.get(line.endElement)));
      else bad = true;
    }
    const hasTarget = type === 'ObjectPropertyAssertion';
    const good = !bad && prop && incoming.length === 1 && incoming[0] &&
      (hasTarget ? outgoing.length === 1 && outgoing[0] : outgoing.length === 0);
    set(e, good ? diagramSemanticKey(type, prop, incoming[0],
      hasTarget ? outgoing[0] : null) : null,
      'assertion property or connector topology is incomplete');
  }

  // Re-evaluate connector keys now that assertion boxes have identities.
  for (const e of elements) {
    if (typeOf(e) !== 'linePropertyObject') continue;
    const start = endpointKey(elementsById.get(e.startElement));
    const end = endpointKey(elementsById.get(e.endElement));
    set(e, start && end ? diagramSemanticKey('linePropertyObject', start, end) : null,
      'connector references an unresolved assertion box');
  }

  // No silent first-match: key collisions are ambiguous. Preserve the
  // candidate for diagnostics, but remove semanticKey from both records.
  const candidates = {};
  for (const e of elements) {
    const key = g(e._id)?.candidateSemanticKey;
    if (key) (candidates[key] ||= []).push(e._id);
    else if (g(e._id)?.semanticKeyStatus == null) {
      set(e, null, 'no key rule for this box type');
    }
  }
  for (const [key, ids] of Object.entries(candidates)) {
    if (ids.length === 1) {
      g(ids[0]).semanticKeyStatus = 'unique';
    } else {
      diagnostics.duplicateSemanticKeys.push({ key, elementIds: ids });
      for (const id of ids) {
        g(id).semanticKey = null;
        g(id).semanticKeyStatus = 'ambiguous';
      }
    }
  }

  // A relationship whose endpoints are ambiguous is not safe to update,
  // even when the relationship's own candidate key happens to be unique.
  // Propagate ambiguity through forks/groups/assertions and their connectors.
  const dependencies = e => {
    const type = typeOf(e);
    if (e.type === 'Line') return [e.startElement, e.endElement].filter(Boolean);
    if (['EquivalentClasses', 'DisjointClasses', 'SameAsIndivids',
         'DifferentIndivids', 'HorizontalFork', 'ObjectPropertyAssertion',
         'DataPropertyAssertion', 'Annotation'].includes(type)) {
      if (type === 'Annotation' && iriOf(e, 'Property')) return [];
      return (linksByElementId.get(e._id) || []).map(line =>
        line.startElement === e._id ? line.endElement : line.startElement)
        .filter(Boolean);
    }
    return [];
  };
  const propagated = new Set();
  let changed = true;
  while (changed) {
    changed = false;
    for (const e of elements) {
      const graphic = g(e._id);
      if (!graphic.semanticKey) continue;
      const bad = dependencies(e).find(id => !g(id)?.semanticKey);
      if (!bad) continue;
      graphic.semanticKey = null;
      graphic.semanticKeyStatus = 'dependency-unresolved';
      if (!propagated.has(e._id)) {
        diagnostics.unresolvedSemanticKeys.push({ elementId: e._id,
          type: typeOf(e) ?? null,
          reason: `dependent graphical element ${bad} has no unique semantic key` });
        propagated.add(e._id);
      }
      changed = true;
    }
  }
  const unique = {};
  for (const e of elements) {
    const graphic = g(e._id);
    if (graphic.semanticKey && graphic.semanticKeyStatus === 'unique') {
      unique[graphic.semanticKey] = e._id;
    }
  }
  ontology._semanticIndex = unique;
  ontology._elementIdsBySemanticKey = candidates;
}

// ---------------------------------------------------------------
// FIRST WORKING READERS
// ---------------------------------------------------------------

async function readNamespaces(ctx, ontology) {
  // Same spelling as the actual configured compartment: "Dafault Namespace".
  const defaultNamespace = ctx.getInput('Dafault Namespace') || 'http://owlgred.lumii.lv/web/2026#';
  if (defaultNamespace) {
    ontology.prefixes[''] = defaultNamespace;
    // The exporter uses the Default Namespace as Ontology.iri (lines 89-92).
    ontology.ontology ||= { iri: defaultNamespace, iriSource: 'defaultNamespace', annotations: [] };
  }

  for (const row of ctx.getRows('Namespaces declarations')) {
    const prefix = getNestedCompartmentInput(
      row.record, 'Namespaces declarations', ['Prefix']
    );
    const namespace = getNestedCompartmentInput(
      row.record, 'Namespaces declarations', ['Namespace']
    );
    if (prefix != null && namespace) ontology.prefixes[prefix] = namespace;
  }

  // TODO: inspect the other ontology-level annotation/configuration compartments,
  // if they are introduced into this element type in a future config.
}

// ---------------------------------------------------------------
// Class reader helpers
// ---------------------------------------------------------------
const OWLGRED_RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const OWLGRED_RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const OWLGRED_OWL = 'http://www.w3.org/2002/07/owl#';
const OWLGRED_XSD = 'http://www.w3.org/2001/XMLSchema#';

const OWLGRED_BUILTIN_PREFIXES = {
  rdf: OWLGRED_RDF,
  rdfs: OWLGRED_RDFS,
  owl: OWLGRED_OWL,
  xsd: OWLGRED_XSD
};

// OWLGrEd stores both simple names and text Manchester expressions in
// the Class multiField compartments. A complex expression is NOT an IRI.
function classAtomicNameIri(value, prefixes) {
  if (typeof value !== 'string') return null;
  const name = value.trim();
  if (!name) return null;
  if (/^<[^<>\s]+>$/.test(name)) return name.slice(1, -1);
  if (/^(?:https?:\/\/|urn:)[^\s<>]+$/i.test(name)) return name;
  if (name === 'Thing' || name === 'owl:Thing') return OWLGRED_OWL + 'Thing';
  if (name === 'Nothing' || name === 'owl:Nothing') return OWLGRED_OWL + 'Nothing';
  if (!/^(?:[a-zA-Z_][\w.-]*:|:)?[a-zA-Z_][\w.-]*$/.test(name)) return null;
  return expandOWLGrEdName(name, { ...OWLGRED_BUILTIN_PREFIXES, ...prefixes });
}

function classAnnotationIri(name, prefixes) {
  if (typeof name !== 'string' || !name.trim()) return null;
  const raw = name.trim();
  return standardAnnotationIri(raw) || classAtomicNameIri(raw, prefixes);
}

// The input is the user's unformatted value; `value` can include prefixes,
// quotes, and separators added by the compartment style.
function classCell(node) {
  if (node == null) return null;
  if (typeof node !== 'object') return node;
  return node.input ?? node.value ?? null;
}

function classRowNode(row, compartmentName) {
  return row.record?.subCompartments?.[compartmentName]?.[compartmentName] ?? null;
}

function classRowField(row, compartmentName, fieldName) {
  const parent = classRowNode(row, compartmentName);
  return classCell(parent?.[fieldName]);
}

function classRows(ctx, name, fieldName) {
  return ctx.getRows(name).map(row => classRowField(row, name, fieldName));
}

function classParseJSON(value, ctx, diagnostics, compartmentName) {
  if (value == null || value === '') return [];
  if (Array.isArray(value)) return value;
  if (typeof value !== 'string') return [];
  try {
    const result = JSON.parse(value);
    return Array.isArray(result) ? result : [];
  } catch {
    diagnostics.pending.push({
      type: 'Class', elementId: ctx.element._id,
      compartment: compartmentName, reason: 'invalid nested JSON'
    });
    return [];
  }
}

function classAddUnique(target, item) {
  if (!target.includes(item)) target.push(item);
}

function classAddAnnotation(target, propertyName, value, language, ontology, ctx, diagnostics) {
  if (propertyName == null || value == null || String(value) === '') return;
  const p = classAnnotationIri(String(propertyName), ontology.prefixes);
  if (!p) {
    diagnostics.pending.push({ type: ctx.typeName, elementId: ctx.element._id,
      reason: `unresolved annotation property: ${propertyName}` });
    return;
  }
  const lang = typeof language === 'string' ? language.trim().replace(/^@/, '') : '';
  // Keep rdfs:label as a normal annotation: no separate `label` field.
  const ann = { p, v: String(value), lang: lang || null,
    dt: lang ? OWLGRED_RDF + 'langString' : OWLGRED_XSD + 'string' };
  if (!target.some(a => a.p === ann.p && a.v === ann.v &&
      (a.lang || null) === ann.lang)) target.push(ann);
}

// Text compartments contain either a named class or a Manchester expression.
// saveOntologyN3 stores those in separate arrays, e.g. superClasses versus
// superClassExpressions. Never put Manchester syntax into a named IRI array.
function classReadRelationships(ctx, ontology, cls, diagnostics, compartmentName,
    fieldName, iriFieldName, expressionFieldName) {
  for (const value of classRows(ctx, compartmentName, fieldName)) {
    if (typeof value !== 'string' || !value.trim()) continue;
    const iri = classAtomicNameIri(value, ontology.prefixes);
    if (iri) {
      classAddUnique(cls[iriFieldName], iri);
      if (iriFieldName === 'equivalentClasses' && iri !== cls.iri)
        ontology._namedEquivalentClassRows.push([cls.iri, iri]);
    } else {
      const expr = value.trim();
      classAddUnique((cls[expressionFieldName] ||= []), expr);
      // The expression is retained as text, not parsed back into OWL/RDF here.
    }
  }
}

function classReadKeys(ctx, ontology, cls, diagnostics) {
  const owner = {iri:cls.iri,elementId:ctx.element._id,rows:[]};
  ontology._classKeyOwners.push(owner);
  for (const row of ctx.getRows('Keys')) {
    const cells = classRowNode(row,'Keys');
    const cell = cells?.Key;
    const extraFields = Object.keys(cells ?? {}).some(name=>name!=='Key');
    if (!extraFields && !cell?.input && !cell?.value && !(row.record.input || row.record.value)) continue;
    const key = decodeClassKeyCell(cell,name=>classAtomicNameIri(name,ontology.prefixes));
    if (!key || extraFields) {
      owner.ambiguous = true;
      diagnostics.pending.push({type:'Class',elementId:ctx.element._id,
        compartment:'Keys',reason:'Cannot resolve the complete Key row'});
      continue;
    }
    const items = key.map(({iri,inverse})=>({iri,inverse,
      kind:inverse ? 'object' : ontology.isDataProp.has(iri) ? 'data' : ontology.isObjectProp.has(iri) ? 'object' : null}));
    owner.rows.push({compartmentId:row.record._id,items});
    if (!cls.keys.some(other=>classKeyIdentity(other)===classKeyIdentity(items))) cls.keys.push(items);
  }
}

function classReadAttributes(ctx, ontology, cls, diagnostics) {
  for (const row of ctx.getRows('Attributes')) {
    const name = classRowField(row, 'Attributes', 'Name');
    if (typeof name !== 'string' || !name.trim()) continue;
    const iri = classAtomicNameIri(name, ontology.prefixes);
    if (!iri) {
      diagnostics.pending.push({ type: 'Class', elementId: ctx.element._id,
        compartment: 'Attributes', reason: `unresolved attribute: ${name}` });
      continue;
    }

    const storedType = classRowField(row, 'Attributes', 'Type');
    const typeName = typeof storedType==='string' ? storedType.trim() : storedType;
    const rangeIri = readNamedDatatypeIri(typeName,ontology.prefixes);
    const isScheme = ontology._classifierSchemes?.has(rangeIri);
    const rangeExpression = !rangeIri && isAnonymousAttributeDataRange(typeName,ontology)
      ? typeName.trim() : null;

    let kind;
    if (rangeExpression || isKnownReadDatatype(rangeIri,ontology)) {
      kind = 'data';
    } else if (rangeIri && (isScheme || ctx.knownClassIris?.has(rangeIri) || ontology.classes[rangeIri])) {
      kind = 'object';
    } else if (!typeName) {
      // OWLGrEd's existing exporter defaults to Data when Type is empty.
      kind = 'data';
    } else {
      diagnostics.pending.push({ type: 'Class', elementId: ctx.element._id,
        compartment: 'Attributes', reason: `cannot classify attribute ${name} with type ${typeName}` });
      continue;
    }

    const bucket = kind === 'data' ? ontology.dataProperties : ontology.objectProperties;
    const field = kind === 'data' ? cls.dataProperties : cls.objectProperties;
    classAddUnique(field, iri);
    const prop = bucket[iri] ||= {
      iri, prefixed: name, annotations: [],
      kind: kind === 'data' ? 'DatatypeProperty' : 'ObjectProperty',
      domain: [], range: [], characteristics: {},
      superProperties: [], equivalentProperties: [], disjointProperties: [],
      Qualifiers: [],
      ...(kind === 'object' ? { inverseOf: [], propertyChains: [] } : {})
    };
    classAddUnique(prop.domain, cls.iri);
    if (isScheme) {
      classAddUnique(prop.range, 'http://www.w3.org/2004/02/skos/core#Concept');
      classAddUnique((cls.superClassExpressions ||= []),
        `${name} only (skos:Concept and skos:inScheme value ${typeName})`);
    } else if (rangeIri) classAddUnique(prop.range, rangeIri);
    if (rangeExpression) prop.rangeExpression ??= rangeExpression;
    if (kind === 'data') ontology.isDataProp.add(iri);
    else ontology.isObjectProp.add(iri);

    if (classRowField(row, 'Attributes', 'IsFunctional') === true ||
        classRowField(row, 'Attributes', 'IsFunctional') === 'true') {
      prop.characteristics.FunctionalProperty = true;
    }

    const multiplicity = classRowField(row, 'Attributes', 'Multiplicity');
    if (multiplicity != null && String(multiplicity).trim()) {
      // Preserved for now; turning it into OWL cardinality restrictions
      // requires a separate inverse of formatCardinalityRange().
      prop.multiplicity = String(multiplicity).trim();
      diagnostics.pending.push({ type: 'Class', elementId: ctx.element._id,
        compartment: 'Attributes', reason: `multiplicity on ${name} needs restriction reconstruction` });
    }

    // The nested INPUT contains JSON (e.g. [{name:"super",value:"n0:parent",...}]).
    // The nested VALUE is display text, often wrapped with { } by the
    // CompartmentType's prefix/suffix. The exporter also JSON.parse()s input.
    for (const [compartment, propField] of [
      ['SuperProperties', 'superProperties'],
      ['EquivalentProperties', 'equivalentProperties'],
      ['DisjointProperties', 'disjointProperties']
    ]) {
      const node = classRowNode(row, 'Attributes')?.[compartment];
      const owner = {
        bucket:kind==='data' ? 'dataProperties' : 'objectProperties',field:propField,
        propertyIri:iri,classIri:cls.iri,elementId:ctx.element._id,compartmentId:row.record._id,
        representation:'attribute',references:[],fieldPresent:!!node
      };
      const candidates = [];
      ontology._propertyRelationOwners.push(owner);
      for (const raw of [node?.input,node?.value]) {
        try {
          const parsed = Array.isArray(raw) ? raw : JSON.parse(raw);
          if (Array.isArray(parsed)) candidates.push(parsed);
        } catch { /* The other cell may contain JSON while this one is display text. */ }
      }
      if (candidates.length===2 && JSON.stringify(candidates[0])!==JSON.stringify(candidates[1]) ||
          !candidates.length && (node?.input || node?.value)) owner.ambiguous=true;
      const parsed = candidates[0] ?? [];

      for (const entry of parsed) {
        // Importer serializes the bare prefixed name into `value`;
        // `input` is the decorated display text (⊆ / ≡ / ⟂).
        const propertyName = typeof entry === 'string'
          ? entry
          : (entry?.value ?? entry?.input);
        const other = classAtomicNameIri(propertyName, ontology.prefixes);
        if (other) {
          classAddUnique(prop[propField], other);
          owner.references.push(other);
        } else {
          owner.ambiguous=true;
          if (propertyName == null || !String(propertyName).trim()) continue;
          diagnostics.pending.push({
            type: 'Class',
            elementId: ctx.element._id,
            compartment: `Attributes.${compartment}`,
            reason: `unresolved property reference: ${propertyName}`
          });
        }
      }
      if (new Set(owner.references).size!==owner.references.length) owner.ambiguous=true;
    }

    // Attribute annotations use JSON in a nested cell, but the storage side
    // depends on the editor path: manual edits typically put JSON in input
    // and formatted text in value. Older import paths may differ. Never
    // attempt to JSON.parse formatted display text while valid JSON exists.
    const annotationNode = classRowNode(row, 'Attributes')?.Annotation;
    const annotationCandidates = [];
    for (const raw of [annotationNode?.input, annotationNode?.value]) {
      let decoded = null;
      if (Array.isArray(raw)) decoded = raw;
      else if (typeof raw === 'string') {
        try {
          const parsed = JSON.parse(raw);
          if (Array.isArray(parsed)) decoded = parsed;
        } catch { /* May be formatted display text, not JSON. */ }
      }
      if (decoded) annotationCandidates.push(decoded);
    }
    let attributeAnnotations;
    if (annotationCandidates.length > 1 &&
        JSON.stringify(annotationCandidates[0]) !== JSON.stringify(annotationCandidates[1])) {
      diagnostics.pending.push({type:'Class',elementId:ctx.element._id,
        compartment:'Attributes.Annotation',
        reason:'conflicting JSON in nested input and value'});
      attributeAnnotations = [];
    } else if (annotationCandidates.length) {
      attributeAnnotations = annotationCandidates[0];
    } else {
      // Preserve the existing diagnostic for malformed, nonempty storage.
      attributeAnnotations = classParseJSON(
        annotationNode?.input || annotationNode?.value,
        ctx, diagnostics, 'Attributes.Annotation'
      );
    }
    for (const a of attributeAnnotations) {
      classAddAnnotation(prop.annotations,
        a?.annotationType ?? a?.AnnotationType,
        a?.value ?? a?.Value,
        a?.language ?? a?.Language,
        ontology, ctx, diagnostics);
    }
  }
}

async function readClass(ctx, ontology, diagnostics) {
  const name = ctx.getInput('Name') ?? ctx.getValue('Name');
  // Anonymous boxes have an expression as their identity; handle later.
  if (!name) {
    diagnostics.pending.push({ type: 'Class', elementId: ctx.element._id,
      reason: 'anonymous class needs expression matching' });
    return;
  }
  const iri = classAtomicNameIri(name, ontology.prefixes);
  if (!iri) {
    diagnostics.pending.push({ type: 'Class', elementId: ctx.element._id,
      reason: `cannot resolve Class name or it is an expression: ${name}` });
    return;
  }

  // Keep only the schema fields we need; no separate label.
  const cls = ontology.classes[iri] ||= {
    iri, prefixed: name, annotations: [], kind: 'Class',
    superClasses: [], equivalentClasses: [], disjointWith: [],
    instances: [], dataProperties: [], objectProperties: [],
    restrictions: [], keys: [], complementOf: []
  };

  // Special Comment compartment becomes a regular rdfs:comment annotation.
  classAddAnnotation(cls.annotations, 'comment', ctx.getInput('Comment'), null,
    ontology, ctx, diagnostics);

  for (const row of ctx.getRows('Annotation')) {
    classAddAnnotation(cls.annotations,
      classRowField(row, 'Annotation', 'AnnotationType'),
      classRowField(row, 'Annotation', 'Value'),
      classRowField(row, 'Annotation', 'Language'),
      ontology, ctx, diagnostics);
  }

  classReadRelationships(ctx, ontology, cls, diagnostics,
    'SuperClasses', 'SuperClass', 'superClasses', 'superClassExpressions');
  classReadRelationships(ctx, ontology, cls, diagnostics,
    'EquivalentClasses', 'EquivalentClass', 'equivalentClasses', 'equivalentClassExpressions');
  classReadRelationships(ctx, ontology, cls, diagnostics,
    'DisjointClasses', 'DisjointClass', 'disjointWith', 'disjointClassExpressions');

  classReadAttributes(ctx, ontology, cls, diagnostics);
  classReadKeys(ctx, ontology, cls, diagnostics);

  for (const name of classRows(ctx, 'Individuals', 'Individual')) {
    const individualIri = classAtomicNameIri(name, ontology.prefixes);
    if (individualIri) classAddUnique(cls.instances, individualIri);
    else if (name) diagnostics.pending.push({ type: 'Class', elementId: ctx.element._id,
      compartment: 'Individuals', reason: `unresolved individual: ${name}` });
  }

  // Class links (Generalization, EquivalentClass, Disjoint, ComplementOf,
  // Restriction, InstanceOf, etc.) will add the rest in their own handlers.
  // Never treat a missing graphical link as an empty ontology relationship.
}

// ---------------------------------------------------------------
// Graphical subclass relationships
// ---------------------------------------------------------------

// Names belong to the *Class box*, not to the Generalization/HorizontalFork.
// A Class box can be unnamed and use EquivalentClasses as its expression,
// as in the OWLGrEd exporter. We only return a concrete IRI here; handling
// anonymous class expressions will be a separate step.
function classIriFromGraphicalElement(element, ctx, ontology, diagnostics, sourceId) {
  if (!element) return null;
  const type = ctx.elementTypesById.get(element.elementTypeId);
  if (type?.name !== 'Class' || element.type !== 'Box') {
    diagnostics.pending.push({ type: ctx.typeName, elementId: sourceId,
      reason: `expected Class endpoint, got ${type?.name || 'unknown'} (${element._id})` });
    return null;
  }

  const rawCompartments = ctx.compartmentsByElementId.get(element._id) || [];
  const nameCompartment = rawCompartments.find(c =>
    ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === 'Name');
  const name = nameCompartment?.input ?? nameCompartment?.value;
  const iri = classAtomicNameIri(name, ontology.prefixes);
  if (!iri) {
    diagnostics.pending.push({ type: ctx.typeName, elementId: sourceId,
      reason: `cannot resolve named Class endpoint ${element._id}: ${name || 'anonymous'}` });
    return null;
  }
  // Only return a class that the Class reader actually reconstructed.
  if (!ontology.classes[iri]) {
    diagnostics.pending.push({ type: ctx.typeName, elementId: sourceId,
      reason: `Class endpoint ${iri} has no reconstructed Class record` });
    return null;
  }
  return iri;
}

function forkLinkFlag(line, compartmentName, ctx) {
  const rawCompartments = ctx.compartmentsByElementId.get(line._id) || [];
  const match = rawCompartments.find(c =>
    ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === compartmentName);
  const value = match?.input ?? match?.value;
  return value === true || value === 1 ||
    (typeof value === 'string' && value.trim().toLowerCase() === 'true');
}

function otherForkEndpoint(line, forkId, ctx, diagnostics) {
  const otherId = line.startElement === forkId ? line.endElement :
    line.endElement === forkId ? line.startElement : null;
  if (!otherId) {
    diagnostics.pending.push({ type: 'HorizontalFork', elementId: forkId,
      reason: `line ${line._id} does not connect to this fork` });
    return null;
  }
  const element = ctx.elementsById.get(otherId);
  if (!element) diagnostics.pending.push({ type: 'HorizontalFork', elementId: forkId,
    reason: `line ${line._id} points to missing element ${otherId}` });
  return element ?? null;
}

// Direct Generalization: startElement = subclass, endElement = superclass.
async function readGeneralization(ctx, ontology, diagnostics) {
  const subIri = classIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, ctx.element._id);
  const superIri = classIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, ctx.element._id);
  if (subIri && superIri) {
    classAddUnique(ontology.classes[subIri].superClasses, superIri);
  }
}

// HorizontalFork is itself an empty box. Its semantics come from its links:
//   Class(sub) --AssocToFork--> HorizontalFork
//   HorizontalFork --GeneralizationToFork--> Class(super)
// Flags Disjoint and Complete are on GeneralizationToFork, not HorizontalFork.
async function readHorizontalFork(ctx, ontology, diagnostics) {
  const forkId = ctx.element._id;
  const links = ctx.linksByElementId.get(forkId) || [];
  const subclassLinks = [];
  const superclassLinks = [];

  for (const line of links) {
    const type = ctx.elementTypesById.get(line.elementTypeId)?.name;
    if (type === 'AssocToFork') subclassLinks.push(line);
    else if (type === 'GeneralizationToFork') superclassLinks.push(line);
  }

  if (superclassLinks.length !== 1 || subclassLinks.length === 0) {
    diagnostics.pending.push({ type: 'HorizontalFork', elementId: forkId,
      reason: `expected one GeneralizationToFork and at least one AssocToFork; got ${superclassLinks.length} and ${subclassLinks.length}` });
    return;
  }

  const parentLine = superclassLinks[0];
  const superElement = otherForkEndpoint(parentLine, forkId, ctx, diagnostics);
  const superIri = classIriFromGraphicalElement(
    superElement, ctx, ontology, diagnostics, forkId);
  if (!superIri) return;

  const children = [];
  for (const line of subclassLinks) {
    const subElement = otherForkEndpoint(line, forkId, ctx, diagnostics);
    const subIri = classIriFromGraphicalElement(
      subElement, ctx, ontology, diagnostics, forkId);
    if (subIri && !children.includes(subIri)) children.push(subIri);
  }
  if (!children.length) return;

  // The fork represents one SubClassOf axiom per connected subclass.
  for (const subIri of children) {
    classAddUnique(ontology.classes[subIri].superClasses, superIri);
  }

  const disjoint = forkLinkFlag(parentLine, 'Disjoint', ctx);
  const complete = forkLinkFlag(parentLine, 'Complete', ctx);
  (ontology._forkDefinitions ||= []).push({superclassIri:superIri,members:[...children].sort(),
    forkId,parentLineId:parentLine._id,disjoint,complete,
    ambiguous:parentLine.startElement!==forkId || children.length!==subclassLinks.length ||
      links.length!==subclassLinks.length+1 || children.includes(superIri)});
  if (children.length < 2) return;

  if (disjoint) {
    (ontology._disjointForkGroups ||= []).push([...children].sort());
    // saveOntologyN3() uses disjointWith for binary disjointness,
    // and allDisjointClasses for groups with more than two members.
    if (children.length === 2) {
      // saveOntologyN3() records owl:disjointWith on the RDF triple's
      // subject (not automatically on both sides). The exporter uses the
      // first subclass as the first argument of DisjointClasses(A B).
      classAddUnique(ontology.classes[children[0]].disjointWith, children[1]);
    } else {
      const group = [...children];
      const sortedGroup = [...group].sort();
      if (!ontology.allDisjointClasses.some(existing =>
        Array.isArray(existing) && existing.length === group.length &&
        [...existing].sort().every((iri, i) => iri === sortedGroup[i]))) {
        ontology.allDisjointClasses.push(group);
      }
    }
  }

  if (complete) {
    // EquivalentClasses(SuperClass, ObjectUnionOf(SubClass1, ...)).
    // Save the Manchester expression, as saveOntologyN3() does for a
    // named class equivalent to an OWL union expression.
    const nameForIri = iri => ontology.classes[iri]?.prefixed || iri;
    const expression = children.map(nameForIri).join(' or ');
    classAddUnique(
      (ontology.classes[superIri].equivalentClassExpressions ||= []),
      expression
    );
  }
}

// These lines have no independent semantic axioms. They are read together
// with HorizontalFork to avoid double-counting subclass relationships.
async function readForkConnection() {}

// ---------------------------------------------------------------
// Association reader
// ---------------------------------------------------------------

const ASSOCIATION_CHARACTERISTICS = [
  ['Functional', 'FunctionalProperty'],
  ['InverseFunctional', 'InverseFunctionalProperty'],
  ['Transitive', 'TransitiveProperty'],
  ['Symmetric', 'SymmetricProperty'],
  ['Asymmetric', 'AsymmetricProperty'],
  ['Reflexive', 'ReflexiveProperty'],
  ['Irreflexive', 'IrreflexiveProperty']
];

function associationTruthy(value) {
  return value === true || value === 1 ||
    (typeof value === 'string' && (value.trim().toLowerCase() === 'true' || value.trim() === '1'));
}

function associationPending(ctx, diagnostics, compartment, reason) {
  diagnostics.pending.push({
    type: ctx.typeName, elementId: ctx.element._id, compartment, reason
  });
}

// Some graphical properties have already been discovered in Class.Attributes.
// Keep their previously reconstructed fields; never replace the property.
function associationEnsureProperty(ontology, iri, prefixed) {
  const prop = ontology.objectProperties[iri] ||= {
    iri,
    prefixed,
    annotations: [],
    kind: 'ObjectProperty',
    domain: [], range: [], characteristics: {},
    superProperties: [], equivalentProperties: [], disjointProperties: [],
    inverseOf: [], propertyChains: [], Qualifiers: []
  };
  prop.domain ||= [];
  prop.range ||= [];
  prop.characteristics ||= {};
  prop.annotations ||= [];
  prop.superProperties ||= [];
  prop.equivalentProperties ||= [];
  prop.disjointProperties ||= [];
  prop.inverseOf ||= [];
  prop.propertyChains ||= [];
  prop.Qualifiers ||= [];
  ontology.isObjectProp.add(iri);
  return prop;
}

function associationReadRelations(ctx, ontology, prop, diagnostics, suffix, endpoints) {
  for (const [compartment, childName, field] of [
    ['SuperProperties', 'SuperProperty', 'superProperties'],
    ['EquivalentProperties', 'EquivalentProperty', 'equivalentProperties'],
    ['DisjointProperties', 'DisjointProperty', 'disjointProperties']
  ]) {
    const fullCompartment = compartment + suffix;
    const owner = {
      bucket:ctx.typeName==='DataProperty' ? 'dataProperties' : 'objectProperties',field,
      propertyIri:prop.iri,elementId:ctx.element._id,references:[],
      ...(endpoints ? {representation:'association',role:suffix ? 'NameInv' : 'Name',...endpoints} :
        {representation:'standalone'})
    };
    ontology._propertyRelationOwners.push(owner);
    for (const row of ctx.getRows(fullCompartment)) {
      const raw = classRowField(row, fullCompartment, childName);
      if (raw == null || String(raw).trim() === '') {
        if (String(row.record.input ?? '').trim() || String(row.record.value ?? '').trim())
          owner.ambiguous=true;
        continue;
      }
      const iri = classAtomicNameIri(raw, ontology.prefixes);
      if (iri) {
        classAddUnique(prop[field], iri);
        owner.references.push(iri);
      } else {
        owner.ambiguous=true;
        associationPending(ctx, diagnostics, fullCompartment,`unresolved property reference: ${raw}`);
      }
    }
    if (new Set(owner.references).size!==owner.references.length) owner.ambiguous=true;
  }
}

function associationReadAnnotations(ctx, ontology, prop, diagnostics, suffix) {
  const name = 'Annotation' + suffix;
  for (const row of ctx.getRows(name)) {
    const type = classRowField(row, name, 'AnnotationType');
    const value = classRowField(row, name, 'Value');
    const language = classRowField(row, name, 'Language');
    if (type == null || value == null || String(value) === '') continue;
    const iri = classAnnotationIri(String(type), ontology.prefixes);
    if (!iri) {
      associationPending(ctx, diagnostics, name, `unresolved annotation property: ${type}`);
      continue;
    }
    const lang = typeof language === 'string' ? language.trim().replace(/^@/, '') : '';
    const ann = {
      p: iri, v: String(value), lang: lang || null,
      dt: lang ? OWLGRED_RDF + 'langString' : OWLGRED_XSD + 'string'
    };
    if (!prop.annotations.some(a => a.p === ann.p && a.v === ann.v &&
      (a.lang || null) === ann.lang && a.dt === ann.dt)) {
      prop.annotations.push(ann);
    }
  }
}

function associationReadCharacteristicFlags(ctx, prop, suffix) {
  for (const [compartment, characteristic] of ASSOCIATION_CHARACTERISTICS) {
    if (associationTruthy(ctx.getInput(compartment + suffix) ??
      ctx.getValue(compartment + suffix))) {
      prop.characteristics[characteristic] = true;
    }
  }
}

// readExistingDiagram().getRows() exposes the original nested Compartment
// records. Each PropertyChains row stores JSON in PropertyChain.value in
// visualizeOntology(); PropertyChain.input may be formatted text such as
// "inv(:worksFor) o :hasPart". Do not JSON.parse that display text.
function associationReadChains(ctx, ontology, prop, diagnostics, suffix, endpoints) {
  const compartment = 'PropertyChains' + suffix;
  const owner = {propertyIri:prop.iri,elementId:ctx.element._id,compartment,
    ...(endpoints ? {role:suffix ? 'NameInv' : 'Name',...endpoints} : {role:'ObjectProperty'}),chains:[]};
  ontology._propertyChainOwners.push(owner);
  for (const row of ctx.getRows(compartment)) {
    const cells = classRowNode(row,compartment);
    const cell = cells?.PropertyChain;
    const extraFields = Object.keys(cells ?? {}).some(name=>name!=='PropertyChain');
    if (!extraFields && !cell?.input && !cell?.value && !(row.record.input || row.record.value)) continue;
    const chain = decodePropertyChainCell(cell,name=>classAtomicNameIri(name,ontology.prefixes));
    if (!chain || extraFields) {
      owner.ambiguous = true;
      associationPending(ctx,diagnostics,compartment,'Cannot resolve the complete PropertyChain row');
      continue;
    }
    owner.chains.push(chain);
    const identity = propertyChainIdentity(chain);
    if (!prop.propertyChains.some(other=>propertyChainIdentity(other)===identity)) prop.propertyChains.push(chain);
    for (const entry of chain) associationEnsureProperty(ontology,entry.iri,entry.iri);
  }
}

// Association multiplicity belongs to the graphical Association, not to a
// graphical Restriction line. Keep it on the property for later comparison;
// only readRestriction() is allowed to populate Class.restrictions.
function associationReadMultiplicity(ctx, ontology, prop, sourceIri, targetIri,
    diagnostics, suffix) {
  const compartment = 'Multiplicity' + suffix;
  const raw = ctx.getInput(compartment) ?? ctx.getValue(compartment);
  if (raw == null || String(raw).trim() === '') return;

  const value = String(raw).trim().replace(/^\[\s*(.*?)\s*\]$/, '$1').trim();
  if (!value) return;

  // This is a graphical field. Do not synthesize OWL restriction objects.
  prop.multiplicity = value;
}
async function readAssociation(ctx, ontology, diagnostics) {
  const forwardName = ctx.getInput('Name') ?? ctx.getValue('Name');
  const inverseName = ctx.getInput('NameInv') ?? ctx.getValue('NameInv');
  if (!String(forwardName || '').trim() && !String(inverseName || '').trim()) {
    associationPending(ctx, diagnostics, 'Name', 'both Name and NameInv are empty');
    return;
  }

  const sourceIri = classIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, ctx.element._id);
  const targetIri = classIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, ctx.element._id);
  if (!sourceIri || !targetIri) {
    // Do not invent a domain/range if the link targets an anonymous/non-Class
    // endpoint; preserve the property and report the missing relationship.
    associationPending(ctx, diagnostics, 'endpoints',
      'domain or range is not a resolved named Class');
  }

  const readSide = (rawName, suffix, domain, range) => {
    if (typeof rawName !== 'string' || !rawName.trim()) return null;
    const name = rawName.trim();
    const iri = classAtomicNameIri(name, ontology.prefixes);
    if (!iri) {
      associationPending(ctx, diagnostics, 'Name' + suffix, `unresolved property IRI: ${name}`);
      return null;
    }
    const prop = associationEnsureProperty(ontology, iri, name);
    if (domain) {
      classAddUnique(prop.domain, domain);
      classAddUnique(ontology.classes[domain].objectProperties, iri);
    }
    if (range) {
      classAddUnique(prop.range, range);
      // saveOntologyN3() associates a property with both its domain
      // and range Class records, so the reconstruction does too.
      classAddUnique(ontology.classes[range].objectProperties, iri);
    }
    associationReadCharacteristicFlags(ctx, prop, suffix);
    associationReadRelations(ctx, ontology, prop, diagnostics, suffix,{domainIri:domain,rangeIri:range});
    associationReadAnnotations(ctx, ontology, prop, diagnostics, suffix);
    associationReadChains(ctx, ontology, prop, diagnostics, suffix,{domainIri:domain,rangeIri:range});
    associationReadMultiplicity(ctx, ontology, prop, domain, range, diagnostics, suffix);
    return prop;
  };

  const forward = readSide(forwardName, '', sourceIri, targetIri);
  const inverse = readSide(inverseName, 'Inv', targetIri, sourceIri);
  if (forward && inverse) {
    classAddUnique(forward.inverseOf, inverse.iri);
    classAddUnique(inverse.inverseOf, forward.iri);
    ontology._inverseAssociationOwners.push({
      elementId:ctx.element._id,forwardIri:forward.iri,inverseIri:inverse.iri,domainIri:sourceIri,rangeIri:targetIri
    });
  }
}

// ---------------------------------------------------------------
// Standalone ObjectProperty box and its linePropertyClass connectors.
//
//   Class -> ObjectProperty  = rdfs:domain
//   ObjectProperty -> Class  = rdfs:range
//
// Do not interpret the line's visual arrow style as its RDF direction:
// the startElement / endElement element IDs are authoritative here.
// Reading is split between the ObjectProperty box (properties/compartments)
// and linePropertyClass (endpoints). All Class boxes are read first.
// ---------------------------------------------------------------

function objectPropertyPending(ctx, diagnostics, compartment, reason) {
  diagnostics.pending.push({
    type: ctx.typeName, elementId: ctx.element._id, compartment, reason
  });
}

function objectPropertyAddClassLink(ontology, prop, classIri, side) {
  classAddUnique(prop[side], classIri);
  const cls = ontology.classes[classIri];
  if (cls) classAddUnique(cls.objectProperties, prop.iri);
}

function objectPropertyReadTextDomainRange(ctx, ontology, prop, diagnostics) {
  for (const [compartment, field] of [
    ['Domain', 'domain'], ['Range', 'range']
  ]) {
    const raw = ctx.getInput(compartment) ?? ctx.getValue(compartment);
    if (typeof raw !== 'string' || !raw.trim()) continue;
    const iri = classAtomicNameIri(raw, ontology.prefixes);
    if (iri) {
      objectPropertyAddClassLink(ontology, prop, iri, field);
      if (!ontology.classes[iri]) {
        // The named class may be external and need not have a Class box.
        objectPropertyPending(ctx, diagnostics, compartment,
          `named ${field} has no corresponding Class box: ${raw}`);
      }
    } else {
      // OWLGrEd can store Manchester class expressions in these fields;
      // an expression must NOT be mistaken for a named Class IRI.
      classAddUnique((prop[field + 'Expressions'] ||= []), raw.trim());
      objectPropertyPending(ctx, diagnostics, compartment,
        `class expression retained as text (parsing TODO): ${raw}`);
    }
  }
}

function objectPropertyReadQualifiers(ctx, ontology, prop, diagnostics) {
  // Qualifiers -> Qualifiers -> { Property, Type, Multiplicity }.
  // saveOntologyN3() stores {Property, Type, Multiplicity, _iri}.
  for (const row of ctx.getRows('Qualifiers')) {
    const propertyName = classRowField(row, 'Qualifiers', 'Property');
    const typeName = classRowField(row, 'Qualifiers', 'Type');
    const multiplicity = classRowField(row, 'Qualifiers', 'Multiplicity');
    if (typeof propertyName !== 'string' || !propertyName.trim()) {
      // Ignore empty editor-created multiField rows.
      if (typeName != null || multiplicity != null) {
        objectPropertyPending(ctx, diagnostics, 'Qualifiers',
          'qualifier has Type/Multiplicity but no Property name');
      }
      continue;
    }
    const iri = classAtomicNameIri(propertyName, ontology.prefixes);
    if (!iri) {
      objectPropertyPending(ctx, diagnostics, 'Qualifiers',
        `cannot resolve qualifier property: ${propertyName}`);
      continue;
    }
    const record = {
      Property: propertyName.trim(),
      Type: typeof typeName === 'string' && typeName.trim()
        ? typeName.trim() : null,
      Multiplicity: multiplicity != null && String(multiplicity).trim()
        ? String(multiplicity).trim().replace(/^\[\s*(.*?)\s*\]$/, '$1') : null,
      _iri: iri
    };
    const existing = prop.Qualifiers.find(x => x._iri === iri);
    if (!existing) prop.Qualifiers.push(record);
    else if (existing.Type !== record.Type ||
      existing.Multiplicity !== record.Multiplicity) {
      objectPropertyPending(ctx, diagnostics, 'Qualifiers',
        `conflicting qualifier rows for ${propertyName}`);
    }
  }
}

async function readObjectProperty(ctx, ontology, diagnostics) {
  const { iri, name } = readResolvedBoxName(ctx, ontology, diagnostics);
  if (!iri) return;

  // Reuse an ObjectProperty record already created from Class.Attributes,
  // Association, Restriction, or a property-chain reference.
  const prop = associationEnsureProperty(ontology, iri, name.trim());
  if (!prop.prefixed || prop.prefixed === prop.iri) prop.prefixed = name.trim();

  objectPropertyReadTextDomainRange(ctx, ontology, prop, diagnostics);
  associationReadCharacteristicFlags(ctx, prop, '');
  associationReadRelations(ctx, ontology, prop, diagnostics, '');
  readElementAnnotationRows(ctx, ontology, prop.annotations, diagnostics);
  associationReadChains(ctx, ontology, prop, diagnostics, '');
  associationReadMultiplicity(ctx, ontology, prop, null, null, diagnostics, '');
  objectPropertyReadQualifiers(ctx, ontology, prop, diagnostics);

  // HorizontalLine14/15/16/17/18/27: graphical separators, no OWL axiom.
}

async function readLinePropertyClass(ctx, ontology, diagnostics) {
  const start = ctx.startElement;
  const end = ctx.endElement;
  const startName = start && ctx.elementTypesById.get(start.elementTypeId)?.name;
  const endName = end && ctx.elementTypesById.get(end.elementTypeId)?.name;

  if (!start || !end) {
    objectPropertyPending(ctx, diagnostics, 'endpoints',
      'linePropertyClass is missing a start or end element');
    return;
  }

  // Dispatch DataProperty connectors to their own reader.
  if (startName === 'DataProperty' || endName === 'DataProperty') {
    await readDataPropertyClassLink(ctx, ontology, diagnostics, startName, endName);
    return;
  }

  let propertyBox;
  let classBox;
  let side;
  if (startName === 'Class' && endName === 'ObjectProperty') {
    // Class -> ObjectProperty means domain.
    propertyBox = end;
    classBox = start;
    side = 'domain';
  } else if (startName === 'ObjectProperty' && endName === 'Class') {
    // ObjectProperty -> Class means range.
    propertyBox = start;
    classBox = end;
    side = 'range';
  } else {
    objectPropertyPending(ctx, diagnostics, 'endpoints',
      `unsupported linePropertyClass endpoints: ${startName} -> ${endName}`);
    return;
  }

  const propertyCompartments = ctx.compartmentsByElementId.get(propertyBox._id) || [];
  const nameCompartment = propertyCompartments.find(c =>
    ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === 'Name');
  const propertyName = nameCompartment?.input ?? nameCompartment?.value;
  const propertyIri = classAtomicNameIri(propertyName, ontology.prefixes);
  if (!propertyIri || !ontology.objectProperties[propertyIri]) {
    objectPropertyPending(ctx, diagnostics, 'endpoints',
      `ObjectProperty box has no reconstructed property: ${String(propertyName)}`);
    return;
  }

  const classIri = classIriFromGraphicalElement(
    classBox, ctx, ontology, diagnostics, ctx.element._id);
  if (!classIri) return;

  objectPropertyAddClassLink(
    ontology, ontology.objectProperties[propertyIri], classIri, side);
}

// ---------------------------------------------------------------
// Standalone DataProperty box and linePropertyClass connectors.
//
//   Class -> DataProperty    = rdfs:domain
//   DataProperty -> DataType = rdfs:range (named datatype)
//   DataProperty -> Class    = rdfs:range (accepted as drawn; warning,
//                              because OWL data ranges are datatypes)
//
// The standard OWLGrEd importer draws only the domain line and stores
// the datatype range in the DataProperty.Range compartment. Both sources
// are read without duplicating IRIs. A box's Multiplicity stays on the
// property; Class.restrictions is reserved for Restriction lines.
// ---------------------------------------------------------------

function dataPropertyEnsure(ontology, iri, name) {
  const prop = ontology.dataProperties[iri] ||= {
    iri,
    prefixed: name,
    kind: 'DatatypeProperty',
    annotations: [],
    domain: [], range: [], characteristics: {},
    superProperties: [], equivalentProperties: [], disjointProperties: [],
    Qualifiers: []
  };
  if (!prop.prefixed || prop.prefixed === prop.iri) prop.prefixed = name;
  prop.annotations ||= [];
  prop.domain ||= [];
  prop.range ||= [];
  prop.characteristics ||= {};
  prop.superProperties ||= [];
  prop.equivalentProperties ||= [];
  prop.disjointProperties ||= [];
  prop.Qualifiers ||= [];
  ontology.isDataProp.add(iri);
  return prop;
}

function dataPropertyAddClassLink(ontology, prop, classIri, side) {
  classAddUnique(prop[side], classIri);
  const cls = ontology.classes[classIri];
  if (cls) classAddUnique(cls.dataProperties, prop.iri);
}

function dataPropertyReadTextDomainRange(ctx, ontology, prop, diagnostics) {
  const domainName = ctx.getInput('Domain') ?? ctx.getValue('Domain');
  if (typeof domainName === 'string' && domainName.trim()) {
    const domainIri = classAtomicNameIri(domainName, ontology.prefixes);
    if (domainIri) {
      dataPropertyAddClassLink(ontology, prop, domainIri, 'domain');
      if (!ontology.classes[domainIri]) {
        objectPropertyPending(ctx, diagnostics, 'Domain',
          `named domain has no Class box: ${domainName}`);
      }
    } else {
      classAddUnique((prop.domainExpressions ||= []), domainName.trim());
      objectPropertyPending(ctx, diagnostics, 'Domain',
        `class expression retained as text (parsing TODO): ${domainName}`);
    }
  }

  const rangeName = ctx.getInput('Range') ?? ctx.getValue('Range');
  if (typeof rangeName === 'string' && rangeName.trim()) {
    const rangeIri = readNamedDatatypeIri(rangeName, ontology.prefixes);
    if (rangeIri) {
      classAddUnique(prop.range, rangeIri);
      // Only a named *class* range should be associated with Class.dataProperties.
      // Builtin XSD datatypes and DataType boxes are not OWL Class records.
      if (ontology.classes[rangeIri] && !ontology.dataTypes[rangeIri]) {
        classAddUnique(ontology.classes[rangeIri].dataProperties, prop.iri);
        objectPropertyPending(ctx, diagnostics, 'Range',
          `range is a Class rather than an OWL datatype: ${rangeName}`);
      }
    } else {
      prop.rangeExpression = rangeName.trim();
      if (!isAnonymousAttributeDataRange(rangeName,ontology))
        objectPropertyPending(ctx, diagnostics, 'Range',
          `datatype expression could not be resolved: ${rangeName}`);
    }
  }
}

async function readDataProperty(ctx, ontology, diagnostics) {
  const { iri, name } = readResolvedBoxName(ctx, ontology, diagnostics);
  if (!iri) return;

  // A Class attribute or individual DataPropertyAssertion may already
  // have created this property. Merge the box data into that same record.
  const prop = dataPropertyEnsure(ontology, iri, name.trim());
  dataPropertyReadTextDomainRange(ctx, ontology, prop, diagnostics);

  if (associationTruthy(ctx.getInput('IsFunctional') ?? ctx.getValue('IsFunctional'))) {
    prop.characteristics.FunctionalProperty = true;
  }

  associationReadRelations(ctx, ontology, prop, diagnostics, '');
  readElementAnnotationRows(ctx, ontology, prop.annotations, diagnostics);
  associationReadMultiplicity(ctx, ontology, prop, null, null, diagnostics, '');
  objectPropertyReadQualifiers(ctx, ontology, prop, diagnostics);

  // HorizontalLine19-24 are visual only, not OWL statements.
}

// The same graphical connector is shared by standalone ObjectProperty and
// DataProperty boxes. It is dispatched by the actual endpoints, not name or
// the connector's configured source/target type IDs.
async function readDataPropertyClassLink(ctx, ontology, diagnostics, startName, endName) {
  const start = ctx.startElement;
  const end = ctx.endElement;
  let propertyBox;
  let rangeOrDomainBox;
  let side;
  if (startName === 'Class' && endName === 'DataProperty') {
    rangeOrDomainBox = start;
    propertyBox = end;
    side = 'domain';
  } else if (startName === 'DataProperty' &&
      (endName === 'DataType' || endName === 'Class')) {
    propertyBox = start;
    rangeOrDomainBox = end;
    side = 'range';
  } else {
    objectPropertyPending(ctx, diagnostics, 'endpoints',
      `unsupported DataProperty connector: ${startName} -> ${endName}`);
    return;
  }

  const propertyCompartments = ctx.compartmentsByElementId.get(propertyBox._id) || [];
  const nameCompartment = propertyCompartments.find(c =>
    ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === 'Name');
  const propertyName = nameCompartment?.input ?? nameCompartment?.value;
  const propertyIri = classAtomicNameIri(propertyName, ontology.prefixes);
  const prop = propertyIri && ontology.dataProperties[propertyIri];
  if (!prop) {
    objectPropertyPending(ctx, diagnostics, 'endpoints',
      `DataProperty box has no reconstructed property: ${String(propertyName)}`);
    return;
  }

  if (side === 'domain' || endName === 'Class') {
    const clsIri = classIriFromGraphicalElement(
      rangeOrDomainBox, ctx, ontology, diagnostics, ctx.element._id);
    if (!clsIri) return;
    dataPropertyAddClassLink(ontology, prop, clsIri, side);
    if (side === 'range') {
      objectPropertyPending(ctx, diagnostics, 'endpoints',
        'DataProperty range points to a Class, not a datatype; kept as drawn');
    }
  } else {
    const rangeCompartments = ctx.compartmentsByElementId.get(rangeOrDomainBox._id) || [];
    const rangeNameCell = rangeCompartments.find(c =>
      ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === 'Name');
    const rangeName = rangeNameCell?.input ?? rangeNameCell?.value;
    const datatypeIri = readNamedDatatypeIri(rangeName, ontology.prefixes);
    if (datatypeIri) classAddUnique(prop.range, datatypeIri);
    else objectPropertyPending(ctx, diagnostics, 'endpoints',
      `cannot resolve connected DataType name: ${String(rangeName)}`);
  }
}

// ---------------------------------------------------------------
// Graphical equivalent/disjoint relationships
// ---------------------------------------------------------------
// OWLGrEd represents a two-class axiom by an EquivalentClass / Disjoint
// line, and a larger group by an EquivalentClasses / DisjointClasses box
// connected to its members with plain Line elements. The Label compartment
// (<<equivalent>> / <<disjoint>>) is visual decoration, not rdfs:label.
//
// These readers reconstruct NAMED Class operands only. A graphical Class box
// without a resolvable Name may contain a Manchester class expression; that
// needs a separate class-expression reader and must not be guessed as an IRI.

function classRelationPending(ctx, diagnostics, reason, compartment = 'endpoints') {
  diagnostics.pending.push({
    type: ctx.typeName, elementId: ctx.element._id, compartment, reason
  });
}

// Decode annotations against the exact line or group identity after the
// semantic index is built. A group annotation never belongs to a member.
// A SameAs group exports one annotation set on its consecutive member
// pairs. Its other implied pairs do not have their own graphical rows.
function configuredAxiomOwners(graphic, ontology, linksByElementId) {
  const elements = ontology._diagramElements;
  const type = graphic.elementTypeName;
  const named = (id, kind, root = 'Name') => {
    const endpoint = elements[id];
    if (endpoint?.elementTypeName !== kind) return null;
    const index = ontology._compartmentIndex[id];
    const rows = index?.byName?.[root] || [];
    if (rows.length !== 1) return null;
    const row = index.byId[rows[0]];
    const iri = classAtomicNameIri(row.input ?? row.value, ontology.prefixes);
    return iri ? {iri, id, ambiguous:endpoint.semanticKeyStatus !== 'unique'} : null;
  };
  const attached = linksByElementId.get(graphic.elementId) || [];
  const source = graphic.startElement, target = graphic.endElement;
  const owner = (kind, endpoints, root = 'Annotation', extra = {}) => {
    if (endpoints.some(endpoint => !endpoint)) return null;
    return {
      key:[kind,...endpoints.map(endpoint=>endpoint.iri)],
      root, elementId:graphic.elementId, type, ...extra,
      ambiguous:graphic.semanticKeyStatus !== 'unique' ||
        endpoints.some(endpoint=>endpoint.ambiguous) ||
        (graphic.type === 'Line' && attached.length > 0) || !!graphic.targetId
    };
  };
  if (type === 'Generalization')
    return [owner('SubClassOf',[named(source,'Class'),named(target,'Class')])];
  if (type === 'InstanceOf')
    return [owner('ClassAssertion',[named(source,'Object'),named(target,'Class')])];
  if (type === 'AssocToFork') {
    const fork = [source,target].find(id=>elements[id]?.elementTypeName === 'HorizontalFork');
    if (!fork) return [];
    const edges = linksByElementId.get(fork) || [];
    const parents = edges.filter(line=>elements[line._id]?.elementTypeName === 'GeneralizationToFork');
    const other = line => line.startElement === fork ? line.endElement : line.startElement;
    if (parents.length !== 1) return [];
    return [owner('SubClassOf',[named(other(graphic),'Class'),named(other(parents[0]),'Class')],
      'Annotation',{parentLineId:parents[0]._id})];
  }
  if (type === 'DisjointClasses' || type === 'DifferentIndivids') {
    const endpointType = type==='DifferentIndivids' ? 'Object' : 'Class';
    const members = attached.map(line=>{
      const connector = elements[line._id];
      const id = line.startElement===graphic.elementId ? line.endElement : line.startElement;
      return connector?.type==='Line' && connector.elementTypeName==='Line' && named(id,endpointType);
    });
    if (members.length<3 || members.some(member=>!member) || new Set(members.map(member=>member.iri)).size!==members.length)
      return [];
    const match = owner(type,members.sort((a,b)=>a.iri<b.iri?-1:1));
    match.ambiguous ||= attached.some(line=>elements[line._id].targetId ||
      elements[line._id].semanticKeyStatus!=='unique' || !!linksByElementId.get(line._id)?.length);
    return [match];
  }
  if (type === 'GeneralizationProperty') {
    // Match the endpoints the exporter can annotate.
    return [owner('SubObjectPropertyOf',[named(source,'ObjectProperty'),named(target,'ObjectProperty')])];
  }
  if (type === 'LinkObject') {
    const from = named(source,'Object'), to = named(target,'Object');
    const index = ontology._compartmentIndex[graphic.elementId];
    return [['Property','IsNegativeAssertion','Annotation',from,to],
      ['InvProperty','InvIsNegativeAssertion','AnnotationInv',to,from]].map(([role,flag,root,a,b])=>{
      const property = named(graphic.elementId,'LinkObject',role);
      const flags = index.byName[flag] || [];
      const value = index.byId[flags[0]];
      const negative = associationTruthy(value?.input ?? value?.value);
      const match = owner('ObjectAssertion',[a,property,b],root);
      if (!match) return null;
      match.key.push(negative);
      const assertionBoxKey = diagramSemanticKey('ObjectPropertyAssertion',property.iri,
        diagramSemanticKey('Individual',a.iri),diagramSemanticKey('Individual',b.iri));
      match.ambiguous ||= flags.length > 1 || source === target ||
        !!ontology._elementIdsBySemanticKey[assertionBoxKey]?.length;
      return match;
    });
  }
  if (type === 'SameAsIndivids') {
    if (attached.length < 2 || attached.some(line=>
        elements[line._id]?.elementTypeName !== 'Line' || linksByElementId.get(line._id)?.length))
      return [];
    // The exporter gathers outgoing connectors, then incoming connectors.
    const outgoing = attached.filter(line=>line.startElement===graphic.elementId);
    const incoming = attached.filter(line=>line.endElement===graphic.elementId);
    const members = [...outgoing.map(line=>named(line.endElement,'Object')),
      ...incoming.map(line=>named(line.startElement,'Object'))];
    if (members.some(member=>!member) || new Set(members.map(member=>member.iri)).size!==members.length)
      return [];
    const pairs = members.slice(1).map((member,i)=>[members[i].iri,member.iri].sort());
    return [owner(type,[...members].sort((a,b)=>a.iri<b.iri?-1:1),'Annotation',{pairs})];
  }
  return [];
}

function configuredAxiomCells(record, root) {
  const subs = record.subCompartments;
  if (!subs || Object.keys(subs).length!==1 || !subs[root]) return null;
  const container = subs[root];
  if (Object.hasOwn(container,root) && Object.keys(container).length!==1) return null;
  const cells = container[root] ?? container;
  return cells && typeof cells==='object' && !Array.isArray(cells) &&
    Object.keys(cells).every(name=>['AnnotationType','Value','Language'].includes(name)) ? cells : null;
}

export function emptyConfiguredAxiomRow(record, root) {
  const cells = configuredAxiomCells(record,root);
  const blank = value=>value == null || value==='';
  return cells && blank(record.input) && blank(record.value) && Object.values(cells).every(cell=>
    cell && typeof cell==='object' && !Array.isArray(cell) &&
    Object.keys(cell).every(key=>['input','value'].includes(key)) && blank(cell.input) && blank(cell.value));
}

export function readConfiguredAxiomRow(record, root, prefixes) {
  const cells = configuredAxiomCells(record,root);
  if (!cells) return null;
  const p = classAnnotationIri(classCell(cells.AnnotationType),prefixes);
  const v = classCell(cells.Value);
  const lang = String(classCell(cells.Language) || '').trim().replace(/^@/,'');
  if (!p || typeof v !== 'string' || !v) return null;
  return {p,v,lang:lang || null};
}

function indexConfiguredAxiomOwner(ontology, diagnostics, index, match, hasRepeatedRows,
    owners = ontology._axiomAnnotationRows, id = JSON.stringify(match.key)) {
  const {root, type, elementId} = match;
  const rows = (index?.byName?.[root] || []).map(id=>index.byId[id]);
  const annotations = rows.filter(row=>!emptyConfiguredAxiomRow(row,root))
    .map(row=>readConfiguredAxiomRow(row,root,ontology.prefixes));
  const unknownRows = index.all.some(row=>!row.name);
  let legacy = null;
  if (type === 'SameAsIndivids') {
    const props = (index.byName.AnnotationType || []).map(id=>index.byId[id]);
    const values = (index.byName.ValueLanguage || []).map(id=>index.byId[id]);
    const name = props[0]?.input ?? props[0]?.value;
    const raw = values[0]?.input;
    const p = classAnnotationIri(name,ontology.prefixes);
    if (props.length > 1 || values.length > 1 || (raw == null && values[0]?.value) ||
        [...props,...values].some(row=>row.subCompartments && Object.keys(row.subCompartments).length))
      match.ambiguous = true;
    if (raw) {
      // The old schema has one scalar ValueLanguage slot. Keep opaque
      // encodings for review and recognize plain or explicitly quoted text.
      const quoted = /^("(?:[^"\\]|\\.)*")(?:@([A-Za-z]+(?:-[A-Za-z0-9]+)*))?$/.exec(raw);
      let value = null;
      try {
        if (quoted) value = {p,v:JSON.parse(quoted[1]),lang:quoted[2] || null};
        else if (!/^["<]|^_:|@[^\s]+$/.test(raw)) value = {p,v:raw,lang:null};
      } catch { /* Leave an unrecognized legacy value for Review. */ }
      if (!value?.p || !value.v || rows.length) match.ambiguous = true;
      else annotations.push(value);
    }
    legacy = {populated:!!raw, flatOnly:!hasRepeatedRows};
  }
  const ambiguous = match.ambiguous || unknownRows || annotations.includes(null) || !!owners[id];
  owners[id] = {...match, legacy, annotations:annotations.filter(Boolean), ambiguous};
  if (ambiguous && (rows.length || legacy?.populated))
    diagnostics.pending.push({type,elementId,compartment:root,
      reason:'Axiom annotation rows or their owner require Review'});
}

function indexAxiomAnnotationRows(ontology, diagnostics, linksByElementId, compartmentTypes) {
  const types = new Set(['EquivalentClass','Disjoint','ComplementOf','SameAsIndivid','DifferentIndivid']);
  const repeatedTypes = new Set(compartmentTypes.filter(type=>type.name==='Annotation').map(type=>type.elementTypeId));
  ontology._axiomAnnotationRows = {};
  ontology._anonymousSubclassAnnotationRows = {};
  ontology._anonymousInstanceOfAnnotationRows = {};
  ontology._anonymousDisjointGroupAnnotationRows = {};
  const anonymousAssertions = new Set(ontology._anonymousInstanceOf.map(record=>record.elementId));
  for (const graphic of Object.values(ontology._diagramElements)) {
    const type = graphic.elementTypeName;
    const index = ontology._compartmentIndex[graphic.elementId];
    const rows = index?.byName?.Annotation || [];
    const configured = configuredAxiomOwners(graphic,ontology,linksByElementId).filter(Boolean);
    for (const match of configured) {
      indexConfiguredAxiomOwner(ontology,diagnostics,index,match,repeatedTypes.has(graphic.elementTypeId));
    }
    const unnamedEndpoints = type==='Generalization' && [graphic.startElement,graphic.endElement]
      .every(id=>ontology._diagramElements[id]?.elementTypeName==='Class');
    if (!configured.length && graphic.type==='Line' && repeatedTypes.has(graphic.elementTypeId) && index &&
        (unnamedEndpoints || anonymousAssertions.has(graphic.elementId))) {
      const unknownCells = rows.some(id=>{
        const cells = configuredAxiomCells(index.byId[id],'Annotation');
        return !cells || Object.values(cells).some(cell=>!cell || typeof cell!=='object' ||
          Array.isArray(cell) || Object.entries(cell).some(([key,value])=>
            !['input','value'].includes(key) || (value!=null && typeof value!=='string')));
      });
      const match = {type,elementId:graphic.elementId,root:'Annotation',
        ambiguous:unknownCells || !!graphic.targetId || !!linksByElementId.get(graphic.elementId)?.length};
      const owners = type==='InstanceOf' ? ontology._anonymousInstanceOfAnnotationRows : ontology._anonymousSubclassAnnotationRows;
      indexConfiguredAxiomOwner(ontology,diagnostics,index,match,true,owners,graphic.elementId);
      configured.push(match);
    }
    if (!configured.length && type==='DisjointClasses' && graphic.type==='Box' && index &&
        repeatedTypes.has(graphic.elementTypeId)) {
      const match = {type,elementId:graphic.elementId,root:'Annotation'};
      indexConfiguredAxiomOwner(ontology,diagnostics,index,match,true,
        ontology._anonymousDisjointGroupAnnotationRows,graphic.elementId);
      configured.push(match);
    }
    if (!types.has(type)) {
      if (!configured.length && ['DisjointClasses','DifferentIndivids','Generalization','AssocToFork','InstanceOf','GeneralizationProperty',
          'LinkObject','SameAsIndivids'].includes(type) &&
          (rows.length || index?.byName?.AnnotationInv?.length || index?.byName?.ValueLanguage?.length))
        diagnostics.pending.push({type,elementId:graphic.elementId,compartment:'Annotation',
          reason:'Axiom annotation owner is unresolved'});
      if (type === 'EquivalentClasses' && rows.length)
        diagnostics.pending.push({type, elementId:graphic.elementId, compartment:'Annotation',
          reason:'An equivalent-class group has no exact RDF axiom owner for its Annotation rows'});
      continue;
    }
    const key = graphic.semanticKey || graphic.candidateSemanticKey;
    if (!key) {
      if (rows.length) diagnostics.pending.push({type, elementId:graphic.elementId,
        compartment:'Annotation', reason:'Axiom Annotation owner is unresolved'});
      continue;
    }
    const members = JSON.parse(key).slice(3).map(endpoint => JSON.parse(endpoint)[3]).sort();
    if (members.some(iri => typeof iri !== 'string')) continue;
    const id = JSON.stringify([type, ...members]);
    const prior = ontology._axiomAnnotationRows[id];
    const annotations = [];
    let ambiguous = !!prior || graphic.semanticKeyStatus !== 'unique';
    for (const rowId of rows) {
      const row = {record:index.byId[rowId]};
      const prop = classRowField(row,'Annotation','AnnotationType');
      const value = classRowField(row,'Annotation','Value');
      const lang = String(classRowField(row,'Annotation','Language') || '').trim().replace(/^@/,'');
      const p = classAnnotationIri(prop, ontology.prefixes);
      if (!p || typeof value !== 'string' || !value) ambiguous = true;
      else annotations.push({p, v:value, lang:lang || null});
    }
    if (ambiguous && rows.length) diagnostics.pending.push({type, elementId:graphic.elementId,
      compartment:'Annotation', reason:'Axiom Annotation rows or their owner could not be matched uniquely'});
    ontology._axiomAnnotationRows[id] = {annotations, ambiguous};
  }
}

function classAddSymmetricClassRelation(ontology, leftIri, rightIri, field) {
  if (leftIri === rightIri) return;
  classAddUnique(ontology.classes[leftIri][field], rightIri);
  classAddUnique(ontology.classes[rightIri][field], leftIri);
}

function readBinaryNamedClassRelation(ctx, ontology, diagnostics, field) {
  if (!ctx.startElement || !ctx.endElement) {
    classRelationPending(ctx, diagnostics,
      'missing graphical startElement or endElement');
    return;
  }
  const startIri = classIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, ctx.element._id);
  const endIri = classIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, ctx.element._id);
  if (!startIri || !endIri) return;
  if (startIri === endIri) {
    classRelationPending(ctx, diagnostics,
      `self-${field} link does not give a distinct class relationship`);
    return;
  }

  // OWL equivalence/disjointness is symmetric: both graphical Class boxes
  // must list the other Class, regardless of the link's direction.
  classAddSymmetricClassRelation(ontology, startIri, endIri, field);
}

async function readEquivalentClass(ctx, ontology, diagnostics) {
  readBinaryNamedClassRelation(ctx, ontology, diagnostics, 'equivalentClasses');
}

async function readDisjoint(ctx, ontology, diagnostics) {
  readBinaryNamedClassRelation(ctx, ontology, diagnostics, 'disjointWith');
}

function groupConnectorOtherElement(line, groupId, ctx) {
  const otherId = line.startElement === groupId ? line.endElement :
    line.endElement === groupId ? line.startElement : null;
  return otherId ? ctx.elementsById.get(otherId) ?? null : null;
}

function readNamedClassRelationGroup(ctx, ontology, diagnostics, relation) {
  const groupId = ctx.element._id;
  const linked = ctx.linksByElementId.get(groupId) || [];
  const members = new Set();
  let unresolved = false;
  let connectorCount = 0;

  for (const line of linked) {
    const type = ctx.elementTypesById.get(line.elementTypeId)?.name;
    if (type !== 'Line') {
      unresolved = true;
      classRelationPending(ctx, diagnostics,
        `unsupported connector type ${type || 'unknown'} (${line._id})`);
      continue;
    }

    connectorCount++;
    const endpoint = groupConnectorOtherElement(line, groupId, ctx);
    if (!endpoint) {
      unresolved = true;
      classRelationPending(ctx, diagnostics,
        `Line ${line._id} has a missing or invalid endpoint`);
      continue;
    }
    const member = classIriFromGraphicalElement(
      endpoint, ctx, ontology, diagnostics, groupId);
    if (!member) {
      unresolved = true;
      continue;
    }
    members.add(member);
  }

  const names = [...members].sort();
  if (relation === 'equivalent') {
    const annotations = (ontology._compartmentIndex[groupId]?.all ?? []).filter(row=>
      row.name==='Annotation' && !emptyConfiguredAxiomRow(row,'Annotation'));
    ontology._equivalentClassGroups.push({id:groupId,members:names,
      complete:!unresolved && names.length>=2 && connectorCount===names.length,
      hasAnnotations:annotations.length>0,
      unrecognizedAnnotations:annotations.some(row=>!readConfiguredAxiomRow(row,'Annotation',ontology.prefixes))});
  }

  // A partial n-ary axiom must not be silently interpreted as a smaller one.
  // In particular, never turn a damaged 3-member DisjointClasses box into a
  // binary disjointWith link and then delete the missing member on sync.
  if (unresolved || members.size < 2) {
    classRelationPending(ctx, diagnostics,
      `cannot reconstruct ${relation} group completely: ` +
      `${members.size} distinct named classes from ${connectorCount} Line connectors`);
    return;
  }

  // The Line connector may point either Class -> group or group -> Class.
  // Build a complete symmetric relationship for every pair of members.
  const field = relation === 'disjoint' ? 'disjointWith' : 'equivalentClasses';
  for (let i = 0; i < names.length; i++) {
    for (let j = i + 1; j < names.length; j++) {
      classAddSymmetricClassRelation(ontology, names[i], names[j], field);
    }
  }

  if (relation === 'disjoint' && names.length >= 3) {
    // Keep the n-ary OWL axiom representation too. The per-class arrays
    // are a pairwise view of the same semantics, not extra distinct axioms.
    const exists = ontology.allDisjointClasses.some(group =>
      Array.isArray(group) && group.length === names.length &&
      [...group].sort().every((item, i) => item === names[i]));
    if (!exists) ontology.allDisjointClasses.push(names);
  }
}

async function readEquivalentClassesGroup(ctx, ontology, diagnostics) {
  readNamedClassRelationGroup(ctx, ontology, diagnostics, 'equivalent');
}

async function readDisjointClassesGroup(ctx, ontology, diagnostics) {
  const id = ctx.element._id;
  const hasUnnamedClass = (ctx.linksByElementId.get(id) ?? []).some(line=>{
    const endpoint = groupConnectorOtherElement(line,id,ctx);
    if (!endpoint || ctx.elementTypesById.get(endpoint.elementTypeId)?.name!=='Class') return false;
    const index = ontology._compartmentIndex[endpoint._id];
    return (index.byName.Name ?? []).every(rowId=>{
      const row = index.byId[rowId];
      return !String(row.input ?? row.value ?? '').trim();
    });
  });
  // Unnamed operands are resolved after prefix bindings and graphical
  // identities are indexed. They must never become named pair projections.
  if (!hasUnnamedClass) readNamedClassRelationGroup(ctx, ontology, diagnostics, 'disjoint');
}

// Ordinary Line connectors have no separate OWL axiom when they attach an
// EquivalentClasses / DisjointClasses / SameAsIndivids / DifferentIndivids
// groups. Their group handlers read them.
// Other Line uses remain unimplemented and are reported as pending.
async function readGenericLine(ctx, ontology, diagnostics) {
  const groupNames = new Set([
    'EquivalentClasses', 'DisjointClasses', 'SameAsIndivids', 'DifferentIndivids'
  ]);
  const startType = ctx.startElement &&
    ctx.elementTypesById.get(ctx.startElement.elementTypeId)?.name;
  const endType = ctx.endElement &&
    ctx.elementTypesById.get(ctx.endElement.elementTypeId)?.name;
  if (groupNames.has(startType) || groupNames.has(endType)) return;
  classRelationPending(ctx, diagnostics,
    'generic Line semantics TODO (not a recognized group connector)');
}

// ---------------------------------------------------------------
// AnnotationProperty and DataType (named datatype) readers.
// These box compartments match owl gred_latest.json and are also read
// by saveOntologyInFormatOwlgred() in export_OWLGrEd.js.
// ---------------------------------------------------------------

function readElementAnnotationRows(ctx, ontology, annotations, diagnostics) {
  // Both elements have a separate Comment textarea; it means rdfs:comment.
  // It is not the OWLGrEd graphical "Label" (<<DataType>>).
  classAddAnnotation(annotations, 'comment',
    ctx.getInput('Comment') ?? ctx.getValue('Comment'),
    null, ontology, ctx, diagnostics);

  // Annotation -> Annotation -> { AnnotationType, Value, Language }
  for (const row of ctx.getRows('Annotation')) {
    classAddAnnotation(annotations,
      classRowField(row, 'Annotation', 'AnnotationType'),
      classRowField(row, 'Annotation', 'Value'),
      classRowField(row, 'Annotation', 'Language'),
      ontology, ctx, diagnostics);
  }
}

function readResolvedBoxName(ctx, ontology, diagnostics) {
  const name = ctx.getInput('Name') ?? ctx.getValue('Name');
  const iri = classAtomicNameIri(name, ontology.prefixes);
  if (!iri) {
    diagnostics.pending.push({
      type: ctx.typeName,
      elementId: ctx.element._id,
      compartment: 'Name',
      reason: `missing or unresolved name: ${String(name ?? '')}`
    });
  }
  return { iri, name };
}

// Built-in datatype names can be displayed without an xsd: prefix.
// Resolve these before applying the diagram's default namespace.
const OWLGRED_DATATYPE_LOCAL_NAMES = new Set([
  'anyURI', 'base64Binary', 'boolean', 'byte', 'date', 'dateTime',
  'dateTimeStamp', 'decimal', 'double', 'duration', 'ENTITY', 'ENTITIES',
  'float', 'gDay', 'gMonth', 'gMonthDay', 'gYear', 'gYearMonth',
  'hexBinary', 'ID', 'IDREF', 'IDREFS', 'int', 'integer', 'language',
  'long', 'Name', 'NCName', 'negativeInteger', 'NMTOKEN', 'NMTOKENS',
  'nonNegativeInteger', 'nonPositiveInteger', 'normalizedString',
  'NOTATION', 'positiveInteger', 'QName', 'short', 'string', 'time',
  'token', 'unsignedByte', 'unsignedInt', 'unsignedLong', 'unsignedShort'
]);

function readNamedDatatypeIri(text, prefixes) {
  if (typeof text !== 'string') return null;
  const value = text.trim();
  if (OWLGRED_DATATYPE_LOCAL_NAMES.has(value)) return OWLGRED_XSD + value;
  if (value === 'Literal' || value === 'rdfs:Literal') return OWLGRED_RDFS + 'Literal';
  if (value === 'PlainLiteral' || value === 'rdf:PlainLiteral') return OWLGRED_RDF + 'PlainLiteral';
  if (value === 'XMLLiteral' || value === 'rdf:XMLLiteral') return OWLGRED_RDF + 'XMLLiteral';
  if (value === 'real' || value === 'rational') return OWLGRED_OWL + value;
  return classAtomicNameIri(value, prefixes);
}

function isKnownReadDatatype(iri,ontology) {
  return !!iri && (!!ontology.dataTypes[iri] || iri.startsWith(OWLGRED_XSD) ||
    [OWLGRED_RDFS+'Literal',OWLGRED_RDF+'PlainLiteral',OWLGRED_RDF+'XMLLiteral',
      OWLGRED_RDF+'langString',OWLGRED_OWL+'real',OWLGRED_OWL+'rational'].includes(iri));
}

function isAnonymousAttributeDataRange(text,ontology) {
  if (typeof text!=='string' || !text.trim()) return false;
  const isData = node=>{
    if (!node) return false;
    if (node.items) return node.items.length>0 && node.items.every(isData);
    if (node.dataPrimaryType==='literalList' || node.dataPrimaryType==='datatypeRestriction') return true;
    if (node.dataPrimaryType==='dataRange') return isData(node.dataRange);
    const iri = node.datatype?.value;
    if (iri?.IRItype==='abbreviatedIRI') {
      const {prefix,name} = iri.value;
      return isKnownReadDatatype(readNamedDatatypeIri(prefix+':'+name,ontology.prefixes),ontology);
    }
    return isKnownReadDatatype(readNamedDatatypeIri(iri?.value,ontology.prefixes),ontology);
  };
  try {
    return isData(parseDataRange(text.trim()));
  } catch {
    return false;
  }
}

async function readAnnotationProperty(ctx, ontology, diagnostics) {
  const { iri, name } = readResolvedBoxName(ctx, ontology, diagnostics);
  if (!iri) return;

  // Do not discard data already collected by another element reader.
  const prop = ontology.annotationProperties[iri] ||= {
    iri, prefixed: name, kind: 'AnnotationProperty', annotations: [],
    domain: [], range: [], superProperties: [], Qualifiers: []
  };
  prop.prefixed ||= name;
  prop.annotations ||= [];
  prop.domain ||= [];
  prop.range ||= [];
  prop.superProperties ||= [];
  prop.Qualifiers ||= [];
  ontology.isAnnotationProp.add(iri);

  readElementAnnotationRows(ctx, ontology, prop.annotations, diagnostics);

  for (const field of ['Domain', 'Range']) {
    for (const { record } of ctx.getRows(field)) {
      const raw = annotationPropertyEndpointInput(record, field);
      if (typeof raw !== 'string' || !raw.trim()) continue;
      const resolved = annotationPropertyEndpointIri(raw, field, ontology.prefixes);
      if (resolved) {
        classAddUnique(prop[field.toLowerCase()], resolved);
      } else {
        diagnostics.pending.push({
          type: ctx.typeName, elementId: ctx.element._id, compartment: field,
          reason: 'cannot resolve ' + field.toLowerCase() + ': ' + raw
        });
      }
    }
  }

  // SuperProperties -> SuperProperties -> SuperProperty.
  // Rows are repeated MongoDB compartments; their nested input is the
  // raw property name, not a styled string such as "⊆ ex:parent".
  for (const name of classRows(ctx, 'SuperProperties', 'SuperProperty')) {
    if (typeof name !== 'string' || !name.trim()) continue;
    const superIri = classAtomicNameIri(name, ontology.prefixes);
    if (superIri) {
      classAddUnique(prop.superProperties, superIri);
    } else {
      diagnostics.pending.push({
        type: ctx.typeName, elementId: ctx.element._id,
        compartment: 'SuperProperties',
        reason: `unresolved super annotation property: ${name}`
      });
    }
  }
  // HorizontalLine7 / HorizontalLine8 are only graphical separators.
}

// A light parser for Manchester datatype restrictions of the form
// integer[>= 18, <= 120] or (xsd:integer[>= 18, <= 120]).
// Complex data ranges (union, intersection, complement, enumeration) stay
// in `definitionExpression`; we do not invent a base datatype for them.
function unwrapDatatypeOuterParentheses(text) {
  let value = text.trim();
  while (value[0] === '(' && value[value.length - 1] === ')') {
    let depth = 0, wrapsEntireText = true, quoted = false, escaped = false;
    for (let i = 0; i < value.length; i++) {
      const c = value[i];
      if (escaped) { escaped = false; continue; }
      if (quoted && c === '\\') { escaped = true; continue; }
      if (c === '"') { quoted = !quoted; continue; }
      if (!quoted && c === '(') depth++;
      if (!quoted && c === ')') {
        depth--;
        if (depth === 0 && i < value.length - 1) { wrapsEntireText = false; break; }
      }
    }
    if (!wrapsEntireText || depth !== 0) break;
    value = value.slice(1, -1).trim();
  }
  return value;
}

function splitDatatypeFacets(text) {
  const parts = [];
  let start = 0, quoted = false, escaped = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (escaped) { escaped = false; continue; }
    if (quoted && c === '\\') { escaped = true; continue; }
    if (c === '"') { quoted = !quoted; continue; }
    if (c === ',' && !quoted) {
      parts.push(text.slice(start, i).trim());
      start = i + 1;
    }
  }
  parts.push(text.slice(start).trim());
  return parts;
}

function readDatatypeDefinition(text, dt, ontology, ctx, diagnostics) {
  if (typeof text !== 'string' || !text.trim()) return;
  const raw = text.trim();
  // Keep the exact authored Manchester expression for later comparison.
  dt.definitionExpression = raw;
  const normalized = unwrapDatatypeOuterParentheses(raw);

  const facetMatch = /^([^\[\]]+)\[([\s\S]*)\]$/.exec(normalized);
  if (facetMatch) {
    const base = readNamedDatatypeIri(facetMatch[1], ontology.prefixes);
    const entries = splitDatatypeFacets(facetMatch[2]);
    const restrictions = [];
    const valid = !!base && entries.length > 0 && entries.every(item => {
      const match = /^(>=|<=|>|<|length|maxLength|minLength|pattern|langPattern)\s+(.+)$/.exec(item);
      if (!match) return false;
      restrictions.push({ facet: match[1], value: match[2].trim() });
      return true;
    });
    if (valid) {
      dt.base = base;
      dt.restrictions = restrictions;
      return;
    }
  } else {
    const base = readNamedDatatypeIri(normalized, ontology.prefixes);
    if (base) {
      dt.base = base;
      dt.restrictions ||= [];
      return;
    }
  }

  try {
    if (parseDataRange(raw)) return;
  } catch { /* Preserve the unparseable input for review. */ }
  diagnostics.pending.push({
    type: ctx.typeName, elementId: ctx.element._id,
    compartment: 'DataTypeDefinition',
    reason: `unresolved datatype definition: ${raw}`
  });
}

async function readDataType(ctx, ontology, diagnostics) {
  const { iri, name } = readResolvedBoxName(ctx, ontology, diagnostics);
  if (!iri) return;

  const dt = ontology.dataTypes[iri] ||= {
    iri, prefixed: name, kind: 'Datatype', annotations: [],
    base: null, restrictions: [], equivalentDatatypes: [], disjointDatatypes: []
  };
  dt.prefixed ||= name;
  dt.annotations ||= [];
  dt.restrictions ||= [];
  dt.equivalentDatatypes ||= [];
  dt.disjointDatatypes ||= [];

  readElementAnnotationRows(ctx, ontology, dt.annotations, diagnostics);
  readDatatypeDefinition(
    ctx.getInput('DataTypeDefinition') ?? ctx.getValue('DataTypeDefinition'),
    dt, ontology, ctx, diagnostics
  );
  // The configured Label is a decoration (<<DataType>>), not an rdfs:label.
}

// ---------------------------------------------------------------
// Restriction line reader
// ---------------------------------------------------------------
// Configured compartments (owlgred_latest.json):
// Role, IsInverse, Only, Some, Multiplicity.
// The start endpoint is the subclass bearing the restriction; the end
// endpoint is the named Class filler. Keep one record per graphical line:
// Some/Only/cardinality may coexist in the same record even when exporting
// that line as OWL would generate multiple owl:Restriction axioms.

function restrictionPending(ctx, diagnostics, compartment, reason) {
  diagnostics.pending.push({
    type: 'Restriction', elementId: ctx.element._id, compartment, reason
  });
}

function restrictionFlag(ctx, name) {
  // Checkbox input is 'true'/'false'; the formatted value can be 'some'
  // or 'only'. Read input first so an empty display value cannot hide true.
  const raw = ctx.getInput(name);
  if (associationTruthy(raw)) return true;
  if (raw != null && String(raw).trim().toLowerCase() === 'false') return false;
  // Older/manually edited lines may have no checkbox input, but have the
  // rendered value 'some'/'only' in the value field.
  const display = ctx.getValue(name);
  const text = typeof display === 'string' ? display.trim().toLowerCase() : '';
  return text === name.toLowerCase() || associationTruthy(display);
}

function restrictionMakeRecord(onProperty, inverse, onClass) {
  return {
    bnode: null,
    onProperty,
    inverse,
    someValuesFrom: null,
    allValuesFrom: null,
    hasValue: null,
    minCardinality: null,
    maxCardinality: null,
    cardinality: null,
    minQualifiedCardinality: null,
    maxQualifiedCardinality: null,
    qualifiedCardinality: null,
    onClass,
    onDataRange: null
  };
}

function restrictionCardinalityFields(ctx, diagnostics) {
  const raw = ctx.getInput('Multiplicity') ?? ctx.getValue('Multiplicity');
  if (raw == null || String(raw).trim() === '') return [];

  const text = String(raw).trim().replace(/^\[\s*(.*?)\s*\]$/, '$1').trim();
  if (text === '*' || text === '0..*') return [];

  // Graphical Restriction always has an end Class filler; export_OWLGrEd.js
  // uses qualified Object{Min,Max,Exact}Cardinality with that class.
  if (/^\d+$/.test(text)) {
    const exact = Number(text);
    if (!Number.isSafeInteger(exact)) {
      restrictionPending(ctx, diagnostics, 'Multiplicity',
        `invalid cardinality number: ${text}`);
      return null;
    }
    return [['qualifiedCardinality', exact]];
  }

  const range = text.match(/^(\d+)\s*\.\.\s*(\d+|\*)$/);
  if (!range) {
    restrictionPending(ctx, diagnostics, 'Multiplicity',
      `unsupported multiplicity: ${text}`);
    return null;
  }

  const min = Number(range[1]);
  const max = range[2] === '*' ? null : Number(range[2]);
  if ((max != null && min > max) || !Number.isSafeInteger(min) ||
      (max != null && !Number.isSafeInteger(max))) {
    restrictionPending(ctx, diagnostics, 'Multiplicity',
      `invalid cardinality bounds: ${text}`);
    return null;
  }
  // Keep n..n as both min and max fields in the SAME record, not exact n.
  // A range is represented on one graphical line. The OWL exporter may
  // generate separate min/max axioms, but the diagram reader must not.
  const fields = [];
  if (min > 0) fields.push(['minQualifiedCardinality', min]);
  if (max != null) fields.push(['maxQualifiedCardinality', max]);
  return fields;
}

async function readRestriction(ctx, ontology, diagnostics) {
  // Graphical direction agrees with visualizeOntology() and the exporter:
  // startElement = class being restricted, endElement = restriction filler.
  const subjectIri = classIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, ctx.element._id);
  const fillerIri = classIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, ctx.element._id);
  if (!subjectIri || !fillerIri) {
    restrictionPending(ctx, diagnostics, 'endpoints',
      'restriction requires a named source Class and named filler Class');
    return;
  }

  const rawRole = ctx.getInput('Role') ?? ctx.getValue('Role');
  if (typeof rawRole !== 'string' || !rawRole.trim()) {
    restrictionPending(ctx, diagnostics, 'Role', 'missing property name');
    return;
  }

  // Normally Role.input holds the plain name and IsInverse carries the flag.
  // Also accept a manually entered inverse(p) / inv(p) in the Role field.
  let roleName = rawRole.trim();
  let inverseFromRole = false;
  const inverseMatch = roleName.match(/^(?:inverse|inv)\s*\(\s*(.*?)\s*\)$/i);
  if (inverseMatch) {
    roleName = inverseMatch[1];
    inverseFromRole = true;
  }
  const propertyIri = classAtomicNameIri(roleName, ontology.prefixes);
  if (!propertyIri) {
    restrictionPending(ctx, diagnostics, 'Role',
      `cannot resolve object property: ${roleName}`);
    return;
  }

  const inverse = restrictionFlag(ctx, 'IsInverse') || inverseFromRole;
  const only = restrictionFlag(ctx, 'Only');
  const some = restrictionFlag(ctx, 'Some');
  const cardinalities = restrictionCardinalityFields(ctx, diagnostics);
  if (cardinalities === null) return; // Do not partially read invalid links.
  if (!only && !some && cardinalities.length === 0) {
    restrictionPending(ctx, diagnostics, 'Only/Some/Multiplicity',
      'no quantifier or meaningful cardinality on Restriction line');
    return;
  }

  if (ontology.isDataProp.has(propertyIri) && !ontology.isObjectProp.has(propertyIri)) {
    restrictionPending(ctx, diagnostics, 'Role',
      `property ${roleName} is identified as DataProperty, not ObjectProperty`);
    return;
  }

  // A restriction references a role; that does NOT assert its rdfs:domain or
  // rdfs:range. Preserve existing property details without manufacturing them.
  associationEnsureProperty(ontology, propertyIri, roleName);

  // ONE graphical Restriction line -> ONE Class.restrictions entry.
  // A single line may contain Some, Only, and both cardinality bounds.
  // Do not split into separate objects and do not deduplicate distinct lines.
  const record = restrictionMakeRecord(
    propertyIri, inverse, cardinalities.length > 0 ? fillerIri : null
  );
  if (some) record.someValuesFrom = fillerIri;
  if (only) record.allValuesFrom = fillerIri;
  for (const [field, cardinality] of cardinalities) {
    record[field] = cardinality;
  }
  ontology.classes[subjectIri].restrictions.push(record);
}

// ---------------------------------------------------------------
// Individual Object boxes and LinkObject object-property assertions.
// Matches saveOntologyN3(): individuals[IRI].types / dataFacts / objFacts,
// not createOntologyStructure()'s display-only dataPropertyAssertions.
// ---------------------------------------------------------------

function individualPending(ctx, diagnostics, compartment, reason) {
  diagnostics.pending.push({
    type: ctx.typeName, elementId: ctx.element._id, compartment, reason
  });
}

function individualEnsure(ontology, iri, name = iri) {
  const ind = ontology.individuals[iri] ||= {
    iri, prefixed: name, kind: 'Individual',
    annotations: [], types: [], dataFacts: [], objFacts: []
  };
  ind.annotations ||= [];
  ind.types ||= [];
  ind.dataFacts ||= [];
  ind.objFacts ||= [];
  return ind;
}

function individualEnsureClass(ontology, iri, name = iri) {
  // A ClassName may reference a class that has no separate graphical Class box.
  // saveOntologyN3() nevertheless has a class entry when used as an rdf:type.
  const cls = ontology.classes[iri] ||= {
    iri, prefixed: name, kind: 'Class', annotations: [],
    superClasses: [], equivalentClasses: [], disjointWith: [],
    instances: [], dataProperties: [], objectProperties: [],
    restrictions: [], keys: [], complementOf: []
  };
  cls.instances ||= [];
  return cls;
}

function individualEnsureDataProperty(ontology, iri, name = iri) {
  // A data property may only be mentioned in a DataPropertyAssertion row.
  const prop = ontology.dataProperties[iri] ||= {
    iri, prefixed: name, kind: 'DatatypeProperty', annotations: [],
    domain: [], range: [], characteristics: {}, Qualifiers: []
  };
  ontology.isDataProp.add(iri);
  return prop;
}

function individualPushDataFact(ind, fact) {
  if (!ind.dataFacts.some(existing =>
    existing.p === fact.p && existing.value === fact.value &&
    (existing.dt ?? null) === (fact.dt ?? null) &&
    (existing.lang ?? null) === (fact.lang ?? null) &&
    !!existing.negative === !!fact.negative)) {
    ind.dataFacts.push(fact);
  }
}

function individualPushObjFact(ind, fact) {
  if (!ind.objFacts.some(existing =>
    existing.p === fact.p && existing.object === fact.object &&
    !!existing.negative === !!fact.negative)) {
    ind.objFacts.push(fact);
  }
}

function individualReadDataFacts(ctx, ontology, ind, diagnostics, compartment, negative) {
  // Object -> DataPropertyAssertion / NegativeDataPropertyAssertion
  //       -> [Property, Value, Type]. `input` is the unformatted value.
  for (const row of ctx.getRows(compartment)) {
    const propertyName = classRowField(row, compartment, 'Property');
    const value = classRowField(row, compartment, 'Value');
    const typeName = classRowField(row, compartment, 'Type');
    if (propertyName == null || !String(propertyName).trim()) {
      individualPending(ctx, diagnostics, compartment, 'missing data-property name');
      continue;
    }
    if (value == null) {
      individualPending(ctx, diagnostics, compartment, 'missing literal value');
      continue;
    }
    const propertyIri = classAtomicNameIri(String(propertyName), ontology.prefixes);
    if (!propertyIri) {
      individualPending(ctx, diagnostics, compartment,
        `unresolved data-property name: ${String(propertyName)}`);
      continue;
    }
    // The Object row has no Language cell; never invent a language tag.
    // An empty Type represents the ordinary RDF string literal.
    const dt = typeName == null || String(typeName).trim() === ''
      ? OWLGRED_XSD + 'string'
      : readNamedDatatypeIri(String(typeName), ontology.prefixes);
    if (!dt) {
      individualPending(ctx, diagnostics, compartment,
        `unresolved literal datatype: ${String(typeName)}`);
      continue;
    }
    individualEnsureDataProperty(ontology, propertyIri, String(propertyName).trim());
    individualPushDataFact(ind, {
      p: propertyIri, value: String(value), lang: null, dt,
      negative
    });
  }
}

function individualReadSameDifferent(ctx, ontology, ind, diagnostics, compartment, predicate) {
  // These are textual OWLGrEd assertions, not n-ary graph group boxes.
  for (const individualName of classRows(ctx, compartment, 'Individual')) {
    if (individualName == null || String(individualName).trim() === '') continue;
    const otherIri = classAtomicNameIri(String(individualName), ontology.prefixes);
    if (!otherIri) {
      individualPending(ctx, diagnostics, compartment,
        `unresolved individual reference: ${String(individualName)}`);
      continue;
    }
    individualEnsure(ontology, otherIri, String(individualName).trim());
    individualPushObjFact(ind, { p: predicate, object: otherIri, negative: false });
    if (predicate===OWLGRED_OWL+'differentFrom' && ind.iri!==otherIri)
      ontology._differentIndividualTextPairs.push([ind.iri,otherIri].sort());
    if (predicate===OWLGRED_OWL+'sameAs' && ind.iri!==otherIri)
      ontology._sameIndividualTextPairs.push([ind.iri,otherIri].sort());
  }
}

async function readObject(ctx, ontology, diagnostics) {
  const { iri, name } = readResolvedBoxName(ctx, ontology, diagnostics);
  if (!iri) return;

  const ind = individualEnsure(ontology, iri, name);
  readElementAnnotationRows(ctx, ontology, ind.annotations, diagnostics);

  // ClassName can hold a named class or a Manchester class expression.
  // InstanceOf lines are read separately.
  const storedClassName = ctx.getValue('ClassName');
  const className = ctx.getInput('ClassName') ??
    (typeof storedClassName==='string' ? storedClassName.replace(/^:\s+/u,'') : storedClassName);
  if (typeof className === 'string' && className.trim()) {
    const typeIri = classAtomicNameIri(className, ontology.prefixes);
    const types = typeIri ? [typeIri] : (namedClassNameTypes(className,ontology) ?? []);
    for (const typeIri of types) {
      classAddUnique(ind.types, typeIri);
      const cls = individualEnsureClass(ontology, typeIri, types.length===1 ? className.trim() : undefined);
      classAddUnique(cls.instances, iri);
    }
    if (!types.length) ind.classNameExpression = className.trim();
  }

  individualReadDataFacts(ctx, ontology, ind, diagnostics, 'DataPropertyAssertion', false);
  individualReadDataFacts(ctx, ontology, ind, diagnostics, 'NegativeDataPropertyAssertion', true);
  individualReadSameDifferent(ctx, ontology, ind, diagnostics,
    'SameIndividuals', OWLGRED_OWL + 'sameAs');
  individualReadSameDifferent(ctx, ontology, ind, diagnostics,
    'DifferentIndividuals', OWLGRED_OWL + 'differentFrom');

  // HorizontalLine9/10/11/12 only control graphical display; ignore them.
}

function individualIriFromGraphicalElement(element, ctx, ontology, diagnostics, endpointName) {
  if (!element) {
    individualPending(ctx, diagnostics, endpointName, 'missing connected element');
    return null;
  }
  const typeName = ctx.elementTypesById.get(element.elementTypeId)?.name;
  if (typeName !== 'Object' || element.type !== 'Box') {
    individualPending(ctx, diagnostics, endpointName,
      `connected element must be an Object box, found: ${String(typeName)}`);
    return null;
  }
  const nameCompartment = (ctx.compartmentsByElementId.get(element._id) || [])
    .find(c => ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === 'Name');
  const name = nameCompartment?.input ?? nameCompartment?.value;
  const iri = classAtomicNameIri(name, ontology.prefixes);
  if (!iri) {
    individualPending(ctx, diagnostics, endpointName,
      `unresolved connected Object name: ${String(name ?? '')}`);
    return null;
  }
  individualEnsure(ontology, iri, name);
  return iri;
}

function individualReadLinkSide(ctx, ontology, diagnostics,
    compartment, negativeCompartment, subjectIri, objectIri) {
  const name = ctx.getInput(compartment) ?? ctx.getValue(compartment);
  if (name == null || String(name).trim() === '') return;
  const propertyIri = classAtomicNameIri(String(name), ontology.prefixes);
  if (!propertyIri) {
    individualPending(ctx, diagnostics, compartment,
      `unresolved object-property name: ${String(name)}`);
    return;
  }

  const negative = associationTruthy(
    ctx.getInput(negativeCompartment) ?? ctx.getValue(negativeCompartment));
  // A property assertion does not assert rdfs:domain or rdfs:range.
  associationEnsureProperty(ontology, propertyIri, String(name).trim());
  individualPushObjFact(individualEnsure(ontology, subjectIri), {
    p: propertyIri, object: objectIri, negative
  });
}

async function readLinkObject(ctx, ontology, diagnostics) {
  // As in export_OWLGrEd: Property is start -> end, InvProperty end -> start.
  const sourceIri = individualIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, 'startElement');
  const targetIri = individualIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, 'endElement');
  if (!sourceIri || !targetIri) return;

  individualReadLinkSide(ctx, ontology, diagnostics,
    'Property', 'IsNegativeAssertion', sourceIri, targetIri);
  individualReadLinkSide(ctx, ontology, diagnostics,
    'InvProperty', 'InvIsNegativeAssertion', targetIri, sourceIri);

  if (!(ctx.getInput('Property') ?? ctx.getValue('Property')) &&
      !(ctx.getInput('InvProperty') ?? ctx.getValue('InvProperty'))) {
    individualPending(ctx, diagnostics, 'Property',
      'neither Property nor InvProperty is present on LinkObject');
  }
}

// ---------------------------------------------------------------
// Graphical SameAs / Different individual relationships.
// Binary lines: SameAsIndivid, DifferentIndivid.
// Group boxes: SameAsIndivids, DifferentIndivids, connected through
// ordinary Line elements in either direction.
//
// SaveOntologyN3 represents pairwise relations as owl:sameAs and
// owl:differentFrom individual objFacts. An n-ary owl:AllDifferent axiom
// additionally has its own group entry in ontology.allDifferent.
// ---------------------------------------------------------------

function individualAddSymmetricRelation(ontology, leftIri, rightIri, predicate) {
  if (leftIri === rightIri) return;
  const left = individualEnsure(ontology, leftIri);
  const right = individualEnsure(ontology, rightIri);
  individualPushObjFact(left, { p: predicate, object: rightIri, negative: false });
  individualPushObjFact(right, { p: predicate, object: leftIri, negative: false });
}

function readBinaryIndividualRelation(ctx, ontology, diagnostics, predicate) {
  const firstIri = individualIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, 'startElement');
  const secondIri = individualIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, 'endElement');
  if (!firstIri || !secondIri) return;
  if (firstIri === secondIri) {
    individualPending(ctx, diagnostics, 'endpoints',
      'self-link cannot produce a relationship to a distinct individual');
    return;
  }
  individualAddSymmetricRelation(ontology, firstIri, secondIri, predicate);
}

async function readSameAsIndivid(ctx, ontology, diagnostics) {
  readBinaryIndividualRelation(ctx, ontology, diagnostics, OWLGRED_OWL + 'sameAs');
}

async function readDifferentIndivid(ctx, ontology, diagnostics) {
  readBinaryIndividualRelation(ctx, ontology, diagnostics, OWLGRED_OWL + 'differentFrom');
}

function readIndividualRelationGroup(ctx, ontology, diagnostics, predicate) {
  const groupId = ctx.element._id;
  const links = ctx.linksByElementId.get(groupId) || [];
  const members = new Set();
  let unresolved = false;
  let connectorCount = 0;

  for (const line of links) {
    const connectorType = ctx.elementTypesById.get(line.elementTypeId)?.name;
    if (connectorType !== 'Line') {
      unresolved = true;
      individualPending(ctx, diagnostics, 'connectors',
        `unsupported connector type: ${String(connectorType)} (${line._id})`);
      continue;
    }
    connectorCount++;
    // A plain Line can connect group -> Object or Object -> group.
    const other = groupConnectorOtherElement(line, groupId, ctx);
    if (!other) {
      unresolved = true;
      individualPending(ctx, diagnostics, 'connectors',
        `Line ${line._id} is missing its other graphical endpoint`);
      continue;
    }
    const iri = individualIriFromGraphicalElement(
      other, ctx, ontology, diagnostics, `Line ${line._id} endpoint`);
    if (!iri) {
      unresolved = true;
      continue;
    }
    members.add(iri);
  }

  const iris = [...members].sort();
  const complete = !unresolved && iris.length>=2 && connectorCount===iris.length;
  if (predicate===OWLGRED_OWL+'sameAs') {
    ontology._sameIndividualGroups.push({id:groupId,members:iris,complete});
  }
  if (predicate===OWLGRED_OWL+'differentFrom') {
    const annotations = (ontology._compartmentIndex[groupId]?.all ?? []).filter(row=>
      row.name==='Annotation' && !emptyConfiguredAxiomRow(row,'Annotation'));
    ontology._differentIndividualGroups.push({id:groupId,members:iris,
      complete,
      hasAnnotations:annotations.length>0,
      unrecognizedAnnotations:annotations.some(row=>!readConfiguredAxiomRow(row,'Annotation',ontology.prefixes))});
  }

  // Never replace an incomplete group with a smaller, incorrect axiom.
  if (unresolved || members.size < 2) {
    individualPending(ctx, diagnostics, 'connectors',
      `cannot reconstruct group completely: ${members.size} distinct ` +
      `individuals found in ${connectorCount} Line connectors`);
    return;
  }

  // Every Object connected to the box gets every OTHER Object, regardless
  // of connector order or direction. Duplicate connector lines are harmless.
  for (let i = 0; i < iris.length; i++) {
    for (let j = i + 1; j < iris.length; j++) {
      individualAddSymmetricRelation(ontology, iris[i], iris[j], predicate);
    }
  }

  if (predicate === OWLGRED_OWL + 'differentFrom') {
    // The graphical DifferentIndivids box also expresses an OWL
    // AllDifferent group. Keep it in addition to the pairwise view.
    const found = ontology.allDifferent.some(group =>
      Array.isArray(group) && group.length === iris.length &&
      [...group].sort().every((iri, i) => iri === iris[i]));
    if (!found) ontology.allDifferent.push(iris);
  }
}

async function readSameAsIndivids(ctx, ontology, diagnostics) {
  readIndividualRelationGroup(ctx, ontology, diagnostics, OWLGRED_OWL + 'sameAs');
}

async function readDifferentIndivids(ctx, ontology, diagnostics) {
  readIndividualRelationGroup(ctx, ontology, diagnostics, OWLGRED_OWL + 'differentFrom');
}

// ---------------------------------------------------------------
// Assertion boxes (ObjectPropertyAssertion and DataPropertyAssertion).
//
// export_OWLGrEd.saveOntologyInFormatOwlgred() navigates:
//   ObjectPropertyAssertion: ["end", "start"]  = source Object
//                            ["start", "end"]  = target Object
//   DataPropertyAssertion:   ["end", "start"]  = source Object
// Connectors have graphical type linePropertyObject.
//
// Property assertions are *not* declarations of property domain or range.
// Qualifiers are annotations on the OWL axiom, not annotations on the
// individual/property. The saveOntologyN3() fact schema does not have a
// lossless axiom-annotation slot; retain them in diagnostics instead.
// ---------------------------------------------------------------

function assertionBoxConnections(ctx, diagnostics, requireTarget) {
  const boxId = ctx.element._id;
  const incoming = new Map();
  const outgoing = new Map();
  let invalid = false;

  for (const line of (ctx.linksByElementId.get(boxId) || [])) {
    const lineType = ctx.elementTypesById.get(line.elementTypeId)?.name;
    if (lineType !== 'linePropertyObject') continue;

    let connectedElement;
    let direction;
    if (line.endElement === boxId && line.startElement !== boxId) {
      direction = 'incoming';
      connectedElement = ctx.elementsById.get(line.startElement);
    } else if (line.startElement === boxId && line.endElement !== boxId) {
      direction = 'outgoing';
      connectedElement = ctx.elementsById.get(line.endElement);
    } else {
      invalid = true;
      individualPending(ctx, diagnostics, 'linePropertyObject',
        `connector ${line._id} has invalid/self-referencing endpoints`);
      continue;
    }

    const connectedType = connectedElement &&
      ctx.elementTypesById.get(connectedElement.elementTypeId)?.name;
    if (connectedType !== 'Object' || connectedElement.type !== 'Box') {
      invalid = true;
      individualPending(ctx, diagnostics, 'linePropertyObject',
        `connector ${line._id} ${direction} endpoint must be an Object box; ` +
        `found ${String(connectedType ?? 'missing')}`);
      continue;
    }

    (direction === 'incoming' ? incoming : outgoing)
      .set(connectedElement._id, connectedElement);
  }

  if (incoming.size !== 1) {
    invalid = true;
    individualPending(ctx, diagnostics, 'linePropertyObject',
      `expected exactly one incoming Object -> assertion-box connector; found ${incoming.size}`);
  }
  if (requireTarget && outgoing.size !== 1) {
    invalid = true;
    individualPending(ctx, diagnostics, 'linePropertyObject',
      `expected exactly one outgoing assertion-box -> Object connector; found ${outgoing.size}`);
  }
  if (!requireTarget && outgoing.size > 0) {
    invalid = true;
    individualPending(ctx, diagnostics, 'linePropertyObject',
      'DataPropertyAssertion has an unexpected outgoing Object connector; ' +
      'its target is a literal Value, not an Object box');
  }
  if (invalid) return null;  // Never invent a partially connected assertion.

  return {
    sourceElement: [...incoming.values()][0],
    targetElement: requireTarget ? [...outgoing.values()][0] : null
  };
}

function assertionBoxProperty(ctx, ontology, diagnostics, isData) {
  const raw = ctx.getInput('Property') ?? ctx.getValue('Property');
  if (typeof raw !== 'string' || !raw.trim()) {
    individualPending(ctx, diagnostics, 'Property', 'missing assertion property');
    return null;
  }
  const propertyName = raw.trim();
  const iri = classAtomicNameIri(propertyName, ontology.prefixes);
  if (!iri) {
    individualPending(ctx, diagnostics, 'Property',
      `unresolved assertion property: ${propertyName}`);
    return null;
  }
  return { iri, name: propertyName, isData };
}

function readAssertionBoxQualifiers(ctx, ontology, diagnostics, factKey) {
  const annotations = [];
  for (const row of ctx.getRows('Qualifiers')) {
    const propertyName = classRowField(row, 'Qualifiers', 'Property');
    const value = classRowField(row, 'Qualifiers', 'Value');
    const typeName = classRowField(row, 'Qualifiers', 'Type');
    const anyPresent = [propertyName, value, typeName]
      .some(v => v != null && String(v).trim() !== '');
    if (!anyPresent) continue;

    const propertyIri = typeof propertyName === 'string'
      ? classAnnotationIri(propertyName, ontology.prefixes) : null;
    const dt = typeName == null || String(typeName).trim() === ''
      ? OWLGRED_XSD + 'string'
      : readNamedDatatypeIri(String(typeName), ontology.prefixes);
    if (!propertyIri || value == null || !dt) {
      individualPending(ctx, diagnostics, 'Qualifiers',
        `unresolved axiom qualifier (property=${String(propertyName)}, ` +
        `value=${String(value)}, type=${String(typeName)})`);
      continue;
    }
    annotations.push({ p: propertyIri, v: String(value), dt, lang: null });
  }

  if (annotations.length) {
    diagnostics.axiomQualifiers ||= [];
    diagnostics.axiomQualifiers.push({
      elementId: ctx.element._id, assertionType: ctx.typeName,
      fact: factKey, annotations
    });
    individualPending(ctx, diagnostics, 'Qualifiers',
      `${annotations.length} axiom-level qualifier(s) retained in ` +
      'diagnostics.axiomQualifiers; saveOntologyN3() objFacts/dataFacts ' +
      'have no equivalent axiom-annotation field');
  }
}

async function readObjectPropertyAssertion(ctx, ontology, diagnostics) {
  const connected = assertionBoxConnections(ctx, diagnostics, true);
  if (!connected) return;

  const subjectIri = individualIriFromGraphicalElement(
    connected.sourceElement, ctx, ontology, diagnostics, 'source Object');
  const objectIri = individualIriFromGraphicalElement(
    connected.targetElement, ctx, ontology, diagnostics, 'target Object');
  const prop = assertionBoxProperty(ctx, ontology, diagnostics, false);
  if (!subjectIri || !objectIri || !prop) return;

  const fact = {
    p: prop.iri, object: objectIri,
    negative: associationTruthy(ctx.getInput('isNegative') ?? ctx.getValue('isNegative'))
  };
  // Mentioning a property in an assertion does not imply domain/range.
  associationEnsureProperty(ontology, prop.iri, prop.name);
  individualPushObjFact(individualEnsure(ontology, subjectIri), fact);
  readAssertionBoxQualifiers(ctx, ontology, diagnostics,
    { subject: subjectIri, ...fact });
}

async function readDataPropertyAssertion(ctx, ontology, diagnostics) {
  const connected = assertionBoxConnections(ctx, diagnostics, false);
  if (!connected) return;
  const subjectIri = individualIriFromGraphicalElement(
    connected.sourceElement, ctx, ontology, diagnostics, 'source Object');
  const prop = assertionBoxProperty(ctx, ontology, diagnostics, true);
  if (!subjectIri || !prop) return;

  const literal = ctx.getInput('Value') ?? ctx.getValue('Value');
  if (literal == null || String(literal) === '') {
    // Match the exporter's guard (Property && Value); a blank box is not
    // sufficient evidence of an asserted empty-string RDF literal.
    individualPending(ctx, diagnostics, 'Value',
      'missing/empty assertion literal; no data fact was constructed');
    return;
  }

  const typeName = ctx.getInput('Type') ?? ctx.getValue('Type');
  const dt = typeName == null || String(typeName).trim() === ''
    ? OWLGRED_XSD + 'string'
    : readNamedDatatypeIri(String(typeName), ontology.prefixes);
  if (!dt) {
    individualPending(ctx, diagnostics, 'Type',
      `unresolved literal datatype: ${String(typeName)}`);
    return;
  }

  const fact = {
    p: prop.iri, value: String(literal), dt, lang: null,
    negative: associationTruthy(ctx.getInput('isNegative') ?? ctx.getValue('isNegative'))
  };
  individualEnsureDataProperty(ontology, prop.iri, prop.name);
  individualPushDataFact(individualEnsure(ontology, subjectIri), fact);
  readAssertionBoxQualifiers(ctx, ontology, diagnostics,
    { subject: subjectIri, ...fact });
}

async function readLinePropertyObject(ctx, ontology, diagnostics) {
  // No additional axiom: the assertion box resolves both connectors.
  // Validate graphical endpoints; the relevant box reader validates the
  // entire topology and reports missing/ambiguous connections.
  const startType = ctx.startElement &&
    ctx.elementTypesById.get(ctx.startElement.elementTypeId)?.name;
  const endType = ctx.endElement &&
    ctx.elementTypesById.get(ctx.endElement.elementTypeId)?.name;
  const assertions = new Set(['ObjectPropertyAssertion', 'DataPropertyAssertion']);
  const valid = (startType === 'Object' && assertions.has(endType)) ||
    (assertions.has(startType) && endType === 'Object');
  if (!valid) {
    individualPending(ctx, diagnostics, 'linePropertyObject',
      `unsupported connector endpoints: ${String(startType)} -> ${String(endType)}`);
  }
}

// ---------------------------------------------------------------
// Additional graphical readers: InstanceOf, ObjectList, ComplementOf,
// Annotation/Connector, Classifier, and GeneralizationProperty.
// ---------------------------------------------------------------

function readerNamedCompartment(element, ctx, compartmentName) {
  const compartment = (ctx.compartmentsByElementId.get(element._id) || [])
    .find(c => ctx.compartmentTypesById.get(c.compartmentTypeId)?.name === compartmentName);
  return compartment?.input ?? compartment?.value ?? null;
}

function readerOtherEndpoint(line, elementId, ctx) {
  const id = line.startElement === elementId ? line.endElement :
    line.endElement === elementId ? line.startElement : null;
  return id ? ctx.elementsById.get(id) || null : null;
}

async function readInstanceOf(ctx, ontology, diagnostics) {
  // Config/export: ClassAssertion($getClassExpr(/end) $getObjectExpr(/start)).
  const individualIri = individualIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, 'startElement');
  const classIri = classIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, ctx.element._id);
  if (!individualIri) return;
  if (!classIri) {
    const target = ctx.endElement;
    if (target?.type==='Box' && ctx.elementTypesById.get(target.elementTypeId)?.name==='Class' &&
        !String(readerNamedCompartment(target,ctx,'Name') ?? '').trim()) {
      const rows = (ctx.compartmentsByElementId.get(target._id) ?? []).filter(row=>
        ctx.compartmentTypesById.get(row.compartmentTypeId)?.name==='EquivalentClasses');
      const text = rows.length===1 ? classRowField({record:rows[0]},'EquivalentClasses','EquivalentClass') : null;
      ontology._anonymousInstanceOf.push({iri:individualIri,elementId:ctx.element._id,targetId:target._id,text});
    }
    return;
  }
  classAddUnique(individualEnsure(ontology, individualIri).types, classIri);
  classAddUnique(individualEnsureClass(ontology, classIri).instances, individualIri);
}

function readerObjectListJSON(row, ctx, diagnostics) {
  const node = classRowNode(row, 'Individuals')?.Individual;
  // The editor can store a table-display string in input and the JSON
  // payload in value (or the inverse, depending on its version). Never
  // discard a valid JSON value just because the other field is formatted.
  if (node?.input == null && node?.value == null) return [];
  for (const raw of [node?.input, node?.value]) {
    if (Array.isArray(raw)) return raw;
    if (typeof raw !== 'string' || !raw.trim()) continue;
    try {
      const items = JSON.parse(raw);
      if (Array.isArray(items)) return items;
    } catch { /* Try the other storage field. */ }
  }
  individualPending(ctx, diagnostics, 'Individuals',
    'Individual cell must contain a JSON array (as in the OWLGrEd exporter)');
  return [];
}

async function readObjectList(ctx, ontology, diagnostics) {
  const className = ctx.getInput('ClassName') ?? ctx.getValue('ClassName');
  const classIri = classAtomicNameIri(className, ontology.prefixes);
  if (!classIri) {
    individualPending(ctx, diagnostics, 'ClassName',
      `ObjectList has missing or non-atomic ClassName: ${String(className ?? '')}`);
    return;
  }
  const cls = individualEnsureClass(ontology, classIri, className);
  for (const row of ctx.getRows('Individuals')) {
    const items = readerObjectListJSON(row, ctx, diagnostics);
    // Each editor row is a JSON list. The exporter uses its FIRST item
    // as the subject for property facts in this row.
    const first = items[0];
    const firstIri = first?.id === 'IRI'
      ? classAtomicNameIri(first.value, ontology.prefixes) : null;
    for (const item of items) {
      if (!item || typeof item !== 'object') continue;
      if (item.id === 'IRI') {
        const iri = classAtomicNameIri(item.value, ontology.prefixes);
        if (!iri) {
          individualPending(ctx, diagnostics, 'Individuals',
            `unresolved individual IRI: ${String(item.value)}`);
          continue;
        }
        const ind = individualEnsure(ontology, iri, item.value);
        classAddUnique(ind.types, classIri);
        classAddUnique(cls.instances, iri);
        continue;
      }
      if (!firstIri) {
        individualPending(ctx, diagnostics, 'Individuals',
          'property assertion has no leading IRI individual in its row');
        continue;
      }
      if (typeof item.name !== 'string' || !item.name.trim()) {
        individualPending(ctx, diagnostics, 'Individuals', 'property assertion missing name');
        continue;
      }
      const propertyIri = classAtomicNameIri(item.name, ontology.prefixes);
      if (!propertyIri) {
        individualPending(ctx, diagnostics, 'Individuals',
          `cannot resolve property: ${item.name}`);
        continue;
      }
      const subject = individualEnsure(ontology, firstIri, first.value);
      if (typeof item.id === 'string' && item.id.endsWith('_out')) {
        const objectIri = classAtomicNameIri(item.value, ontology.prefixes);
        if (!objectIri) {
          individualPending(ctx, diagnostics, 'Individuals',
            `cannot resolve object-property target: ${String(item.value)}`);
          continue;
        }
        individualEnsure(ontology, objectIri, item.value);
        associationEnsureProperty(ontology, propertyIri, item.name);
        individualPushObjFact(subject, {
          p: propertyIri, object: objectIri, negative: false
        });
      } else {
        // Exporter creates an untyped literal for other JSON entries.
        individualEnsureDataProperty(ontology, propertyIri, item.name);
        individualPushDataFact(subject, {
          p: propertyIri, value: String(item.value ?? ''),
          dt: OWLGRED_XSD + 'string', lang: null, negative: false
        });
      }
    }
  }
  // VisibleIndividualCount is a UI setting, not an ontology assertion.
}

async function readComplementOf(ctx, ontology, diagnostics) {
  const left = classIriFromGraphicalElement(
    ctx.startElement, ctx, ontology, diagnostics, ctx.element._id);
  const right = classIriFromGraphicalElement(
    ctx.endElement, ctx, ontology, diagnostics, ctx.element._id);
  if (!left || !right) return;
  if (left === right) {
    classRelationPending(ctx, diagnostics, 'self-complement class link');
    return;
  }
  // EquivalentClasses(A, ObjectComplementOf(B)) implies the reverse too.
  classAddUnique(ontology.classes[left].complementOf, right);
  classAddUnique(ontology.classes[right].complementOf, left);
}

function readerGetAnnotationBucket(ontology, typeName, iri, prefixed) {
  switch (typeName) {
    case 'Class': return individualEnsureClass(ontology, iri, prefixed);
    case 'Object': return individualEnsure(ontology, iri, prefixed);
    case 'AnnotationProperty': {
      const prop = ontology.annotationProperties[iri] ||= {
        iri, prefixed, kind: 'AnnotationProperty', annotations: [],
        domain: [], range: [], superProperties: [], Qualifiers: []
      };
      ontology.isAnnotationProp.add(iri);
      return prop;
    }
    case 'DataType': {
      return ontology.dataTypes[iri] ||= {
        iri, prefixed, kind: 'Datatype', annotations: [], base: null,
        restrictions: [], equivalentDatatypes: [], disjointDatatypes: []
      };
    }
    case 'ObjectProperty': return associationEnsureProperty(ontology, iri, prefixed);
    case 'DataProperty': return dataPropertyEnsure(ontology, iri, prefixed);
    default: return null;
  }
}

function readerAnnotationTargets(ctx, diagnostics) {
  const targets = new Map();
  let hasInvalidConnector = false;
  for (const line of ctx.linksByElementId.get(ctx.element._id) || []) {
    const type = ctx.elementTypesById.get(line.elementTypeId)?.name;
    if (type !== 'Connector') {
      individualPending(ctx, diagnostics, 'Connector',
        `unexpected ${type || 'unknown'} line to Annotation (${line._id})`);
      hasInvalidConnector = true;
      continue;
    }
    const element = readerOtherEndpoint(line, ctx.element._id, ctx);
    if (element) targets.set(element._id, element);
    else {
      individualPending(ctx, diagnostics, 'Connector',
        `Connector ${line._id} has no other endpoint`);
      hasInvalidConnector = true;
    }
  }
  return { targets: [...targets.values()], hasInvalidConnector };
}

// Keep graphical Annotation ownership separately from the Class/Object
// textual rows. Several boxes can encode different values of the same
// property, so the generic element semantic key alone is insufficient.
function indexConnectedAnnotations(ontology, linksByElementId) {
  const elements = ontology._diagramElements;
  const index = ontology._compartmentIndex;
  const targets = new Map(), records = [];
  const input = (rows,name) => {
    const row = rows.find(row=>row.name===name);
    return row?.input ?? row?.value;
  };
  const names = new Map();
  for (const graphic of Object.values(elements)) {
    const bucket = {Class:'classes',Object:'individuals'}[graphic.elementTypeName];
    if (!bucket || graphic.type!=='Box') continue;
    const rows = index[graphic.elementId]?.all?.filter(row=>row.name==='Name') ?? [];
    const iri = classAtomicNameIri(input(rows,'Name'),ontology.prefixes);
    if (!iri || rows.length!==1) continue;
    const target = {graphic,bucket,iri,name:rows[0]};
    targets.set(graphic.elementId,target);
    if (!names.has(iri)) names.set(iri,[]);
    names.get(iri).push(target);
  }
  for (const box of Object.values(elements)) {
    if (box.elementTypeName!=='Annotation' || box.type!=='Box') continue;
    const rows = index[box.elementId]?.all ?? [];
    const touching = (linksByElementId.get(box.elementId) ?? []).map(line=>elements[line._id]);
    const property = input(rows,'Property');
    const p = classAnnotationIri(input(rows,'AnnotationType'),ontology.prefixes);
    const value = decodeConnectedAnnotationValue(input(rows,'Value'),input(rows,'Language'));
    const direct = new Map(touching.flatMap(line=>{
      const id = line.startElement===box.elementId ? line.endElement : line.startElement;
      return targets.has(id) ? [[id,targets.get(id)]] : [];
    }));
    if (property) for (const target of names.get(classAtomicNameIri(property,ontology.prefixes)) ?? [])
      direct.set(target.graphic.elementId,target);
    for (const target of direct.values()) {
      const [connector] = touching;
      const connectorRows = index[connector?.elementId]?.all ?? [];
      const safe = !property && p && value && !box.targetId &&
        touching.length===1 && connector.type==='Line' && connector.elementTypeName==='Connector' &&
        !connector.targetId && !(linksByElementId.get(connector.elementId)?.length) && !connectorRows.length &&
        target.graphic.semanticKeyStatus==='unique' && names.get(target.iri).length===1 &&
        new Set(rows.map(row=>row.name)).size===rows.length &&
        rows.every(row=>['AnnotationType','Value','Language','Property'].includes(row.name) &&
          row.subCompartments==null);
      records.push({bucket:target.bucket,iri:target.iri,p,annotation:value,boxId:box.elementId,
        targetId:target.graphic.elementId,connectorId:connector?.elementId ?? null,ambiguous:!safe});
    }
  }
  ontology._connectedAnnotations = records;
}

async function readAnnotation(ctx, ontology, diagnostics) {
  const propertyName = ctx.getInput('AnnotationType') ?? ctx.getValue('AnnotationType');
  const value = ctx.getInput('Value') ?? ctx.getValue('Value');
  const language = ctx.getInput('Language') ?? ctx.getValue('Language');
  if (value == null || String(value) === '' ||
      propertyName == null || !String(propertyName).trim()) {
    individualPending(ctx, diagnostics, 'AnnotationType/Value',
      'Annotation box missing annotation property or value');
    return;
  }
  const { targets, hasInvalidConnector } = readerAnnotationTargets(ctx, diagnostics);
  const explicitTarget = ctx.getInput('Property') ?? ctx.getValue('Property');
  if (typeof explicitTarget === 'string' && explicitTarget.trim()) {
    // The exporter gives /Property precedence over graphical Connectors.
    const iri = classAtomicNameIri(explicitTarget, ontology.prefixes);
    if (!iri) {
      individualPending(ctx, diagnostics, 'Property',
        `unresolved explicit annotation subject: ${explicitTarget}`);
      return;
    }
    const entity = [ontology.classes, ontology.individuals, ontology.objectProperties,
      ontology.dataProperties, ontology.annotationProperties, ontology.dataTypes]
      .map(collection => collection[iri]).find(Boolean);
    if (entity) {
      if (entity===ontology.classes[iri] || entity===ontology.individuals[iri]) return;
      entity.annotations ||= [];
      classAddAnnotation(entity.annotations, propertyName, value, language,
        ontology, ctx, diagnostics);
    } else if (iri === ontology.ontology?.iri) {
      ontology.ontology.annotations ||= [];
      classAddAnnotation(ontology.ontology.annotations, propertyName, value, language,
        ontology, ctx, diagnostics);
    } else {
      // A property name may target an entity not represented by a box.
      // Without its kind, do not guess which collection to put it in.
      ontology.unprocessedAxioms.push({
        type: 'AnnotationAssertion', subject: iri,
        property: classAnnotationIri(propertyName, ontology.prefixes),
        value: String(value), language: language || null
      });
      individualPending(ctx, diagnostics, 'Property',
        `unrepresented explicit annotation target ${iri} retained in unprocessedAxioms`);
    }
    return;
  }
  if (hasInvalidConnector) return;
  if (!targets.length) {
    ontology.ontology ||= { iri: ontology.prefixes[''] || null, annotations: [] };
    ontology.ontology.annotations ||= [];
    classAddAnnotation(ontology.ontology.annotations, propertyName, value, language,
      ontology, ctx, diagnostics);
    if (classAnnotationIri(String(propertyName), ontology.prefixes))
      (ontology.ontology._annotationBoxes ||= []).push({elementId:ctx.element._id});
    return;
  }
  for (const element of targets) {
    const typeName = ctx.elementTypesById.get(element.elementTypeId)?.name;
    // The exporter supports Class, Object, AnnotationProperty, DataType.
    // ObjectProperty/DataProperty boxes are also named annotatable entities.
    const name = readerNamedCompartment(element, ctx, 'Name');
    const iri = classAtomicNameIri(name, ontology.prefixes);
    if (!iri || element.type !== 'Box') {
      individualPending(ctx, diagnostics, 'Connector',
        `annotation target ${element._id} has no named Box IRI (type ${typeName})`);
      continue;
    }
    if (typeName==='Class' || typeName==='Object') continue;
    const bucket = readerGetAnnotationBucket(ontology, typeName, iri, name);
    if (!bucket) {
      individualPending(ctx, diagnostics, 'Connector',
        `unsupported annotation target type ${typeName} (${element._id})`);
      continue;
    }
    bucket.annotations ||= [];
    classAddAnnotation(bucket.annotations, propertyName, value, language,
      ontology, ctx, diagnostics);
  }
}

async function readConnector(ctx, ontology, diagnostics) {
  // Every graphical Connector belongs to an Annotation box. The Annotation
  // reader handles both Connector orientations and any number of targets.
  const a = ctx.startElement && ctx.elementTypesById.get(ctx.startElement.elementTypeId)?.name;
  const b = ctx.endElement && ctx.elementTypesById.get(ctx.endElement.elementTypeId)?.name;
  if (!ctx.startElement || !ctx.endElement || (a !== 'Annotation' && b !== 'Annotation')) {
    individualPending(ctx, diagnostics, 'endpoints',
      'Connector must have an Annotation box at one endpoint');
  }
}

function readerEnumNames(ctx, diagnostics, isDatatype) {
  const rows = [];
  for (const row of ctx.getRows('Values')) {
    const name = classRowField(row, 'Values', 'Name');
    const notation = classRowField(row, 'Values', 'Notation');
    if (typeof name !== 'string' || (!isDatatype && !name.trim())) {
      individualPending(ctx, diagnostics, 'Values', 'enumeration row missing Name');
      continue;
    }
    rows.push({ name: isDatatype ? name : name.trim(), notation });
  }
  return rows;
}

/* Pending a decision on skos:notation.
function readerEnumNotation(ind, notation, iriPrefix, ontology, ctx, diagnostics) {
  if (notation != null && String(notation) !== '') {
    classAddAnnotation(ind.annotations, iriPrefix + ':notation', notation, null,
      ontology, ctx, diagnostics);
  }
}
*/

async function readClassifier(ctx, ontology, diagnostics) {
  const name = ctx.getInput('Name') ?? ctx.getValue('Name');
  const mode = String(ctx.getInput('ExportMode') ?? ctx.getValue('ExportMode') ?? '').trim();
  const iri = classAtomicNameIri(name, ontology.prefixes);
  if (!iri) {
    individualPending(ctx, diagnostics, 'Name',
      `Classifier has missing or non-atomic Name: ${String(name ?? '')}`);
    return;
  }
  const isDatatype = mode === 'Datatype enumeration (DataOneOf)' || mode === 'Datatype_enumeration';
  const rows = readerEnumNames(ctx, diagnostics, isDatatype);
  const skos = 'http://www.w3.org/2004/02/skos/core#';
  const escapeLiteral = value => String(value)
    .replace(/\\/g, '\\\\').replace(/"/g, '\\"');
  const addMembership = (individualIri, typeIri, displayName) => {
    const ind = individualEnsure(ontology, individualIri, displayName);
    classAddUnique(ind.types, typeIri);
    classAddUnique(individualEnsureClass(ontology, typeIri).instances, individualIri);
    return ind;
  };
  if (isDatatype) {
    const dt = ontology.dataTypes[iri] ||= {
      iri, prefixed: name, kind: 'Datatype', annotations: [], base: null,
      restrictions: [], equivalentDatatypes: [], disjointDatatypes: []
    };
    if (rows.length) dt.definitionExpression = `{ ${rows.map(r => `"${escapeLiteral(r.name)}"`).join(', ')} }`;
    readElementAnnotationRows(ctx, ontology, dt.annotations, diagnostics);
    return;
  }
  if (mode === 'Individual enumeration' || mode === 'Individual_enumeration' ||
      mode === 'Individual enumeration + SKOS' || mode === 'Individual_enumeration_SKOS') {
    const cls = individualEnsureClass(ontology, iri, name);
    readElementAnnotationRows(ctx, ontology, cls.annotations, diagnostics);
    const members = [];
    if (mode.includes('SKOS')) {
      ontology.prefixes.skos ||= skos;
      const schemeIri = classAtomicNameIri(name + 'ConceptScheme', ontology.prefixes);
      addMembership(schemeIri, skos + 'ConceptScheme', name + 'ConceptScheme');
      individualEnsureClass(ontology, skos + 'Concept');
      const inScheme = associationEnsureProperty(ontology, skos + 'inScheme', 'skos:inScheme');
      /* Pending a decision on skos:notation.
      const notationProp = ontology.annotationProperties[skos + 'notation'] ||= {
        iri: skos + 'notation', prefixed: 'skos:notation', kind: 'AnnotationProperty',
        annotations: [], domain: [], range: [], superProperties: [], Qualifiers: []
      };
      ontology.isAnnotationProp.add(notationProp.iri);
      */
      for (const row of rows) {
        const memberIri = classAtomicNameIri(row.name, ontology.prefixes);
        if (!memberIri) {
          individualPending(ctx, diagnostics, 'Values', `unresolved value: ${row.name}`);
          continue;
        }
        const ind = addMembership(memberIri, iri, row.name);
        addMembership(memberIri, skos + 'Concept', row.name);
        individualPushObjFact(ind, { p: inScheme.iri, object: schemeIri, negative: false });
        // readerEnumNotation(ind, row.notation, 'skos', ontology, ctx, diagnostics);
        members.push({ iri: memberIri, name: row.name });
      }
    } else {
      for (const row of rows) {
        const memberIri = classAtomicNameIri(row.name, ontology.prefixes);
        if (!memberIri) {
          individualPending(ctx, diagnostics, 'Values', `unresolved value: ${row.name}`);
          continue;
        }
        addMembership(memberIri, iri, row.name);
        members.push({ iri: memberIri, name: row.name });
        if (row.notation != null && String(row.notation) !== '') {
          const notationIri = 'http://lumii.lv/2011/1.0/extended#notation';
          ontology.prefixes.ex ||= 'http://lumii.lv/2011/1.0/extended#';
          ontology.annotationProperties[notationIri] ||= {
            iri: notationIri, prefixed: 'ex:notation', kind: 'AnnotationProperty',
            annotations: [], domain: [], range: [], superProperties: [], Qualifiers: []
          };
          ontology.isAnnotationProp.add(notationIri);
          classAddAnnotation(ontology.individuals[memberIri].annotations,
            'ex:notation', row.notation, null, ontology, ctx, diagnostics);
        }
      }
    }
    // EquivalentClasses(C, ObjectOneOf(...)) is serialized by saveOntologyN3
    // as a class expression, not as a list of direct equivalentClass IRIs.
    const closed = ctx.getInput('ClosedClassifier') ?? ctx.getValue('ClosedClassifier');
    if (members.length && closed !== false && closed !== 'false') {
      classAddUnique((cls.equivalentClassExpressions ||= []),
        `{ ${members.map(r => r.name).join(', ')} }`);
    }
    const different = ctx.getInput('DifferentIndividuals') ?? ctx.getValue('DifferentIndividuals');
    if (members.length >= 2 && different !== false && different !== 'false') {
      const iris = [...new Set(members.map(r => r.iri))].sort();
      ontology._differentObjectListGroups.push(iris);
      if (!ontology.allDifferent.some(group =>
        group.length === iris.length && [...group].sort().every((x, i) => x === iris[i]))) {
        ontology.allDifferent.push(iris);
      }
      for (let i = 0; i < iris.length; i++) {
        for (let j = i + 1; j < iris.length; j++) {
          individualAddSymmetricRelation(ontology, iris[i], iris[j], OWLGRED_OWL + 'differentFrom');
        }
      }
    }
    return;
  }
  if (mode === 'SKOS vocabulary' || mode === 'SKOS_vocabulary') {
    ontology.prefixes.skos ||= skos;
    (ontology._classifierSchemes ||= new Set()).add(iri);
    const scheme = individualEnsure(ontology, iri, name);
    classAddUnique(scheme.types, skos + 'ConceptScheme');
    classAddUnique(individualEnsureClass(ontology, skos + 'ConceptScheme').instances, iri);
    individualEnsureClass(ontology, skos + 'Concept');
    const inScheme = associationEnsureProperty(ontology, skos + 'inScheme', 'skos:inScheme');
    /* Pending a decision on skos:notation.
    const notationProp = ontology.annotationProperties[skos + 'notation'] ||= {
      iri: skos + 'notation', prefixed: 'skos:notation', kind: 'AnnotationProperty',
      annotations: [], domain: [], range: [], superProperties: [], Qualifiers: []
    };
    ontology.isAnnotationProp.add(notationProp.iri);
    */
    for (const row of rows) {
      const memberIri = classAtomicNameIri(row.name, ontology.prefixes);
      if (!memberIri) {
        individualPending(ctx, diagnostics, 'Values', `unresolved value: ${row.name}`);
        continue;
      }
      const ind = addMembership(memberIri, skos + 'Concept', row.name);
      individualPushObjFact(ind, { p: inScheme.iri, object: iri, negative: false });
      // readerEnumNotation(ind, row.notation, 'skos', ontology, ctx, diagnostics);
    }
    return;
  }
  individualPending(ctx, diagnostics, 'ExportMode',
    `unsupported Classifier export mode: ${mode || '(empty)'}`);
}

async function readGeneralizationProperty(ctx, ontology, diagnostics) {
  const resolve = (element, endpoint) => {
    if (!element) {
      individualPending(ctx, diagnostics, endpoint, 'missing property endpoint');
      return null;
    }
    const typeName = ctx.elementTypesById.get(element.elementTypeId)?.name;
    const kind = typeName === 'DataProperty' ? 'data' :
      typeName === 'ObjectProperty' || typeName === 'Association' ? 'object' : null;
    if (!kind) {
      individualPending(ctx, diagnostics, endpoint,
        `unsupported GeneralizationProperty endpoint ${typeName || 'unknown'}`);
      return null;
    }
    const name = readerNamedCompartment(element, ctx, 'Name');
    const iri = classAtomicNameIri(name, ontology.prefixes);
    if (!iri) {
      individualPending(ctx, diagnostics, endpoint,
        `unresolved GeneralizationProperty endpoint name: ${String(name ?? '')}`);
      return null;
    }
    return { iri, name, kind, typeName };
  };
  const sub = resolve(ctx.startElement, 'startElement');
  const sup = resolve(ctx.endElement, 'endElement');
  if (!sub || !sup) return;
  if (sub.kind !== sup.kind) {
    individualPending(ctx, diagnostics, 'endpoints',
      `property kind mismatch (${sub.kind} vs ${sup.kind})`);
    return;
  }
  if (sub.iri === sup.iri) return;
  const collection = sub.kind === 'data' ? 'dataProperties' : 'objectProperties';
  const ensure = sub.kind === 'data' ? dataPropertyEnsure : associationEnsureProperty;
  ensure(ontology, sup.iri, sup.name);
  const child = ensure(ontology, sub.iri, sub.name);
  classAddUnique((child.superProperties ||= []), sup.iri);
  ontology._propertyRelationOwners.push({
    bucket:collection,field:'superProperties',propertyIri:sub.iri,references:[sup.iri],
    representation:'hierarchy',elementId:ctx.element._id,
    sourceId:ctx.startElement._id,targetId:ctx.endElement._id,
    ambiguous:sub.typeName==='Association' || sup.typeName==='Association'
  });
}

// ---------------------------------------------------------------
// HANDLER STUBS: one per configured element type.
// We can implement them one at a time in subsequent steps.
// ctx.rows includes nested raw data, ctx.getRows(name) selects repeated rows.
// ---------------------------------------------------------------

const todo = name => async (ctx, ontology, diagnostics) => {
  diagnostics.pending.push({ type: name, elementId: ctx.element._id, reason: 'semantic handler TODO' });
};

const readers = {
  // Box types (22 in owlgred_latest(1).json):
  Class: readClass,
  Classifier: readClassifier,
  HorizontalFork: readHorizontalFork,
  Object: readObject,
  RestrictionIndividual: todo('RestrictionIndividual'),
  DifferentIndivids: readDifferentIndivids,
  SameAsIndivids: readSameAsIndivids,
  SuperClass: todo('SuperClass'),
  Annotation: readAnnotation,
  AnnotationProperty: readAnnotationProperty,
  DataType: readDataType,
  RestrictionClass: todo('RestrictionClass'),
  EquivalentClasses: readEquivalentClassesGroup,
  DisjointClasses: readDisjointClassesGroup,
  ObjectProperty: readObjectProperty,
  DataProperty: readDataProperty,
  PropertyClass: todo('PropertyClass'),
  ObjectPropertyAssertion: readObjectPropertyAssertion,
  DataPropertyAssertion: readDataPropertyAssertion,
  PropertyObject: todo('PropertyObject'),
  ObjectList: readObjectList,
  Namespaces: readNamespaces,

  // Line types (20 configured; "Line" occurs twice with different IDs):
  Association: readAssociation,
  AssocToFork: readForkConnection,
  GeneralizationToFork: readForkConnection,
  InstanceOf: readInstanceOf,
  Line: readGenericLine,
  Connector: readConnector,
  Generalization: readGeneralization,
  Restriction: readRestriction,
  LinkObject: readLinkObject,
  DifferentIndivid: readDifferentIndivid,
  SameAsIndivid: readSameAsIndivid,
  // Historical desktop-only types: no semantic reader required in this web app.
  ConnectorDataType: async () => {},
  Attribute: async () => {},
  EquivalentClass: readEquivalentClass,
  Disjoint: readDisjoint,
  ComplementOf: readComplementOf,
  linePropertyClass: readLinePropertyClass,
  linePropertyObject: readLinePropertyObject,
  GeneralizationProperty: readGeneralizationProperty
};

// Public API. Returns the ontology-like state directly, NOT a wrapper.
export async function readExistingDiagram(options = {}) {
  const activeDiagram = Session.get('activeDiagram');
  const diagramId = options.diagramId ?? activeDiagram;
  if (!diagramId) throw new Error('No active diagramId');
  // The active diagram publication omits project/version fields. Capture the
  // session scope before asynchronous reads and verify it again on the server.
  const projectId = options.projectId ?? (diagramId === activeDiagram ? Session.get('activeProject') : null);
  const versionId = options.versionId ?? (diagramId === activeDiagram ? Session.get('versionId') : null);

  const diagram = await Diagrams.findOneAsync({ _id: diagramId });
  if (!diagram) throw new Error(`Diagram not found: ${diagramId}`);

  // Query by diagram ID; do not select by type name because the config
  // contains different ElementTypes both named "Line".
  const [elementTypes, elements, compartments, compartmentTypes] = await Promise.all([
    ElementTypes.find({ diagramTypeId: diagram.diagramTypeId }).fetchAsync(),
    Elements.find({ diagramId }).fetchAsync(),
    Compartments.find({ diagramId }).fetchAsync(),
    CompartmentTypes.find({ diagramTypeId: diagram.diagramTypeId }).fetchAsync()
  ]);

  const ontology = makeOntologyReadState();
  // The export module defaults to this namespace when there is no
  // Namespaces box (export_OWLGrEd.js lines 99-101).
  const hasNamespaceBox = elementTypes.some(t => t.name === 'Namespaces' &&
    elements.some(e => e.elementTypeId === t._id));
  if (!hasNamespaceBox) {
    ontology.prefixes[''] = 'http://owlgred.lumii.lv/web/2026#';
    ontology.ontology = { iri: ontology.prefixes[''], iriSource: 'defaultNamespace', annotations: [] };
  }
  const diagnostics = { pending: [], missingType: [], visited: [], missingCompartmentTypes: [],
    unresolvedSemanticKeys: [], duplicateSemanticKeys: [] };
  const byElementTypeId = new Map();
  const elementTypesById = new Map(elementTypes.map(t => [t._id, t]));
  const byElementId = new Map(elements.map(e => [e._id, e]));
  const linksByElementId = new Map();
  const compartmentsByElementId = new Map();
  const compartmentTypesById = new Map(compartmentTypes.map(c => [c._id, c]));

  // Geometry is indexed independently from semantic handlers. This keeps
  // locations for ALL stored elements even if a handler is still a TODO.
  for (const element of elements) {
    ontology._diagramElements[element._id] = graphicalElementRecord(
      element, elementTypesById.get(element.elementTypeId));
  }

  for (const element of elements) {
    if (!byElementTypeId.has(element.elementTypeId)) byElementTypeId.set(element.elementTypeId, []);
    byElementTypeId.get(element.elementTypeId).push(element);
    if (element.type === 'Line') {
      // Index each link once per endpoint, including reversed orientations.
      for (const endpoint of new Set([element.startElement, element.endElement])) {
        if (!endpoint) continue;
        if (!linksByElementId.has(endpoint)) linksByElementId.set(endpoint, []);
        linksByElementId.get(endpoint).push(element);
      }
    }
  }
  for (const compartment of compartments) {
    if (!compartmentsByElementId.has(compartment.elementId)) compartmentsByElementId.set(compartment.elementId, []);
    compartmentsByElementId.get(compartment.elementId).push(compartment);
    if (!compartmentTypesById.has(compartment.compartmentTypeId)) {
      diagnostics.missingCompartmentTypes.push({ compartmentId: compartment._id, compartmentTypeId: compartment.compartmentTypeId });
    }
  }

  // Persist actual Compartment document IDs, including each repeated row,
  // and path addresses for embedded nested subcompartments.
  for (const element of elements) {
    const index = diagramCompartmentMetadata(
      compartmentsByElementId.get(element._id) || [], compartmentTypesById);
    ontology._compartmentIndex[element._id] = index;
    ontology._diagramElements[element._id].compartments = index.all;
  }

  // Namespaces, DataType and Classifier declarations first. Class Attributes
  // may refer to named datatypes OR datatype-enumeration Classifiers; both
  // must exist before readClass() decides data versus object properties.
  // Read Class boxes next, other boxes, HorizontalFork, then lines.
  const orderedTypes = [...elementTypes].sort((a, b) => {
    const rank = t => t.name === 'Namespaces' ? 0 :
      (t.name === 'DataType' || t.name === 'Classifier') ? 1 : t.name === 'Class' ? 2 :
      t.name === 'Annotation' ? 6 :
      t.name === 'HorizontalFork' ? 4 : t.type === 'Line' ? 5 : 3;
    return rank(a) - rank(b);
  });

  for (const elementType of orderedTypes) {
    if (options.axiomAnnotationsOnly && elementType.name!=='Namespaces') continue;
    const typeElements = byElementTypeId.get(elementType._id) || [];
    const reader = readers[elementType.name] || todo(elementType.name);

    for (const element of typeElements) {
      const ctx = makeElementContext({
        element,
        elementType,
        elementsById: byElementId,
        elementTypesById,
        linksByElementId,
        compartmentsByElementId,
        compartments: compartmentsByElementId.get(element._id) || [],
        compartmentTypesById
      });
      // Class attribute Type can refer to a Class box visited later.
      // Namespaces were processed first, so a full pre-index is safe here.
      if (elementType.name === 'Class') {
        ctx.knownClassIris = new Set();
        for (const type of elementTypes) {
          if (type.name !== 'Class') continue;
          for (const candidate of (byElementTypeId.get(type._id) || [])) {
            const candidateCompartments = compartmentsByElementId.get(candidate._id) || [];
            const nameCompartment = candidateCompartments.find(c =>
              compartmentTypesById.get(c.compartmentTypeId)?.name === 'Name');
            const candidateIri = classAtomicNameIri(nameCompartment?.input ?? nameCompartment?.value, ontology.prefixes);
            if (candidateIri) ctx.knownClassIris.add(candidateIri);
          }
        }
      }
      diagnostics.visited.push({
        elementId: element._id,
        typeId: elementType._id,
        typeName: elementType.name,
        rowCount: ctx.rows.length
      });

      // Optional examination hook: does not modify DB or ontology.
      if (options.onElement) await options.onElement(ctx);
      await reader(ctx, ontology, diagnostics);
    }
  }

  // After reading all boxes, some key properties may have acquired a kind
  // from Attributes belonging to a Class that was visited later.
  for (const cls of Object.values(ontology.classes)) {
    for (const key of cls.keys || []) {
      for (const property of key) {
        if (property.inverse) property.kind = 'object';
        else if (ontology.isDataProp.has(property.iri)) property.kind = 'data';
        else if (ontology.isObjectProp.has(property.iri)) property.kind = 'object';
      }
    }
  }

  // Attach box locations / Association line points to their named entities.
  // Perform this AFTER semantic readers, when all prefixes/records exist.
  if (!options.axiomAnnotationsOnly)
    attachGraphicalEntities(ontology, elements, elementTypesById,
      compartmentsByElementId, compartmentTypesById);

  // Resolve semantic identities after ALL readers and namespace declarations.
  // No MongoDB writes occur here. Incomplete/ambiguous keys must not be used
  // to delete or overwrite graphical elements during future synchronization.
  indexGraphicalSemantics(ontology, elements, elementTypesById,
    compartmentsByElementId, compartmentTypesById, linksByElementId,
    diagnostics);

  if (!options.axiomAnnotationsOnly) {
    for (const group of savedDisjointClassGroups(ontology)) {
      if (group.unnamed && !group.complete) diagnostics.pending.push({
        type:'DisjointClasses',elementId:group.id,compartment:'endpoints',
        reason:'An unnamed DisjointClasses operand or connector could not be resolved uniquely'
      });
    }
  }
  indexAxiomAnnotationRows(ontology, diagnostics, linksByElementId, compartmentTypes);
  indexConnectedAnnotations(ontology,linksByElementId);

  // If an element has a type ID not present in the runtime ElementTypes query,
  // report it rather than silently skipping it.
  const configuredTypeIds = new Set(elementTypes.map(t => t._id));
  for (const element of elements) {
    if (!configuredTypeIds.has(element.elementTypeId)) {
      diagnostics.missingType.push({ elementId: element._id, elementTypeId: element.elementTypeId });
    }
  }

  if (options.debug) {
    console.log('OWLGrEd diagram read:', diagramId);
    console.log('Element types:', elementTypes.length, 'Elements:', elements.length, 'Compartments:', compartments.length);
    console.log('Read diagnostics:', diagnostics);
    console.log('Partial ontology state:', ontology);
  }

  for (const [iri,individual] of Object.entries(ontology.individuals)) {
    if (individual.classNameExpression && !normalizeClassExpression(individual.classNameExpression,ontology,true)) {
      const owner = individual._graphics?.find(graphic=>graphic.elementTypeName==='Object');
      diagnostics.pending.push({type:'Object',elementId:owner?.elementId,compartment:'ClassName',
        reason:`Unresolved individual class expression for ${iri}`});
    }
  }

  // Optional nonsemantic results are available separately using an out parameter.
  // Keeps ontology's top-level structure identical to saveOntologyN3().
  if (options.diagnostics) Object.assign(options.diagnostics, diagnostics);
  ontology._deletionContext = {
    diagramId, projectId: diagram.projectId ?? projectId, versionId: diagram.versionId ?? versionId,
    diagramTypeId: diagram.diagramTypeId ?? null, pending: diagnostics.pending
  };
  return ontology;
}

// To start filling in the readers:
//   const details = {};
//   const oldOntology = await readExistingDiagram({ debug: true, diagnostics: details });
// WARNING: partial skeleton result -- do NOT compare it for destructive updates.
