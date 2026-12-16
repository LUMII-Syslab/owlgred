import { Meteor } from 'meteor/meteor';
import { Diagrams, ProjectsUsers } from '/imports/db/platform/collections';
import { is_project_version_reader, is_project_version_admin } from '../../../libs/platform/user_rights.js';
import './saveSyncAxiomInventory_OWLGrEd.js';

const categories = new Set(['unsupported', 'hidden']);
const validId = value => typeof value === 'string' && value.length > 0;

async function readableDiagram(query, userId) {
  if (!userId) return null;
  const diagram = await Diagrams.findOneAsync(query, {fields: {projectId: 1, versionId: 1, allowedGroups: 1}});
  if (!diagram?.projectId || !diagram.versionId) return null;

  const member = await ProjectsUsers.findOneAsync({projectId: diagram.projectId, userSystemId: userId},
    {fields: {role: 1}});
  const role = member?.role;
  if (!await is_project_version_reader(userId, diagram, role)) return null;

  // Project-wide readers and admins can read every diagram in their version.
  // Read access through a custom project group is scoped to its diagrams.
  const scope = {...query, projectId: diagram.projectId, versionId: diagram.versionId};
  if (role && role !== 'Admin' && role !== 'Reader' &&
      !await is_project_version_admin(userId, diagram)) {
    if (!diagram.allowedGroups?.includes(role)) return null;
    scope.allowedGroups = role;
  }
  return scope;
}

function categoryGroups(inventory, category) {
  if (category === 'hidden') return inventory.hidden;
  const groups = new Map();
  for (const entry of inventory.unsupported) {
    if (!groups.has(entry.reason)) groups.set(entry.reason, {label: entry.reason, axioms: []});
    groups.get(entry.reason).axioms.push(entry);
  }
  return [...groups.values()];
}

function describeEntry(entry, source) {
  if (typeof entry.functionalText==='string' && entry.functionalText)
    return {format:'Functional Syntax',text:entry.functionalText};
  const functional = typeof source?.sourceFunctionalSyntax === 'string' ? source.sourceFunctionalSyntax : '';
  const excerpts = (entry.functionalSpans ?? []).flatMap(({start, end}) =>
    Number.isInteger(start) && Number.isInteger(end) &&
      start >= 0 && start < end && end <= functional.length ? [functional.slice(start, end)] : []);
  if (excerpts.length) return {format: 'Functional Syntax', text: [...new Set(excerpts)].join('\n\n')};

  const quads = (entry.quadRefs ?? []).flatMap(index =>
    Number.isInteger(index) && index >= 0 && source?.sourceRdfQuads?.[index] ? [source.sourceRdfQuads[index]] : []);
  return {format: 'RDF statements', quads};
}

Meteor.methods({
  async 'owlgred.readImportAxiomInventory'(request) {
    const {diagramId, category, entryId} = request ?? {};
    if (!validId(diagramId) || !categories.has(category) || (entryId !== undefined && !validId(entryId))) {
      throw new Meteor.Error('owlgred-inventory-invalid-request', 'A diagram and an inventory category are required.');
    }

    const scope = await readableDiagram({_id: diagramId}, this.userId);
    if (!scope) {
      throw new Meteor.Error('owlgred-inventory-not-readable', 'The import inventory is available to project readers with access to this diagram.');
    }

    const fields = {
      'owlGrEdSyncAxiomInventory.schemaVersion': 1,
      ['owlGrEdSyncAxiomInventory.' + category]: 1,
      'owlGrEdImportSource.axiomInventoryDisabled': 1,
      'owlGrEdImportSource.axiomInventory.schemaVersion': 1,
      ['owlGrEdImportSource.axiomInventory.' + category]: 1
    };
    if (entryId) {
      fields['owlGrEdSyncAxiomInventory.quads'] = 1;
      fields['owlGrEdImportSource.source.sourceFunctionalSyntax'] = 1;
      fields['owlGrEdImportSource.source.sourceRdfQuads'] = 1;
    }
    const diagram = await Diagrams.findOneAsync(scope, {fields});
    const provenance = diagram?.owlGrEdImportSource;
    const savedImport = provenance?.axiomInventoryDisabled ? null : provenance?.axiomInventory;
    const savedSync = diagram?.owlGrEdSyncAxiomInventory;
    const hasCategory = inventory => inventory?.schemaVersion===1 && Array.isArray(inventory[category]);
    const fromImport = hasCategory(savedImport);
    const fromSync = hasCategory(savedSync);
    if (!fromImport && !fromSync) {
      const disabled = provenance?.axiomInventoryDisabled || savedImport?.schemaVersion===1 || savedSync?.schemaVersion===1;
      return disabled ? {available:false,disabled:true} : {available:false};
    }

    const importedGroups = fromImport ? categoryGroups(savedImport,category) : [];
    const importedIds = new Set(importedGroups.flatMap(group=>group.axioms.map(entry=>entry.id)));
    const groups = new Map();
    const add = (inventoryGroups, source, sync) => {
      for (const group of inventoryGroups) {
        const id = group.id ?? group.label;
        if (!groups.has(id)) groups.set(id,{id,label:group.label,axioms:[]});
        for (const entry of group.axioms) {
          // Older sync snapshots used the same ID format as full import.
          const visibleId = sync && importedIds.has(entry.id) ? 'sync:'+entry.id : entry.id;
          groups.get(id).axioms.push({entry,source,id:visibleId});
        }
      }
    };
    add(importedGroups,provenance?.source,false);
    if (fromSync) add(categoryGroups(savedSync,category),{sourceRdfQuads:savedSync.quads},true);

    if (entryId) {
      for (const group of groups.values()) {
        const match = group.axioms.find(axiom=>axiom.id===entryId);
        if (match) return describeEntry(match.entry,match.source);
      }
      throw new Meteor.Error('owlgred-inventory-axiom-missing', 'This axiom was not found in the selected inventory.');
    }

    return {
      available:true,
      source:fromImport && fromSync ? 'import-and-sync' : fromSync ? 'sync' : 'import',
      groups:[...groups.values()].map(group=>({
        id:group.id,label:group.label,
        axioms:group.axioms.map(({id,entry:{type,reason,setting,part,owner}})=>
          ({id,type,reason,setting,part,owner}))
      }))
    };
  }
});
