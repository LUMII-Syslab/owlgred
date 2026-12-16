import { Meteor } from 'meteor/meteor';
import { ReactiveVar } from 'meteor/reactive-var';
import { Session } from 'meteor/session';
import { Template } from 'meteor/templating';
import { formatImportAxiomRdf } from '../js/import/importAxiomInventory_OWLGrEd.js';
import './import_axiom_inventory_OWLGrEd.html';

const labels = {
  unsupported: 'Unsupported axioms',
  hidden: 'Hidden by import settings'
};
const partialLabels = {
  annotation: 'Annotation',
  subject: 'Subject',
  value: 'Value',
  disjointClasses: 'Disjoint classes',
  equivalentClasses: 'Equivalent classes'
};

const axiomTypeLabels = {
  AnnotationAssertion: 'Annotations',
  ClassAssertion: 'Class assertions',
  ComplementOf: 'Complements',
  DataPropertyAssertion: 'Data property assertions',
  DatatypeDefinition: 'Datatype definitions',
  Declaration: 'Declarations',
  DifferentIndividuals: 'Different individuals',
  DisjointClasses: 'Disjoint classes',
  DisjointProperties: 'Disjoint properties',
  DisjointUnion: 'Disjoint unions',
  EquivalentClasses: 'Equivalent classes',
  EquivalentProperties: 'Equivalent properties',
  HasKey: 'Keys',
  InverseObjectProperties: 'Inverse properties',
  NegativeDataPropertyAssertion: 'Negative data property assertions',
  NegativeObjectPropertyAssertion: 'Negative object property assertions',
  ObjectPropertyAssertion: 'Object property assertions',
  PropertyChain: 'Property chains',
  PropertyCharacteristic: 'Property characteristics',
  PropertyDomain: 'Domains',
  PropertyQualifier: 'Qualifiers',
  PropertyRange: 'Ranges',
  SameIndividual: 'Same individuals',
  SubClassOf: 'Subclasses',
  SubPropertyOf: 'Subproperties'
};

function groupAxiomsByType(axioms) {
  const subgroups = new Map();
  for (const entry of axioms) {
    const type = {
      annotation: 'AnnotationAssertion',
      disjointClasses: 'DisjointClasses',
      equivalentClasses: 'EquivalentClasses'
    }[entry.part] ?? entry.type;
    const label = axiomTypeLabels[type] ?? type?.replace(/([a-z])([A-Z])/g, '$1 $2') ?? 'Other axioms';
    if (!subgroups.has(label)) subgroups.set(label, []);
    subgroups.get(label).push(entry);
  }
  return [...subgroups.entries()].sort(([a], [b]) => a.localeCompare(b))
    .map(([label, axioms]) => ({label, count: axioms.length, axioms}));
}

function settingLabel(setting) {
  return setting?.replace(/Type_graph$/, ' · Graphically')
    .replace(/Type_text$/, ' · Textually')
    .replace(/Type_object$/, ' · As object')
    .replace(/([a-z])([A-Z])/g, '$1 $2')
    .replace(/Rdf12/g, 'RDF 1.2')
    .replace(/^show/, 'Show');
}

function axiomCount(count) {
  return count + (count === 1 ? ' axiom' : ' axioms');
}

async function showInventory(template, request, toView) {
  template.inventoryRequest.set(request);
  template.inventoryState.set({loading: true});
  try {
    const result = await Meteor.callAsync('owlgred.readImportAxiomInventory', request);
    if (template.inventoryRequest.get() === request && Session.get('activeDiagram') === request.diagramId) {
      template.inventoryState.set(toView(result));
    }
  } catch (error) {
    if (template.inventoryRequest.get() === request && Session.get('activeDiagram') === request.diagramId) {
      template.inventoryState.set({error: error.reason || 'Could not load the import inventory.'});
    }
  }
}

Template.owlgredImportAxiomInventory.onCreated(function () {
  this.inventoryRequest = new ReactiveVar(null);
  this.inventoryState = new ReactiveVar(null);
  this.autorun(() => {
    Session.get('activeDiagram');
    this.inventoryRequest.set(null);
    this.inventoryState.set(null);
  });
});

Template.owlgredImportAxiomInventory.onDestroyed(function () {
  this.inventoryRequest.set(null);
});

Template.owlgredImportAxiomInventory.helpers({
  actions() {
    const selected = Template.instance().inventoryRequest.get()?.category;
    return Object.entries(labels).map(([category, label]) => ({
      category, label, expanded: selected === category ? 'true' : 'false'
    }));
  },
  inventoryView() {
    return Template.instance().inventoryState.get();
  }
});

Template.owlgredImportAxiomInventory.events({
  'click .owlgred-import-inventory-category'(event, template) {
    const diagramId = Session.get('activeDiagram');
    const {category} = event.currentTarget.dataset;
    if (!diagramId || !Object.hasOwn(labels, category)) return;
    if (template.inventoryRequest.get()?.category === category && !template.inventoryState.get()?.error) {
      template.inventoryRequest.set(null);
      template.inventoryState.set(null);
      return;
    }
    showInventory(template, {diagramId, category}, result => {
      if (result.disabled) return {disabled: true};
      if (!result.available) return {unavailable: true};
      const count = result.groups.reduce((total, group) => total + group.axioms.length, 0);
      return {
        empty: count === 0,
        totalLabel: axiomCount(count),
        groups: result.groups.map(group => {
          const axioms = group.axioms.map(entry => ({
            ...entry, category, diagramId,
            ownerLabel: entry.owner?.split(/[#/]/).filter(Boolean).at(-1),
            reasonText: category === 'hidden' && entry.reason !== 'Axiom hidden by import settings' ? entry.reason : null,
            settingText: settingLabel(entry.setting),
            partial: partialLabels[entry.part]
          }));
          return {
            id: group.id, label: group.label, count: axioms.length,
            ...(category === 'hidden' ? {subgroups: groupAxiomsByType(axioms)} : {axioms})
          };
        })
      };
    });
  }
});

Template.owlgredImportInventoryAxiom.onCreated(function () {
  this.inventoryRequest = new ReactiveVar(null);
  this.inventoryState = new ReactiveVar(null);
});

Template.owlgredImportInventoryAxiom.onDestroyed(function () {
  this.inventoryRequest.set(null);
});

Template.owlgredImportInventoryAxiom.helpers({
  expanded() {
    return Template.instance().inventoryRequest.get() ? 'true' : 'false';
  },
  axiomView() {
    return Template.instance().inventoryState.get();
  }
});

Template.owlgredImportInventoryAxiom.events({
  'click .owlgred-import-inventory-axiom'(event, template) {
    const {id: entryId, category, diagramId} = this;
    if (diagramId !== Session.get('activeDiagram')) return;
    if (template.inventoryRequest.get() && !template.inventoryState.get()?.error) {
      template.inventoryRequest.set(null);
      template.inventoryState.set(null);
      return;
    }
    showInventory(template, {diagramId, category, entryId}, result => ({
      format: result.format,
      text: result.text || formatImportAxiomRdf(result.quads ?? [])
    }));
  }
});
