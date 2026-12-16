import { Template } from 'meteor/templating';
import { ReactiveVar } from 'meteor/reactive-var';
import { Elements, Compartments, CompartmentTypes } from '/imports/db/platform/collections';
import { Dialog } from '/imports/platform/client/js/interpretator/Dialog';
import { Utilities } from '/imports/platform/client/js/utilities/utils.js';
import { Create_OWLGrEd_Element } from '../js/shared/OWLGrEd_Element.js';

import './add_keys_form_OWLGrEd.html';

Template.AddKeys_OWLGrEd.onCreated(function() {
  this.keyRows = new ReactiveVar([]);
  this.nextKeyRowId = 0;
  this.keyEdit = null;
});

Template.AddKeys_OWLGrEd.onRendered(function() {
  this.keysModal = this.$('#add-keys-form-owlgred');
  this.keysModal.on('show.bs.modal.owlgredKeys', () => {
    // The parent sets the selected key immediately before opening the modal.
    const elementId = Session.get('activeElement');
    const compartmentTypeId = this.data._id;
    const selectedKeyId = Session.get('multFieldCompartmentId');
    const compartment = selectedKeyId && Compartments.findOne({
      _id: selectedKeyId, elementId, compartmentTypeId
    });
    this.keyEdit = { elementId, compartmentTypeId, compartmentId: compartment?._id };
    this.keyRows.set(readKeyRows(compartment).map(row => ({
      ...row,
      _id: ++this.nextKeyRowId
    })));
  });
});

Template.AddKeys_OWLGrEd.onDestroyed(function() {
  this.keysModal?.off('.owlgredKeys');
});

Template.AddKeys_OWLGrEd.helpers({
  keyRows() {
    return Template.instance().keyRows.get();
  }
});

Template.AddKeys_OWLGrEd.events({
  'click #add-key-row-btn'(event, template) {
    event.preventDefault();
    template.keyRows.set([...template.keyRows.get(), {
      _id: ++template.nextKeyRowId, property: '', inverse: false
    }]);
  },

  'click .delete-btn'(event, template) {
    event.preventDefault();
    template.keyRows.set(template.keyRows.get().filter(row => row._id !== this._id));
  },

  async 'click #ok-add-new-keys-owlgred'(event, template) {
    const edit = template.keyEdit;
    if (!edit) return;
    const result = [];
    for (const row of template.findAll('#property-table tbody tr')) {
      const property = row.querySelector('.property-select').value.trim();
      if (!property) continue;
      const inverse = row.querySelector('.is-inverse-checkbox').checked;
      const input = inverse ? `inv(${property})` : property;
      result.push({
        name: 'Key', value: property, input, delimiter: ' + ',
        subCompartments: [
          { name: 'Property', value: property, input },
          { name: 'Inverse', value: inverse, input: '' }
        ]
      });
    }

    const { elementId, compartmentTypeId, compartmentId } = edit;
    const element = await Elements.findOneAsync({ _id: elementId });
    if (!element) return;
    const display = result.map(row => row.input).join(' + ');
    const json = JSON.stringify(result);

    if (compartmentId) {
      const type = await CompartmentTypes.findOneAsync({
        _id: compartmentTypeId, name: 'Keys', elementTypeId: element.elementTypeId
      });
      const compartment = await Compartments.findOneAsync({
        _id: compartmentId, compartmentTypeId, elementId
      });
      if (!type || !compartment) return;
      const subCompartments = compartment.subCompartments ?? {};
      subCompartments.Keys ??= {};
      subCompartments.Keys.Keys ??= {};
      subCompartments.Keys.Keys.Key = { ...subCompartments.Keys.Keys.Key, input: json, value: display };
      const value = Dialog.buildCompartmentValue(type, display, display);
      Dialog.updateCompartmentValue(type, elementId, display, value, compartmentId, null, null, subCompartments);
    } else {
      const box = await Create_OWLGrEd_Element(elementId);
      await box.addCompartmentSubCompartments2('Keys', [{ name: 'Key', input: display, value: json }]);
    }

    const separatorType = CompartmentTypes.findOne({ name: 'HorizontalLine5', elementTypeId: element.elementTypeId });
    const separator = separatorType && Compartments.findOne({ elementId, compartmentTypeId: separatorType._id });
    if (separator) {
      Utilities.callMeteorMethod('updateCompartment', {
        id: separator._id,
        projectId: Session.get('activeProject'),
        versionId: Session.get('versionId'),
        input: ' ', value: ' ',
        compartmentStyleUpdate: { 'style.visible': true }
      });
    }
  }
});

function readKeyRows(compartment) {
  const key = compartment?.subCompartments?.Keys?.Keys?.Key;
  for (const stored of [key?.input, key?.value]) {
    let rows;
    try {
      rows = typeof stored === 'string' ? JSON.parse(stored) : stored;
    } catch {
      continue;
    }
    if (!Array.isArray(rows)) continue;
    return rows.map(row => {
      const parts = Array.isArray(row?.subCompartments) ? row.subCompartments : [];
      const property = parts.find(part => part?.name === 'Property');
      const inverse = parts.find(part => part?.name === 'Inverse' || part?.name === 'InverseOf');
      const flag = inverse?.input === '' ? inverse.value : inverse?.input ?? inverse?.value ?? row?.inverse;
      return {
        property: property?.value || row?.value || row?.iri || property?.input || row?.input || '',
        inverse: flag === true || flag === 'true'
      };
    });
  }
  return [];
}
