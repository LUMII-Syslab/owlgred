import { Template } from 'meteor/templating';
import { ReactiveVar } from 'meteor/reactive-var';
import { Elements, Compartments, CompartmentTypes } from '/imports/db/platform/collections';
import { Dialog } from '/imports/platform/client/js/interpretator/Dialog';
import { Create_OWLGrEd_Element } from '../js/shared/OWLGrEd_Element.js';

import './add_property_chain_form_OWLGrEd.html';

Template.AddPropertyChain_OWLGrEd.onCreated(function() {
  this.chainRows = new ReactiveVar([]);
  this.nextChainRowId = 0;
  this.chainEdit = null;
});

Template.AddPropertyChain_OWLGrEd.onRendered(function() {
  this.chainModal = this.$('#add-property-chain-form-owlgred');
  this.chainModal.on('show.bs.modal.owlgredChain', () => {
    // The parent selects the compartment immediately before opening the modal.
    const elementId = Session.get('activeElement');
    const compartmentTypeId = this.data._id;
    const selectedChainId = Session.get('multFieldCompartmentId');
    const type = CompartmentTypes.findOne({ _id: compartmentTypeId });
    const compartment = selectedChainId && Compartments.findOne({
      _id: selectedChainId, elementId, compartmentTypeId
    });
    this.chainEdit = { elementId, compartmentTypeId, compartmentId: compartment?._id };
    const chainName = type?.name;
    const cell = compartment?.subCompartments?.[chainName]?.[chainName]?.PropertyChain;
    this.chainRows.set(readChainRows(cell).map(row => ({ ...row, _id: ++this.nextChainRowId })));
  });
});

Template.AddPropertyChain_OWLGrEd.onDestroyed(function() {
  this.chainModal?.off('.owlgredChain');
});

Template.AddPropertyChain_OWLGrEd.helpers({
  chainRows() {
    return Template.instance().chainRows.get();
  }
});

Template.AddPropertyChain_OWLGrEd.events({
  'click #add-chain-row-btn'(event, template) {
    event.preventDefault();
    template.chainRows.set([...template.chainRows.get(), {
      _id: ++template.nextChainRowId, property: '', inverse: false
    }]);
  },

  'click .delete-btn'(event, template) {
    event.preventDefault();
    template.chainRows.set(template.chainRows.get().filter(row => row._id !== this._id));
  },

  async 'click #ok-add-new-property-chain-owlgred'(event, template) {
    const edit = template.chainEdit;
    if (!edit) return;
    const { elementId, compartmentTypeId, compartmentId } = edit;
    const rows = template.findAll('#property-table tbody tr').map(row => ({
      property: row.querySelector('.property-select').value.trim(),
      inverse: row.querySelector('.is-inverse-checkbox').checked
    }));

    const element = await Elements.findOneAsync({ _id: elementId });
    if (!element) return;
    const type = await CompartmentTypes.findOneAsync({ _id: compartmentTypeId, elementTypeId: element.elementTypeId });
    if (!type || !['PropertyChains', 'PropertyChainsInv'].includes(type.name)) return;
    const chainName = type.name;
    const memberName = chainName === 'PropertyChainsInv' ? 'PropertyChainInv' : 'PropertyChain';
    const result = rows.filter(row => row.property).map(({property, inverse}) => {
      const input = inverse ? `inv(${property})` : property;
      return {
        name: memberName, value: property, input, delimiter: ' o ',
        subCompartments: [
          { name: 'Property', value: property, input },
          { name: 'Inverse', value: inverse, input: '' }
        ]
      };
    });
    const display = result.map(row => row.input).join(' o ');
    const json = JSON.stringify(result);

    if (!compartmentId) {
      const box = await Create_OWLGrEd_Element(elementId);
      await box.addCompartmentSubCompartments2(chainName, [{ name: 'PropertyChain', input: display, value: json }]);
      return;
    }

    const compartment = await Compartments.findOneAsync({ _id: compartmentId, compartmentTypeId, elementId });
    if (!compartment) return;
    const subCompartments = compartment.subCompartments ?? {};
    subCompartments[chainName] ??= {};
    const group = subCompartments[chainName][chainName] ??= {};
    group.PropertyChain = { ...group.PropertyChain, input: json, value: display };
    const value = Dialog.buildCompartmentValue(type, display, display);
    Dialog.updateCompartmentValue(type, elementId, display, value, compartmentId, null, null, subCompartments);
  }
});

function readChainRows(cell) {
  let members;
  for (const stored of [cell?.input, cell?.value]) {
    try {
      const parsed = typeof stored === 'string' ? JSON.parse(stored) : stored;
      if (Array.isArray(parsed)) {
        members = parsed;
        break;
      }
    } catch {
      // The other cell field may contain the JSON instead of the display text.
    }
  }
  if (!members && cell?.Property) {
    members = [{ value: cell.Property.input || cell.Property.value,
      inverse: cell.Inverse?.input === '' ? cell.Inverse.value : cell.Inverse?.input ?? cell.Inverse?.value }];
  }
  return (members ?? []).map(member => {
    const parts = Array.isArray(member?.subCompartments) ? member.subCompartments : [];
    const property = parts.find(part => part?.name === 'Property');
    const inverse = parts.find(part => part?.name === 'Inverse');
    const raw = typeof member === 'string' ? member : property?.value || member?.value || member?.iri || property?.input || member?.input || '';
    const flag = member?.inverse ?? (inverse?.input === '' ? inverse.value : inverse?.input ?? inverse?.value);
    const wrapped = typeof raw === 'string' && raw.match(/^inv\s*\(\s*(.*?)\s*\)$/i);
    return { property: wrapped ? wrapped[1] : raw, inverse: !!wrapped || flag === true || flag === 'true' };
  });
}
