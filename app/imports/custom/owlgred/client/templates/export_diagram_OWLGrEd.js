import { Template } from 'meteor/templating';
import { ReactiveVar } from 'meteor/reactive-var';
import { Tracker } from 'meteor/tracker';
import { Interpreter } from '/imports/client/lib/interpreter';
import { Diagrams } from '/imports/db/platform/collections';
import {
  defaultDiagramExportFormat, diagramExportFormatGroups, diagramExportFormats, diagramExportFileStem, exportDiagram
} from '../js/export/export_OWLGrEd.js';
import './export_diagram_OWLGrEd.html';

const n3FormatGroups = diagramExportFormatGroups.filter(group => group.backend === 'n3');
const n3Formats = n3FormatGroups.flatMap(group => group.formats);

Interpreter.customMethods({
  openOWLGrEdExportDiagram() {
    $('#owlgred-export-diagram').modal('show');
  }
});

Template.exportDiagramOWLGrEd.onCreated(function() {
  this.formatId = new ReactiveVar(defaultDiagramExportFormat);
  this.rdf12 = new ReactiveVar(false);
  this.busy = new ReactiveVar(false);
  this.error = new ReactiveVar('');
});

Template.exportDiagramOWLGrEd.onRendered(function() {
  this.exportModal = this.$('#owlgred-export-diagram');
  this.autorun(() => {
    const formatId = this.formatId.get();
    this.rdf12.get();
    // The selected option may be recreated when Blaze filters the groups.
    Tracker.afterFlush(() => {
      const select = this.find('#owlgred-export-format');
      if (select) select.value = formatId;
    });
  });
  this.exportModal.on('show.bs.modal.owlgredExport', () => {
    this.diagramId = Session.get('activeDiagram');
    const diagram = this.diagramId && Diagrams.findOne({_id: this.diagramId});
    this.find('#owlgred-export-annotations').checked = true;
    this.find('#owlgred-export-filename').value = diagramExportFileStem(diagram?.name);
    this.rdf12.set(false);
    this.formatId.set(defaultDiagramExportFormat);
    this.error.set('');
  });
  this.exportModal.on('shown.bs.modal.owlgredExport', () => this.find('#owlgred-export-format').focus());
  this.exportModal.on('hide.bs.modal.owlgredExport', event => {
    if (this.busy.get()) event.preventDefault();
  });
});

Template.exportDiagramOWLGrEd.onDestroyed(function() {
  this.exportModal?.off('.owlgredExport');
});

Template.exportDiagramOWLGrEd.helpers({
  formatGroups: () => Template.instance().rdf12.get() ? n3FormatGroups : diagramExportFormatGroups,
  fileExtension: () => diagramExportFormats.get(Template.instance().formatId.get()).extension,
  rdf12Selected: () => Template.instance().rdf12.get(),
  exporting: () => Template.instance().busy.get() ? 'disabled' : null,
  exportError: () => Template.instance().error.get()
});

Template.exportDiagramOWLGrEd.events({
  'change #owlgred-export-format'(event, template) {
    const {value} = event.currentTarget;
    const format = diagramExportFormats.get(value);
    if (!format || (template.rdf12.get() && format.backend !== 'n3')) return;
    template.formatId.set(value);
    template.error.set('');
  },

  'change input[name="owlgred-export-encoding"]'(event, template) {
    const rdf12 = event.currentTarget.id === 'owlgred-export-rdf12';
    const format = diagramExportFormats.get(template.formatId.get());
    if (rdf12 && format.backend !== 'n3') {
      const equivalent = n3Formats.find(candidate => candidate.mime === format.mime);
      template.formatId.set(equivalent?.id ?? defaultDiagramExportFormat);
    }
    template.rdf12.set(rdf12);
    template.error.set('');
  },

  async 'submit #owlgred-export-form'(event, template) {
    event.preventDefault();
    if (template.busy.get()) return;
    template.error.set('');
    template.busy.set(true);
    try {
      await exportDiagram(template.formatId.get(), {
        diagramId: template.diagramId,
        rdf12: template.rdf12.get(),
        fileName: template.find('#owlgred-export-filename').value
      });
    } catch (error) {
      template.error.set(error.reason || error.message || 'The diagram could not be exported.');
      return;
    } finally {
      template.busy.set(false);
    }
    template.exportModal.modal('hide');
  }
});
