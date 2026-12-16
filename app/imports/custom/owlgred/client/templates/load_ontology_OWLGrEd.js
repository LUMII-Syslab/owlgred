import { Template } from 'meteor/templating';
import { Interpreter } from '../../../../client/lib/interpreter.js'
import {
  loadOntololgyN3OWLGrEd, loadOntololgyFromProjectN3OWLGrEd,
  loadOntololgyFunctionalSyntaxOWLGrEd, loadOntololgyFromProjectFunctionalSyntaxOWLGrEd,
  loadOntololgyRDFLibOWLGrEd, loadOntololgyFromProjectRDFLibOWLGrEd
} from '../js/import/import_OWLGrEd.js'
import { looksLikeFunctionalSyntax } from '../js/shared/functionalSyntaxParser_OWLGrEd.js'
import { showSyncReview } from './sync_review_OWLGrEd.js';
import './load_ontology_OWLGrEd.html'

let synchronizationPending = false;

Template.loadOntologyOWLGrEd.fromDiagramm = new ReactiveVar("");

Interpreter.customMethods({
	loadOntologyOWLGrEd: function () {
		Template.loadOntologyOWLGrEd.fromDiagramm.set("true");
		$("#load-ontology-form-owlgred").modal("show");

	}
})


Template.loadOntologyOWLGrEd.helpers({
	fromDiagramm: function() {
		return Template.loadOntologyOWLGrEd.fromDiagramm.get();
	},
});



// Read settings synchronously when Upload is clicked. The modal's Blaze
// fromDiagramm flag is cleared immediately after FileReader.readAsText().
function getSyncParameters() {
  const modal = $("#load-ontology-form-owlgred");
  return {
    addNewElements: modal.find("#sync-add-new-elements").prop("checked") === true,
    updateExistingElements: modal.find("#sync-update-existing-elements").prop("checked") === true,
    missingElements: modal.find('input[name="sync-missing-elements"]:checked').val() || "keep",
    missingRelationships: modal.find('input[name="sync-missing-relationships"]:checked').val() || "review",
    missingCompartmentRows: modal.find('input[name="sync-missing-compartment-rows"]:checked').val() || "review",
    conflictPolicy: modal.find('input[name="sync-conflict-policy"]:checked').val() || "review",
    namespacePolicy: modal.find('input[name="sync-namespace-policy"]:checked').val() || "merge",
    newElementPlacement: modal.find('input[name="sync-new-element-placement"]:checked').val() || "near"
  };
}

Template.loadOntologyOWLGrEd.events({

	"click #ok-load-ontology-owlgred": function(e) {
		if (synchronizationPending) return;
		const file = $("#ontologyfileList")[0]?.files?.[0];
		if (!file) {
			alert("Please select an ontology file.");
			return;
		}
		const syncParameters = getSyncParameters(); // Capture before FileReader starts.
		let name = file.name.replace(/\.[^/.]+$/, "");
		var reader = new FileReader();

        const context = {
          diagramId: Session.get('activeDiagram'),
          projectId: Session.get('activeProject'),
          versionId: Session.get('versionId')
        };
        function showUploadFailure(error) {
          console.error('OWLGrEd synchronization failed', error);
          if (context.diagramId !== Session.get('activeDiagram') ||
              context.projectId !== Session.get('activeProject') ||
              context.versionId !== Session.get('versionId')) return;
          if (!Interpreter.showReportMsg({
            title: 'Synchronization report',
            source: name,
            summary: 'Synchronization failed. ' + error.message,
            tone: 'danger'
          })) alert(error.message);
        }
        reader.onload = async function () {
          const text = reader.result;
          const ct = detectOwlFormat(file.name, text);
          try {
            if (ct === "text/owl-functional") {
              await loadOntololgyFunctionalSyntaxOWLGrEd(text, name, syncParameters, context, showSyncReview);
            } else if (isN3Family(ct)) {
              await loadOntololgyN3OWLGrEd(text, name, syncParameters, context, ct, showSyncReview);
            } else if (isRDFlibFamily(ct)) {
              await loadOntololgyRDFLibOWLGrEd(text, name, syncParameters, context, ct, showSyncReview);
            } else {
              throw new Error('Unsupported ontology format. Supported formats include OWL Functional Syntax, Turtle, TriG, N3, N-Triples, N-Quads, RDF/XML and JSON-LD.');
            }
          } catch (error) {
            showUploadFailure(error);
          } finally {
            synchronizationPending = false;
          }
        };

	  reader.onerror = () => {
	    synchronizationPending = false;
	    showUploadFailure(reader.error || new Error('The ontology file could not be read.'));
	  };
	  reader.onabort = () => { synchronizationPending = false; };

	  synchronizationPending = true;
	  try {
	    reader.readAsText(file);
	  } catch (error) {
	    synchronizationPending = false;
	    showUploadFailure(error);
	    return;
	  }

		$("#load-ontology-form-owlgred").modal("hide");
		Template.loadOntologyOWLGrEd.fromDiagramm.set("");
		return;
	},

	"click #ok-load-ontology-from-project-owlgred": function (e) {
	  const file = $("#ontologyfileList")[0]?.files?.[0];
	  if (!file) {
	    alert("Please select an ontology file.");
	    return;
	  }
	  const context = {projectId: Session.get('activeProject'), versionId: Session.get('versionId')};
	  let name = file.name.replace(/\.[^/.]+$/, "");
	  var reader = new FileReader();

	  reader.onload = async function () {
		const text = reader.result;
		const ct = detectOwlFormat(file.name, text);
		try {
		  if (ct === "text/owl-functional") {
			await loadOntololgyFromProjectFunctionalSyntaxOWLGrEd(text, name, context);
		  } else if (isN3Family(ct)) {
			await loadOntololgyFromProjectN3OWLGrEd(text, name, ct);
		  } else if (isRDFlibFamily(ct)) {
			await loadOntololgyFromProjectRDFLibOWLGrEd(text, name, ct);
		  } else {
			throw new Error("Unsupported ontology format. Supported formats include OWL Functional Syntax, Turtle, TriG, N3, N-Triples, N-Quads, RDF/XML and JSON-LD.");
		  }
		} catch (error) {
		  console.error("OWLGrEd ontology import failed", error);
		  alert(error.message);
		}
	  };

	  reader.onerror = function (error) {
		console.error("Error: ", error);
	  };

	  reader.readAsText(file);

	  $("#load-ontology-form-owlgred").modal("hide");
	  Template.loadOntologyOWLGrEd.fromDiagramm.set("");
	  return;
	},
	
	/*"click #ok-load-ontology-from-project-owlgred": function (e) {
	  var file = $("#ontologyfileList")[0].files[0];
	  let name = file.name.replace(/\.[^/.]+$/, "");
	  var reader = new FileReader();

	  reader.onload = function () {
		loadOntololgyFromProjectRDFLibOWLGrEd(reader.result, name);
	  };

	  reader.onerror = function (error) {
		console.error("Error: ", error);
	  };

	  reader.readAsText(file);

	  $("#load-ontology-form-owlgred").modal("hide");
	  Template.loadOntologyOWLGrEd.fromDiagramm.set("");
	  return;
	},*/


});


function detectOwlFormat(fileName, text) {
  const ext = (fileName.split(".").pop() || "").toLowerCase();

  // Both RDF/XML and Functional Syntax use the .owl extension.
  if (looksLikeFunctionalSyntax(text || "")) return "text/owl-functional";

  // --- 1) extension-based ---
  const extMap = {
    ttl:  "text/turtle",
    trig: "application/trig",
    n3:   "text/n3",
    nt:   "application/n-triples",
    nq:   "application/n-quads",
    rdf:  "application/rdf+xml",
    owl:  "application/rdf+xml",
    ofn:  "text/owl-functional",
    xml:  "application/rdf+xml",
    json: "application/ld+json",
    jsonld: "application/ld+json",
  };
  if (extMap[ext]) return extMap[ext];

  // --- 2) content sniffing fallback ---
  const s = (text || "").trimStart();

  // JSON-LD usually starts with { or [
  if (s.startsWith("{") || s.startsWith("[")) return "application/ld+json";

  // RDF/XML starts with < and contains rdf:RDF or owl:Ontology etc.
  if (s.startsWith("<") && /<\s*(rdf:RDF|owl:Ontology|rdf:Description)\b/i.test(s)) {
    return "application/rdf+xml";
  }

  // Turtle/N3 markers
  if (/(^|\s)@prefix\s+/i.test(s) || /(^|\s)prefix\s+/i.test(s) ||
      /(^|\s)@base\s+/i.test(s)   || /(^|\s)base\s+/i.test(s) ||
      /(^|\s)\w*:\w+\s+\w*:\w+/i.test(s) || /\ba\s+owl:Class\b/.test(s)) {
    // could be ttl/n3/trig/nt – but for your routing, "n3-family" is enough
    return "text/turtle";
  }

  // N-Triples often has lines like: <s> <p> <o> .
  if (/^\s*<[^>]+>\s+<[^>]+>\s+(.+)\s+\.\s*$/m.test(text)) {
    return "application/n-triples";
  }

  return "unknown";
}

function isN3Family(ct) {
  return ct === "text/turtle" || ct === "text/n3" || ct === "application/n-triples" || ct === "application/trig" || ct === "application/n-quads";
}
function isRDFlibFamily(ct) {
  return ct === "application/rdf+xml" || ct === "application/ld+json";
}
