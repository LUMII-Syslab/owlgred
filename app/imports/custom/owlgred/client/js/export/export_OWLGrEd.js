import { Interpreter } from '/imports/client/lib/interpreter'
import { connectedAnnotationExportValue } from '../shared/connectedAnnotation_OWLGrEd.js';
import { Utilities } from '/imports/platform/client/js/utilities/utils.js'
import { Elements, ElementTypes, Diagrams, Compartments } from '/imports/db/platform/collections'
import { Dialog } from '/imports/platform/client/js/interpretator/Dialog'
import * as class_expression_grammar_parser_OWLGrEd from '/imports/custom/owlgred/client/js/grammars/class_expression_grammar_parser_OWLGrEd.js'
import * as data_range_grammar_parser_OWLGrEd from '/imports/custom/owlgred/client/js/grammars/data_range_grammar_parser_OWLGrEd.js'
import * as export_grammar_parser_OWLGrEd from '/imports/custom/owlgred/client/js/grammars/export_grammar_parser_OWLGrEd.js'
import { Create_OWLGrEd_Element } from '../shared/OWLGrEd_Element.js';
import {generateN3Syntax} from './export_N3_OWLGrEd.js'
import {generateFunctionalSyntax, functionalBuiltInPrefixes} from './export_FunctionalSyntax_OWLGrEd.js';
import { annotationPropertyEndpointInput, annotationPropertyEndpointIri } from '../shared/annotationPropertyEndpoints_OWLGrEd.js';


let generateAxiom = true;
let source = null;
let count = 0;
let namespaceTable = {}

let pendingCollection = Promise.resolve();

const defaultDiagramExportFormat = 'n3-turtle';
const diagramExportFormatGroups = [
  { name: 'OWL', backend: 'functional', formats: [
    { id: 'functional', name: 'Functional Syntax', mime: 'text/owl-functional', extension: 'owl' }
  ] },
  { name: 'RDFLib', backend: 'rdflib', formats: [
    { id: 'rdflib-turtle', name: 'Turtle', mime: 'text/turtle', extension: 'ttl' },
    { id: 'rdflib-xml', name: 'RDF/XML', mime: 'application/rdf+xml', extension: 'owl' },
    { id: 'rdflib-ntriples', name: 'N-Triples', mime: 'application/n-triples', extension: 'nt' },
    { id: 'rdflib-n3', name: 'Notation3', mime: 'text/n3', extension: 'n3' },
    { id: 'rdflib-jsonld', name: 'JSON-LD', mime: 'application/ld+json', extension: 'jsonld' }
  ] },
  { name: 'N3.js', backend: 'n3', formats: [
    { id: 'n3-turtle', name: 'Turtle', mime: 'text/turtle', extension: 'ttl' },
    { id: 'n3-trig', name: 'TriG', mime: 'application/trig', extension: 'trig' },
    { id: 'n3-ntriples', name: 'N-Triples', mime: 'application/n-triples', extension: 'nt' },
    { id: 'n3-nquads', name: 'N-Quads', mime: 'application/n-quads', extension: 'nq' },
    { id: 'n3-n3', name: 'Notation3', mime: 'text/n3', extension: 'n3' }
  ] }
];
const diagramExportFormats = new Map(diagramExportFormatGroups.flatMap(group =>
  group.formats.map(format => [format.id, { ...format, backend: group.backend }])));
const ontologyExtensions = new Set(['ofn', 'rdf', ...[...diagramExportFormats.values()].map(format => format.extension)]);

function diagramExportFileStem(name) {
  const safeName = (name || '').trim().replace(/[<>:"/\\|?*\x00-\x1f]/g, '_').replace(/[. ]+$/, '');
  const delimiter = safeName.lastIndexOf('.');
  const stem = delimiter > 0 && ontologyExtensions.has(safeName.slice(delimiter + 1).toLowerCase())
    ? safeName.slice(0, delimiter) : safeName;
  return stem || 'ontology';
}

function collectExport(rdf12, functionalSyntax, diagramId) {
  // The diagram collector shares state with the export grammar helpers.
  const collection = pendingCollection.then(async () => {
    const ontology = await saveOntologyInFormatOwlgred(rdf12, functionalSyntax, diagramId);
    return {ontology, namespaces: namespaceTable};
  });
  pendingCollection = collection.then(() => undefined, () => undefined);
  return collection;
}

async function exportDiagram(formatId, { rdf12 = false, fileName, diagramId = Session.get('activeDiagram') } = {}) {
  const format = diagramExportFormats.get(formatId);
  if (!format) throw new Error('Choose an export format.');
  if (rdf12 && format.backend !== 'n3') throw new Error('RDF 1.2 qualifier encoding requires an N3.js format.');
  const functionalSyntax = format.backend === 'functional';
  const {ontology, namespaces} = await collectExport(rdf12, functionalSyntax, diagramId);
  const filename = fileName == null ? undefined : `${diagramExportFileStem(fileName)}.${format.extension}`;
  if (functionalSyntax) {
    const name = (ontology.name || 'ontology').replace(/\.(?:owl|ofn)$/i, '');
    downloadTextAsFile(generateFunctionalSyntax(ontology, namespaces), filename ?? (name || 'ontology') + '.owl',
      'text/owl-functional;charset=utf-8');
  } else if (format.backend === 'n3') {
    generateN3Syntax(ontology, format.mime, namespaces, {rdf12, filename});
  } else {
    await generateRDFLibSyntax(ontology, format.mime, namespaces, filename);
  }
}

// Support diagrams that still use the previous menu configuration.
function legacyExport(formatId, rdf12 = false) {
  return async () => {
    try {
      await exportDiagram(formatId, {rdf12});
    } catch (error) {
      console.error('OWLGrEd export failed', error);
      alert(error.reason || error.message);
    }
  };
}

Interpreter.customMethods({
  saveOntologyN3TurtleOwlgred: legacyExport('n3-turtle'),
  saveOntologyN3n3Owlgred: legacyExport('n3-n3'),
  saveOntologyN3ntriplesOwlgred: legacyExport('n3-ntriples'),
  saveOntologyN3trigOwlgred: legacyExport('n3-trig'),
  saveOntologyN3nquadsOwlgred: legacyExport('n3-nquads'),
  saveOntologyFunctionalSyntaxOwlgred: legacyExport('functional'),
  saveOntologyRdf12TurtleOwlgred: legacyExport('n3-turtle', true),
  saveOntologyRdf12N3Owlgred: legacyExport('n3-n3', true),
  saveOntologyRdf12TriGOwlgred: legacyExport('n3-trig', true),
  saveOntologyRdf12NTriplesOwlgred: legacyExport('n3-ntriples', true),
  saveOntologyRdf12NQuadsOwlgred: legacyExport('n3-nquads', true),
  saveOntologyRDFLibTurtleOwlgred: legacyExport('rdflib-turtle'),
  saveOntologyRDFLibrdfxmlOwlgred: legacyExport('rdflib-xml'),
  saveOntologyRDFLibntriplesOwlgred: legacyExport('rdflib-ntriples'),
  saveOntologyRDFLibn3Owlgred: legacyExport('rdflib-n3'),
  saveOntologyRDFLibldjsonOwlgred: legacyExport('rdflib-jsonld'),
});

async function saveOntologyInFormatOwlgred(rdf12 = false, functionalSyntax = false, diagramId = Session.get("activeDiagram")){
	generateAxiom = true;
	namespaceTable = {};
    const classNameConjuncts = new WeakMap();
	let ontology = {
			"Ontology": {},
			"Class": {},
			"Classifier": {},
			"ObjectProperty": {},
			"DataProperty": [],
			"DatatypeProperty": {},
			"AnnotationProperty": {},
			"NamedIndividual": {},
			"NegativePropertyAssertion": {},
			"DataType": {}
	};


	const diagram = Diagrams.findOne({_id: diagramId});
	if (!diagram) throw new Error("Open an ontology diagram before exporting.");
	ontology.name = diagram.name;
	var active_diagram_type_id = diagram["diagramTypeId"];
    //get prefix - namespace declarations
    const elem_type_namespaces = ElementTypes.findOne({name:"Namespaces", diagramTypeId:active_diagram_type_id});
    const elem_namespace = Elements.find({diagramId:diagramId, elementTypeId: elem_type_namespaces["_id"]}).map(function(e) {
      return e["_id"]
    });

    for(let namespaceElem = 0; namespaceElem < elem_namespace.length; namespaceElem++){

      const elemOWLGrEd = await Create_OWLGrEd_Element(elem_namespace[namespaceElem]);
      const dafaultNamespace = await elemOWLGrEd.getCompartmentValue("Dafault Namespace") || "http://owlgred.lumii.lv/web/2026#";
      if(typeof dafaultNamespace !== "undefined" && dafaultNamespace !== null && dafaultNamespace !== "")namespaceTable[":"]=dafaultNamespace;
      const namespaces = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Namespaces declarations",  [{title:"Prefix",name:"Prefix"},
        {title:"Namespace",name:"Namespace"}]);
       for(let ns = 0; ns < namespaces.length; ns++){
         if(namespaces[ns]["Prefix"] !== "" && namespaces[ns]["Namespace"] !== "")namespaceTable[namespaces[ns]["Prefix"]]=namespaces[ns]["Namespace"];
       }
    }
	if(elem_namespace.length === 0){
		namespaceTable[":"]="http://owlgred.lumii.lv/web/2026#";
	}
	// The imported ontology declaration and the diagram namespace can use different IRIs.
	ontology.Ontology.iri = diagram.owlGrEdImportSource?.source?.ontology?.iri || namespaceTable[":"];
	if ((!rdf12 && !functionalSyntax) || !namespaceTable.ex) namespaceTable.ex="http://lumii.lv/2011/1.0/extended#";
	if (functionalSyntax) {
		namespaceTable = {...namespaceTable, ...functionalBuiltInPrefixes};
	}
	if (rdf12) {
		namespaceTable.xsd ||= "http://www.w3.org/2001/XMLSchema#";
		namespaceTable.rdf ||= "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
	}
	let elem_type = ElementTypes.find({diagramTypeId:active_diagram_type_id})
		.map(function(e) {
		  return {name: e.name, id: e["_id"], exportAxioms : e["exportAxioms"]}
	});
	
	let elemTypeClass = ElementTypes.findOne({name:"Class", diagramTypeId:active_diagram_type_id});
	//find classes
	let elemsClasses = Elements.find({diagramId:diagramId, elementTypeId:elemTypeClass["_id"]}).map(function(e) {
		return e["_id"]
	});

	for(let elem = 0; elem < elemsClasses.length; elem++){
		const elemOWLGrEd = await Create_OWLGrEd_Element(elemsClasses[elem]);
		const className = await getClassReference(elemOWLGrEd);
		if (className) ontology.Class[className] = [];
	}
	
	elemTypeClass = ElementTypes.findOne({name:"Classifier", diagramTypeId:active_diagram_type_id});
	//find classes
	elemsClasses = Elements.find({diagramId:diagramId, elementTypeId:elemTypeClass["_id"]}).map(function(e) {
		return e["_id"]
	});

	for(let elem = 0; elem < elemsClasses.length; elem++){
		const elemOWLGrEd = await Create_OWLGrEd_Element(elemsClasses[elem]);
		let className = await elemOWLGrEd.getCompartmentValue("Name");
		const exportMode = await elemOWLGrEd.getCompartmentValue("ExportMode");
		
		if(className) ontology.Classifier[className] = exportMode;
        if (exportMode === "SKOS vocabulary" || exportMode === "Individual enumeration + SKOS") {
            namespaceTable.skos = "http://www.w3.org/2004/02/skos/core#";
        }
	}
	
	for(let elemType = 0; elemType < elem_type.length; elemType++){

		if(typeof elem_type[elemType]["exportAxioms"] !== "undefined"){

			// parse all elemType export axioms to one array
			let parsedExportAxioms = [];
			const stringAxioms = elem_type[elemType]["exportAxioms"];

			if (stringAxioms.length > 0 && stringAxioms[0] !== "") {
				for(let stringAxiom = 0; stringAxiom < stringAxioms.length; stringAxiom++){
					let parsed_exp = export_grammar_parser_OWLGrEd.parse(stringAxioms[stringAxiom], {});
                    // The AnnotationProperty collector emits one axiom per endpoint row.
                    if (elem_type[elemType].name === "AnnotationProperty" &&
                        ["AnnotationPropertyDomain", "AnnotationPropertyRange"].includes(parsed_exp[0]?.axiom?.string)) continue;
					parsedExportAxioms.push(parsed_exp);
				}
			}
			//find elements with elemType
			const elems = Elements.find({diagramId:diagramId, elementTypeId:elem_type[elemType]["id"]}).map(function(e) {
				return e["_id"]
			});

			for(let elem = 0; elem < elems.length; elem++){
				generateAxiom = true;
				const elemOWLGrEd = await Create_OWLGrEd_Element(elems[elem]);
				let ontologyObject;
				if(elem_type[elemType]["name"] === "Class"){
					const className = await getClassReference(elemOWLGrEd);
					if (className) ontologyObject = createExportStructureElement(ontology, "Class", className);
				}else if(elem_type[elemType]["name"] === "Generalization") {
					const subclass = await getElementsFromPath(["start"], elemOWLGrEd);
					const className = await getClassReference(subclass);
					
					if (className) ontologyObject = createExportStructureElement(ontology, "Class", className);
				}else if(elem_type[elemType]["name"] === "GeneralizationProperty") {
					const subclass = await getElementsFromPath(["start"], elemOWLGrEd);
					let className = await subclass.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "ObjectProperty", className);
				}else if(elem_type[elemType]["name"] === "AssocToFork" || elem_type[elemType]["name"] === "ComplementOf" || elem_type[elemType]["name"] === "Disjoint" || elem_type[elemType]["name"] === "EquivalentClass") {
					const subclass = await getElementsFromPath(["start"], elemOWLGrEd);
					const className = await getClassReference(subclass);
					if (className) ontologyObject = createExportStructureElement(ontology, "Class", className);

				}else if(elem_type[elemType]["name"] === "HorizontalFork") {

				}else if(elem_type[elemType]["name"] === "Association" || elem_type[elemType]["name"] === "ObjectProperty"){
					//Annotations
					const name = await elemOWLGrEd.getCompartmentValue("Name");

					ontologyObject = createExportStructureElement(ontology, "ObjectProperty", name);

					if(elem_type[elemType]["name"] === "ObjectProperty"){

					}

				} else if(elem_type[elemType]["name"] === "AnnotationProperty"){
					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "AnnotationProperty", className);
				}else if(elem_type[elemType]["name"] === "DataType"){
					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "DataType", className);
				}else if(elem_type[elemType]["name"] === "ObjectList"){
					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
				}else if(elem_type[elemType]["name"] === "Object"){
					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
				}else if(elem_type[elemType]["name"] === "InstanceOf" || elem_type[elemType]["name"] === "SameAsIndivid" || elem_type[elemType]["name"] === "DifferentIndivid"){
					const subclass = await getElementsFromPath(["start"], elemOWLGrEd);
					const className = await subclass.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
				} else if(elem_type[elemType]["name"] === "DataProperty"){
					let path = ["end", "start"];
					let clazz = await getElementsFromPath(path, elemOWLGrEd);
					let className;
					if(clazz) className = await getClassReference(clazz);
					else {
						className = await elemOWLGrEd.getCompartmentValue("Domain");
						if(!className)className = "Thing";
					}
					ontologyObject = createExportStructureElement(ontology, "Class", className);
				}else if(elem_type[elemType]["name"] === "Classifier"){
					const exportMode = await elemOWLGrEd.getCompartmentValue("ExportMode");
					if(exportMode === "Datatype_enumeration"){
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "DataType", className);
					} else if(exportMode === "Individual_enumeration"){
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "Class", className);
					} else if(exportMode === "Individual_enumeration_SKOS"){
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "Class", className);
					} else if(exportMode === "SKOS_vocabulary"){
						// const className = await elemOWLGrEd.getCompartmentValue("Name");
						// ontologyObject = createExportStructureElement(ontology, "Class", className);
					}

					// ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
				}

                if (!ontologyObject && ['Class','Generalization','AssocToFork','ComplementOf','Disjoint','EquivalentClass']
                    .includes(elem_type[elemType].name)) continue;

				for(let axiom = 0; axiom < parsedExportAxioms.length; axiom++){
					source = elems[elem];
					generateAxiom = true;
					let axiomString = await concatAxiom(parsedExportAxioms[axiom], "", {}, elemOWLGrEd);
                    if (axiomString?.type === "ClassAssertion" && elem_type[elemType].name === "Object") {
                      const text = (await elemOWLGrEd.getCompartmentValue("ClassName"))?.trim();
                      if (!text) continue;
                      axiomString.axiom[0] = await classAxiomOperand(text);
                      const terms = text.split(/\s+and\s+/u);
                      if (terms.length > 1 && terms.every(term => isNamedClassReference(term) && !term.startsWith('_:')))
                        classNameConjuncts.set(axiomString, await Promise.all(terms.map(term => getFullName(term))));
                    }
                    if (axiomString?.type === "EquivalentClasses" &&
                        axiomString.axiom?.type === "ObjectComplementOf") {
                      const {IRI, Expression, type, axiom} = axiomString.axiom;
                      axiomString.axiom = [{IRI, Expression}, {type, axiom}];
                    }
                    if (axiomString?.type === "Declaration" && axiomString.axiom?.type === "Class" &&
                        !(await elemOWLGrEd.getCompartmentValue("Name"))?.trim()) continue;
                    if (["SubClassOf","EquivalentClasses","DisjointClasses","ClassAssertion"].includes(axiomString?.type) &&
                        (!Array.isArray(axiomString.axiom) || axiomString.axiom.length < 2 ||
                         !axiomString.axiom.slice(0, 2).every(part => Array.isArray(part) ?
                           part.some(isClassOperand) : isClassOperand(part)))) continue;
                    if (elem_type[elemType].name === "AnnotationProperty" &&
                        axiomString?.type === "AnnotationAssertion" && axiomString.axiom?.[2]?.value === "") continue;
					if (functionalSyntax && axiomString?.type === "AnnotationAssertion") axiomString.optional = true;
                    if (["Generalization","EquivalentClass","Disjoint","ComplementOf","GeneralizationProperty",
                        "InstanceOf","SameAsIndivid","DifferentIndivid"].includes(elem_type[elemType].name)) {
                      if (elem_type[elemType].name === "GeneralizationProperty") {
                        const [sub,sup] = await Promise.all([elemOWLGrEd.getStartElement(),elemOWLGrEd.getEndElement()]);
                        if (!sub || !sup || await sub.getElementTypeName() !== "ObjectProperty" || await sup.getElementTypeName() !== "ObjectProperty") continue;
                        const names = await Promise.all([sub.getCompartmentValue("Name"),sup.getCompartmentValue("Name")]);
                        if (!names.every(Boolean)) continue;
                        axiomString = {type:"SubObjectPropertyOf",axiom:await Promise.all(names.map(async name=>({IRI:await getFullName(name)})))};
                      }
                      axiomString = await withDiagramAxiomAnnotations(axiomString,elemOWLGrEd);
                    }
					ontologyObject.push(axiomString)
				}
				
				if(elem_type[elemType]["name"] === "Classifier"){

					const exportMode = await elemOWLGrEd.getCompartmentValue("ExportMode");
					if(exportMode === "Datatype enumeration (DataOneOf)"){
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "DataType", className);
						let annotationObject = {
								"type": "Declaration",
								"axiom": {
									"type": "Datatype",
									"axiom": {"IRI": await getFullName(className)}
						}}
						ontologyObject.push(annotationObject);
						const dataTypeDefinition = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Values", [{title:"Name",name:"Name"}, {title:"Notation",name:"Notation"}]);

						const literalList = dataTypeDefinition
							.filter(row => typeof row.Name === 'string')
							.map(row => ({type: 'stringNoLang', lexical: row.Name}));
						if (!literalList.length) continue;
						
						annotationObject = {
							"type": "DataTypeDefinition",
							"axiom": [
								{"IRI": await getFullName(className)},
								{"type": {
									"grammarProduction": "dataDisjunction",
									"items": [{
										"grammarProduction": "dataConjunction",
										"items": [{
											"negation": "false",
											"dataPrimaryType": "literalList",
											"literalList": literalList
								}]}]}}]
						}
						ontologyObject.push(annotationObject);
						
						
						

					} else if(exportMode === "Individual enumeration"){
						namespaceTable["ex"]="http://lumii.lv/2011/1.0/extended#";
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "Class", className);
						
						const different = await elemOWLGrEd.getCompartmentValue("DifferentIndividuals");
						
						let annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "Class",
								"axiom": {"IRI": await getFullName(className)}}
						}
						ontologyObject.push(annotationObject);
						
						const dataTypeDefinition = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Values", [{title:"Name",name:"Name"}, {title:"Notation",name:"Notation"}]);
						let individList = [];
						let differentIndividList = [];
						let hasNotation = false;
						for(let axiom = 0; axiom < dataTypeDefinition.length; axiom++){
							const individName = dataTypeDefinition[axiom]["Name"];
							let ontologyObjectI = createExportStructureElement(ontology, "NamedIndividual", individName);
							
							let annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "NamedIndividual",
										"axiom": {"IRI": await getFullName(individName)}}
							}
							ontologyObjectI.push(annotationObject);
							annotationObject = {
									"type": "ClassAssertion",
									"axiom": [
										{"IRI": await getFullName(className)},
										{"IRI": await getFullName(individName)}
									]}
							ontologyObjectI.push(annotationObject);
							individList.push({
												"individualType": "IRI",
												"individual": {
													"IRItype": "fullIRI",
													"value": await getFullName(individName)
												}})
							const notation = dataTypeDefinition[axiom]["Notation"];
							if (notation != null && notation !== "") {
								hasNotation = true;
								ontologyObjectI.push({
									"type": "AnnotationAssertion",
									"axiom": [
										{"axiomSymbol": "http://lumii.lv/2011/1.0/extended#notation"},
										{"IRI": await getFullName(individName)},
										{"value": notation}]
								});
							}
							
							differentIndividList.push({"IRI": await getFullName(individName)})
							if(different !== false && different !== "false" && differentIndividList.length > 1 && axiom === dataTypeDefinition.length-1){
							  let annotationObject = {
								"type": "DifferentIndividuals",
								"axiom": differentIndividList
							  }
							  ontologyObjectI.push(annotationObject);
							}
							
						}
						const oneOf = await elemOWLGrEd.getCompartmentValue("ClosedClassifier");
						if(oneOf !== false && oneOf !== "false" && individList.length){
						  let annotationObject = {
							"type": "EquivalentClasses",
							"axiom": [
								{"IRI": await getFullName(className)},
								[{
										"Expression": {
											"grammarProduction": "disjunction",
											"items": [
												{
													"grammarProduction": "conjunctionNoRestrictions",
													"items": [
														{
															"negation": "false",
															"primaryType": "atomic",
															"primary": {
																"atomType": "individualList",
																"list": individList
															}}]}]}}]]}
							ontologyObject.push(annotationObject);
						}

						if (hasNotation) {
							const ontologyObjectAP = createExportStructureElement(ontology, "AnnotationProperty", "ex:notation");
							ontologyObjectAP.push({
								"type": "Declaration",
								"axiom": {
									"type": "AnnotationProperty",
									"axiom": {"IRI": "http://lumii.lv/2011/1.0/extended#notation"}}
							});
						}
					} else if(exportMode === "Individual enumeration + SKOS"){
						namespaceTable["skos"] = "http://www.w3.org/2004/02/skos/core#";
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "Class", className);
						
						const different = await elemOWLGrEd.getCompartmentValue("DifferentIndividuals");
						
						let annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "Class",
								"axiom": {"IRI": await getFullName(className)}}
						}
						ontologyObject.push(annotationObject);
						
						
						
						namespaceTable["skos"] = "http://www.w3.org/2004/02/skos/core#";
						ontologyObject = createExportStructureElement(ontology, "Class", "skos:ConceptScheme");
						annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "Class",
								"axiom": {"IRI": "http://www.w3.org/2004/02/skos/core#ConceptScheme"}}
						}
						ontologyObject.push(annotationObject);
						let ontologyObjectConcept = createExportStructureElement(ontology, "Class", "skos:Concept");
						annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "Class",
								"axiom": {"IRI": "http://www.w3.org/2004/02/skos/core#Concept"}}
						}
						ontologyObjectConcept.push(annotationObject);
						
						let ontologyObjectI = createExportStructureElement(ontology, "NamedIndividual", className+"ConceptScheme");
							
						annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "NamedIndividual",
										"axiom": {"IRI": await getFullName(className+"ConceptScheme")}}
						}
						ontologyObjectI.push(annotationObject);
						annotationObject = {
									"type": "ClassAssertion",
									"axiom": [
										{"IRI": "http://www.w3.org/2004/02/skos/core#ConceptScheme"},
										{"IRI": await getFullName(className+"ConceptScheme")}
									]}
						ontologyObjectI.push(annotationObject);
						
						let ontologyObjectP = createExportStructureElement(ontology, "ObjectProperty", "skos:inScheme");
						annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "ObjectProperty",
										"axiom": {"IRI":"http://www.w3.org/2004/02/skos/core#inScheme"}}
						}
						ontologyObjectP.push(annotationObject);
						
						const dataTypeDefinition = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Values", [{title:"Name",name:"Name"}, {title:"Notation",name:"Notation"}]);
						let individList = [];
						let differentIndividList = [];
						for(let axiom = 0; axiom < dataTypeDefinition.length; axiom++){
							const individName = dataTypeDefinition[axiom]["Name"];
							let ontologyObjectI = createExportStructureElement(ontology, "NamedIndividual", individName);
							
							let annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "NamedIndividual",
										"axiom": {"IRI": await getFullName(individName)}}
							}
							ontologyObjectI.push(annotationObject);
							annotationObject = {
									"type": "ClassAssertion",
									"axiom": [
										{"IRI": await getFullName(className)},
										{"IRI": await getFullName(individName)}
									]}
							ontologyObjectI.push(annotationObject);
							individList.push({
												"individualType": "IRI",
												"individual": {
													"IRItype": "fullIRI",
													"value": await getFullName(individName)
												}})
							differentIndividList.push({"IRI": await getFullName(individName)})
							if(different !== false && different !== "false" && differentIndividList.length > 1 && axiom === dataTypeDefinition.length-1){
							  let annotationObject = {
								"type": "DifferentIndividuals",
								"axiom": differentIndividList
							  }
							  ontologyObjectI.push(annotationObject);
							}
							
						
							annotationObject = {
									"type": "ClassAssertion",
									"axiom": [
										{"IRI": "http://www.w3.org/2004/02/skos/core#Concept"},
										{"IRI": await getFullName(individName)}
									]}
							ontologyObjectI.push(annotationObject);
							
							annotationObject =  {
								"type": "ObjectPropertyAssertion",
								"axiom": [
									{"IRI": "http://www.w3.org/2004/02/skos/core#inScheme"},
									{"IRI": await getFullName(individName)},
									{"IRI": await getFullName(className+"ConceptScheme")}
								]
							}
							ontologyObjectI.push(annotationObject);
							
							/* Pending a decision on skos:notation.
							
							annotationObject = {
								"type": "AnnotationAssertion",
								"axiom": [
									{"axiomSymbol": "http://www.w3.org/2004/02/skos/core#notation"},
									{"IRI": await getFullName(individName)},
									{"value": dataTypeDefinition[axiom]["Notation"]}]
							}
							ontologyObjectI.push(annotationObject);
							
							*/
						}
						const oneOf = await elemOWLGrEd.getCompartmentValue("ClosedClassifier");
						if(oneOf !== false && oneOf !== "false" && individList.length){
						  let annotationObject = {
							"type": "EquivalentClasses",
							"axiom": [
								{"IRI": await getFullName(className)},
								[{
										"Expression": {
											"grammarProduction": "disjunction",
											"items": [
												{
													"grammarProduction": "conjunctionNoRestrictions",
													"items": [
														{
															"negation": "false",
															"primaryType": "atomic",
															"primary": {
																"atomType": "individualList",
																"list": individList
															}}]}]}}]]}
							ontologyObject.push(annotationObject);
						}
						
						/* Pending a decision on skos:notation.
						
						let ontologyObjectAP = createExportStructureElement(ontology, "AnnotationProperty", "skos:notation");
						annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "AnnotationProperty",
								"axiom": {"IRI": "http://www.w3.org/2004/02/skos/core#notation"}}
						}
						ontologyObjectAP.push(annotationObject);
						
						*/
					} else if(exportMode === "SKOS vocabulary"){
						namespaceTable["skos"] = "http://www.w3.org/2004/02/skos/core#";
						let ontologyObject = createExportStructureElement(ontology, "Class", "skos:ConceptScheme");
						let annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "Class",
								"axiom": {"IRI": "http://www.w3.org/2004/02/skos/core#ConceptScheme"}}
						}
						ontologyObject.push(annotationObject);
						let ontologyObjectConcept = createExportStructureElement(ontology, "Class", "skos:Concept");
						annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "Class",
								"axiom": {"IRI": "http://www.w3.org/2004/02/skos/core#Concept"}}
						}
						ontologyObjectConcept.push(annotationObject);
						
						const className = await elemOWLGrEd.getCompartmentValue("Name");
						let ontologyObjectI = createExportStructureElement(ontology, "NamedIndividual", className);
							
						annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "NamedIndividual",
										"axiom": {"IRI": await getFullName(className)}}
						}
						ontologyObjectI.push(annotationObject);
						annotationObject = {
									"type": "ClassAssertion",
									"axiom": [
										{"IRI": "http://www.w3.org/2004/02/skos/core#ConceptScheme"},
										{"IRI": await getFullName(className)}
									]}
						ontologyObjectI.push(annotationObject);
						
						let ontologyObjectP = createExportStructureElement(ontology, "ObjectProperty", "skos:inScheme");
						annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "ObjectProperty",
										"axiom": {"IRI":"http://www.w3.org/2004/02/skos/core#inScheme"}}
						}
						ontologyObjectP.push(annotationObject);
						
						
						/* Pending a decision on skos:notation.
						
						
						let ontologyObjectAP = createExportStructureElement(ontology, "AnnotationProperty", "skos:notation");
						annotationObject = {
							"type": "Declaration",
							"axiom": {
								"type": "AnnotationProperty",
								"axiom": {"IRI": "http://www.w3.org/2004/02/skos/core#notation"}}
						}
						ontologyObjectAP.push(annotationObject);
						
						
						*/
						
						const dataTypeDefinition = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Values", [{title:"Name",name:"Name"}, {title:"Notation",name:"Notation"}]);
						
						for(let axiom = 0; axiom < dataTypeDefinition.length; axiom++){
							const individName = dataTypeDefinition[axiom]["Name"];
							let ontologyObjectV = createExportStructureElement(ontology, "NamedIndividual", individName);
							
							annotationObject = {
									"type": "Declaration",
									"axiom": {
										"type": "NamedIndividual",
										"axiom": {"IRI": await getFullName(individName)}}
							}
							ontologyObjectV.push(annotationObject);
							annotationObject = {
									"type": "ClassAssertion",
									"axiom": [
										{"IRI": "http://www.w3.org/2004/02/skos/core#Concept"},
										{"IRI": await getFullName(individName)}
									]}
							ontologyObjectV.push(annotationObject);
							
							annotationObject =  {
								"type": "ObjectPropertyAssertion",
								"axiom": [
									{"IRI": "http://www.w3.org/2004/02/skos/core#inScheme"},
									{"IRI": await getFullName(individName)},
									{"IRI": await getFullName(className)}
								]
							}
							ontologyObjectV.push(annotationObject);
							
							/* Pending a decision on skos:notation.
							
							annotationObject = {
								"type": "AnnotationAssertion",
								"axiom": [
									{"axiomSymbol": "http://www.w3.org/2004/02/skos/core#notation"},
									{"IRI": await getFullName(individName)},
									{"value": dataTypeDefinition[axiom]["Notation"]}]
							}
							ontologyObjectV.push(annotationObject);
							
							*/
						}
					}
				} else if(elem_type[elemType]["name"] === "Class"){
                    const name = (await elemOWLGrEd.getCompartmentValue("Name"))?.trim();
                    const equivalentClasses = await getEquivalentClassRows(elemOWLGrEd);
                    const className = name || equivalentClasses[0];
                    const owner = await classAxiomOperand(className);
                    const equivalents = [];
                    for (const expression of name ? equivalentClasses : equivalentClasses.slice(1)) {
                      const operand = await classAxiomOperand(expression);
                      if (operand) equivalents.push(operand);
                    }
                    if (equivalents.length) {
                      ontologyObject.push({type: "EquivalentClasses", axiom: [owner, equivalents]});
                    }
					const keys = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Keys");

					for(let axiom = 0; axiom < keys.length; axiom++){

						let properties = JSON.parse(keys[axiom].Key);
						if (properties && properties.length > 0) {
							let keysObject = {};
							keysObject.type = "HasKey";
							keysObject.axiom = [];
                            keysObject.axiom.push(owner);
							let axiomObjectect = [];
							for(let prop = 0; prop < properties.length; prop++){
								axiomObjectect.push({IRI: await getFullName(properties[prop].value), inverseOf: properties[prop].subCompartments[1].value});
							}
							keysObject.axiom.push({axiom:  axiomObjectect});
							ontologyObject.push(keysObject);
						}
					}

					// Annotations

					const annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Annotation",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);
					for(let axiom = 0; axiom < annotations.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = await getAnnotationPropertyName(annotations[axiom]["AnnotationType"]);
						annotationObject.axiom.push({axiomSymbol: annotationType})
						if (isNamedClassReference(className)) {
							annotationObject.axiom.push({IRI: await getFullName(className)})
						} else if(className){
							let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
							annotationObject.axiom.push({"Expression": parsed_exp_data});
						}
						
						annotationObject.axiom.push({value: annotations[axiom]["Value"]})
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);

					}

					//Attributes
					const attributes = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Attributes",  [{title:"Name",name:"Name"},
					{title:"Type",name:"Type"},
					{title:"Multiplicity",name:"Multiplicity"},
					{title:"Annotation",name:"Annotation"},
					{title:"IsFunctional",name:"IsFunctional"},
					{title:"EquivalentProperties",name:"EquivalentProperties"},
					{title:"SuperProperties",name:"SuperProperties"},
					{title:"DisjointProperties",name:"DisjointProperties"},
					{title:"Language",name:"Language"}]);


					for(let axiom = 0; axiom < attributes.length; axiom++){

						const attribute = attributes[axiom];
						if (!attribute.Name) continue;
						const attributeType = attribute.Type;
						let propertyType = "Data";
						if(typeof ontology.Class[attributeType] !== "undefined" ||
						(typeof ontology.Classifier[attributeType] !== "undefined" && ontology.Classifier[attributeType] !== "Datatype enumeration (DataOneOf)")) propertyType = "Object";
						
						const attrName = await getFullName(attribute.Name);
						if (propertyType === "Data") ontology.DataProperty.push(attrName);
						//Name
						let attributeObject = {};
						attributeObject.type = "Declaration";
						attributeObject.axiom = {type: propertyType+"Property", axiom: {IRI: attrName}};
						ontologyObject.push(attributeObject);

						//Domain
						attributeObject = {};
						attributeObject.type = propertyType+"PropertyDomain";
						attributeObject.axiom = [];
						attributeObject.axiom.push({IRI: attrName});
						if (isNamedClassReference(className)) {
							attributeObject.axiom.push({IRI: await getFullName(className)})
						} else if(className){
							let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
							attributeObject.axiom.push({"Expression": parsed_exp_data});
						}
						ontologyObject.push(attributeObject);

                        const domain = attributeObject.axiom[1];
                        const classifierMode = ontology.Classifier[attribute.Type];
                        const range = classifierMode === "SKOS vocabulary"
                            ? "http://www.w3.org/2004/02/skos/core#Concept"
                            : (attribute.Type && (classifierMode || (functionalSyntax && propertyType === "Object")))
                                ? await getFullName(attribute.Type) : await getTypeExpression(attribute.Type, ontology);
                        if (range) {
                            ontologyObject.push({type: propertyType + "PropertyRange", axiom: [{IRI: attrName}, {IRI: range}]});
                        }
                        if (classifierMode === "SKOS vocabulary" && domain) {
                            const scheme = await getFullName(attribute.Type);
                            const expression = class_expression_grammar_parser_OWLGrEd.parse(
                                `<${attrName}> only (skos:Concept and skos:inScheme value <${scheme}>)`, {}
                            );
                            ontologyObject.push({type: "SubClassOf", axiom: [domain, [{Expression: expression}]]});
                        }
						// Multiplicity
						if(attribute.Multiplicity){
							let multiplicity = getMultiplicity(attribute.Multiplicity);
							attributeObject = {};
							attributeObject.type = "SubClassOf";
							attributeObject.axiom = [];
							if (isNamedClassReference(className)) {
								attributeObject.axiom.push({IRI: await getFullName(className)})
							} else if(className){
								let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
								attributeObject.axiom.push({"Expression": parsed_exp_data});
							}

							if(multiplicity.type === "max") attributeObject.axiom.push({type: propertyType+"MaxCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, {IRI: range}]});
							if(multiplicity.type === "min") attributeObject.axiom.push({type: propertyType+"MinCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, {IRI: range}]});
							if(multiplicity.type === "exact") attributeObject.axiom.push({type: propertyType+"ExactCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, {IRI: range}]});
							if(multiplicity.type === "range") {
								attributeObject.axiom.push({type: propertyType+"MaxCardinality", axiom: [{Number : multiplicity.max}, {IRI: attrName}, {IRI: range}]});
								ontologyObject.push(attributeObject);
								attributeObject = {};
								attributeObject.type = "SubClassOf";
								attributeObject.axiom = [];
								if (isNamedClassReference(className)) {
									attributeObject.axiom.push({IRI: await getFullName(className)})
								} else if(className){
									let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
									attributeObject.axiom.push({"Expression": parsed_exp_data});
								}
								attributeObject.axiom.push({type: propertyType+"MinCardinality", axiom: [{Number : multiplicity.min}, {IRI: attrName}, {IRI: range}]});
							}
							ontologyObject.push(attributeObject);
						}
						// FunctionalDataProperty( /../Name:$getUri(/Name /Namespace))
						// Functional Property
						if(attribute.IsFunctional === "true" || attribute.IsFunctional === true){
						attributeObject = {};
						attributeObject.type = "Functional"+propertyType+"Property";
						attributeObject.axiom = {IRI: attrName};
						ontologyObject.push(attributeObject);
						}

						// Equivalent Properties
						let properties = JSON.parse(attributes[axiom].EquivalentProperties);
						if (properties && properties.length > 0) {
							attributeObject = {};
							attributeObject.type = "Equivalent"+propertyType+"Properties";
							attributeObject.axiom = [];
							attributeObject.axiom.push({IRI: attrName});
							for(let prop = 0; prop < properties.length; prop++){
								attributeObject.axiom.push({IRI: await getFullName(properties[prop].value)});
							}
							ontologyObject.push(attributeObject);
						}

						// Disjoint Properties
						properties = JSON.parse(attributes[axiom].DisjointProperties);
						if (properties && properties.length > 0) {
							attributeObject = {};
							attributeObject.type = "Disjoint"+propertyType+"Properties";
							attributeObject.axiom = [];
							attributeObject.axiom.push({IRI: attrName});
							for(let prop = 0; prop < properties.length; prop++){
								attributeObject.axiom.push({IRI: await getFullName(properties[prop].value)});
							}
							ontologyObject.push(attributeObject);
						}

						// Sub Properties
						properties = JSON.parse(attributes[axiom].SuperProperties);

						if (properties && properties.length > 0) {
						  attributeObject = {};
						  attributeObject.type = "Sub"+propertyType+"PropertyOf";
						  attributeObject.axiom = [];
						  attributeObject.axiom.push({ IRI: attrName });

						  for (let prop = 0; prop < properties.length; prop++) {
							attributeObject.axiom.push({IRI: await getFullName(properties[prop].value)});
						  }

						  ontologyObject.push(attributeObject);
						}

						// Annotations
						properties = JSON.parse(attributes[axiom].Annotation);
						if (properties && properties.length > 0) {
							for(let prop = 0; prop < properties.length; prop++){
								let attributeObject = {};
								attributeObject.type = "AnnotationAssertion";
								attributeObject.axiom = [];
								const annotationType = await getAnnotationPropertyName(properties[prop]["annotationType"]);
								attributeObject.axiom.push({axiomSymbol: annotationType})

								attributeObject.axiom.push({IRI: attrName})
								attributeObject.axiom.push({value: functionalSyntax ? properties[prop]["value"] : '"'+ properties[prop]["value"]+ '"'})
								attributeObject.axiom.push({language: properties[prop]["language"]})
								ontologyObject.push(attributeObject);
							}
						}
					}
					
					const classIndividuals = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Individuals", [{title:"Individual",name:"Individual"}]);

					for(let axiom = 0; axiom < classIndividuals.length; axiom++){

						let individualProperties = JSON.parse(classIndividuals[axiom].Individual);
						
						
						const IndividualName = individualProperties[0].value;
						ontologyObject = createExportStructureElement(ontology, "NamedIndividual", IndividualName);
						ontologyObject.push({
							"type": "Declaration",
							"axiom": {
								"type": "NamedIndividual",
								"axiom": {
									"IRI": await getFullName(IndividualName)
								}
							}
						})
						ontologyObject.push(
						{
							"type": "ClassAssertion",
							"axiom": [
								{
									...owner
								},
								{
									"IRI": await getFullName(IndividualName)
								}
							]
						})
						
						// DataPropertyAssertion
						for(let axiom = 1; axiom < individualProperties.length; axiom++){
							let annotationObject = {};
							annotationObject.type = "DataPropertyAssertion";
							annotationObject.axiom = [];
							const PropertyName = await getFullName(individualProperties[axiom]["name"]);

							annotationObject.axiom.push({IRI: PropertyName})
							annotationObject.axiom.push({IRI: await getFullName(IndividualName)})
							annotationObject.axiom.push({value: individualProperties[axiom]["value"]})
							// annotationObject.axiom.push({type: await getTypeExpression(DataPropertyAssertion[axiom]["Type"], ontology)})
							ontologyObject.push(annotationObject);
						}
					}
					
				}  else if(elem_type[elemType]["name"] === "Restriction"){
					const Role = await elemOWLGrEd.getCompartmentValue("Role");
					const IsInverse = await elemOWLGrEd.getCompartmentValue("IsInverse");
					const Only = await elemOWLGrEd.getCompartmentValue("Only");
					const Some = await elemOWLGrEd.getCompartmentValue("Some");
					const Multiplicity = await elemOWLGrEd.getCompartmentValue("Multiplicity");

					// getDomainOrRange(/end/start)

					let clazz = await getElementsFromPath(["start"], elemOWLGrEd);
					
					let domain = await getDomainOrRange(clazz);
					let domainObject;
						
					if (isNamedClassReference(domain)) {
						let domainOrRange = await getFullName(domain);
						domainObject = {"IRI": domainOrRange}
					} else if(domain){
						let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(domain, {});
						domainObject = {"Expression": parsed_exp_data}
					} 
						
					clazz = await getElementsFromPath(["end"], elemOWLGrEd);

					let range = await getDomainOrRange(clazz);
					let rangeObject;
						
					if (isNamedClassReference(range)) {
						let domainOrRange = await getFullName(range);
						rangeObject = {"IRI": domainOrRange}
					} else if(range){
						let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(range, {});
						rangeObject = {"Expression": parsed_exp_data}
					} 
					
					

					ontologyObject = createExportStructureElement(ontology, "ObjectProperty", Role);


					let attributeObject = {};
					attributeObject.type = "SubClassOf";
					attributeObject.axiom = [];
					attributeObject.axiom.push(domainObject);

                    if (!Role || !domainObject || !rangeObject) continue;
                    const role = {IRI: await getFullName(Role), inverseOf: IsInverse};
                    for (const [enabled, type] of [[Only, "ObjectAllValuesFrom"], [Some, "ObjectSomeValuesFrom"]]) {
                      if (enabled === true || enabled === "true" ||
                          (type === "ObjectSomeValuesFrom" && !Multiplicity && ![true, "true"].includes(Only))) {
                        ontologyObject.push({type: "SubClassOf", axiom: [domainObject, {type, axiom: [role, rangeObject]}]});
                      }
                    }

					// Multiplicity
					if(Multiplicity){
						let multiplicity = getMultiplicity(Multiplicity);
						attributeObject = {};
						attributeObject.type = "SubClassOf";
						attributeObject.axiom = [];
						attributeObject.axiom.push(domainObject);
						let attrName = await getFullName(Role);
						if(multiplicity.type === "max") attributeObject.axiom.push({type: "ObjectMaxCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, rangeObject, IsInverse]});
						if(multiplicity.type === "min") attributeObject.axiom.push({type: "ObjectMinCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, rangeObject, IsInverse]});
						if(multiplicity.type === "exact") attributeObject.axiom.push({type: "ObjectExactCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, rangeObject, IsInverse]});
						if(multiplicity.type === "range") {
							attributeObject.axiom.push({type: "ObjectMaxCardinality", axiom: [{Number : multiplicity.max}, {IRI: attrName}, rangeObject, IsInverse]});
							ontologyObject.push(attributeObject);
							attributeObject = {};
							attributeObject.type = "SubClassOf";
							attributeObject.axiom = [];
							attributeObject.axiom.push(domainObject);
							attributeObject.axiom.push({type: "ObjectMinCardinality", axiom: [{Number : multiplicity.min}, {IRI: attrName}, rangeObject, IsInverse]});
						}
						ontologyObject.push(attributeObject);
					}
				} else if(elem_type[elemType]["name"] === "AnnotationProperty"){
					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "AnnotationProperty", className);
                    const prefixes = { ":": await getCurrentUri(), ...namespaceTable };
                    const propertyIri = annotationPropertyEndpointIri(className, "Domain", prefixes);
                    if (propertyIri) {
                        for (const field of ["Domain", "Range"]) {
                            const rows = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues(field);
                            const endpoints = new Set(rows.map(row => annotationPropertyEndpointIri(
                                row[field] ?? annotationPropertyEndpointInput(row.fulltext, field), field, prefixes)));
                            for (const iri of endpoints) {
                                if (iri) ontologyObject.push({
                                    type: "AnnotationProperty" + field, axiom: [{IRI: propertyIri}, {IRI: iri}]
                                });
                            }
                        }
                    }
					const annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Annotation",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);

					for(let axiom = 0; axiom < annotations.length; axiom++){
						const annotationType = await getAnnotationPropertyName(annotations[axiom].AnnotationType);
						if (!annotationType) continue;
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(className)})
						const value = annotations[axiom].Value ?? "";
                        const iri = !annotations[axiom].Language && /^<[^<>\s]+>$/.test(value);
                        annotationObject.axiom.push(iri ? {IRI: value.slice(1, -1)} :
                            {value: !annotations[axiom].Language && /^\\+<[^<>\s]+>$/.test(value) ? value.slice(1) : value});
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);
					}
				} else if(elem_type[elemType]["name"] === "DataType"){
					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "DataType", className);
					// Annotations
					const annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Annotation",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);

					for(let axiom = 0; axiom < annotations.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = await getAnnotationPropertyName(annotations[axiom]["AnnotationType"]);
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(className)})
						annotationObject.axiom.push({value:  annotations[axiom]["Value"]})
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);
					}

					//DataTypeDefinition
					const datatypeDefinition = await elemOWLGrEd.getCompartmentValue("DataTypeDefinition");
					if(datatypeDefinition){
						let annotationObject = {};
						annotationObject.type = "DataTypeDefinition";
						annotationObject.axiom = [];						
						annotationObject.axiom.push({IRI: await getFullName(className)})
						annotationObject.axiom.push({type: await getTypeExpression(datatypeDefinition, ontology)})
						ontologyObject.push(annotationObject);
					}

				} else if(elem_type[elemType]["name"] === "ObjectList"){
					
					const className = await elemOWLGrEd.getCompartmentValue("ClassName");
					ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
					const individuals = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Individuals");
					for(let axiom = 0; axiom < individuals.length; axiom++){
						let individual =  JSON.parse(individuals[axiom].Individual);

						for(let i = 0; i < individual.length; i++){
							let ind = individual[i];
							if(ind.id === "IRI"){
							  let annotationObject = {
								"type": "Declaration",
								"axiom": {
									"type": "NamedIndividual",
									"axiom": {
										"IRI": await getFullName(ind.value)
									}
								}
							  }
							  ontologyObject.push(annotationObject);
							  
							  
							  annotationObject = {
								"type": "ClassAssertion",
								"axiom": [
									await classAxiomOperand(className?.trim()),
									{"IRI": await getFullName(ind.value)}
								]
							  }
							  ontologyObject.push(annotationObject);
							} else if(ind.id.endsWith("_out")){
								let annotationObject = {
									"type": "ObjectPropertyAssertion",
									"axiom": [
										{"IRI": await getFullName(ind.name)},
										{"IRI": await getFullName(individual[0].value)},
										{"IRI": await getFullName(ind.value)}
									]
								}
								ontologyObject.push(annotationObject);
							} else {
								let annotationObject = {
									"type": "DataPropertyAssertion",
									"axiom": [
										{"IRI": await getFullName(ind.name)},
										{"IRI":  await getFullName(individual[0].value)},
										{"value": ind.value}
									]
								}
								ontologyObject.push(annotationObject);
							}
						}
					}
					
				} else if(elem_type[elemType]["name"] === "Object"){

					const className = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
					// DataPropertyAssertion
					const DataPropertyAssertion = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("DataPropertyAssertion");
					const NegativeDataPropertyAssertion = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("NegativeDataPropertyAssertion");

					for(let axiom = 0; axiom < DataPropertyAssertion.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "DataPropertyAssertion";
						annotationObject.axiom = [];
						const PropertyName = await getFullName(DataPropertyAssertion[axiom]["Property"]);

						annotationObject.axiom.push({IRI: PropertyName})
						annotationObject.axiom.push({IRI: await getFullName(className)})
						annotationObject.axiom.push({value: DataPropertyAssertion[axiom]["Value"]})
						annotationObject.axiom.push(await qualifierValueFields(
                            DataPropertyAssertion[axiom].Type, DataPropertyAssertion[axiom].Value, ontology, false))
						ontologyObject.push(annotationObject);
					}

					for(let axiom = 0; axiom < NegativeDataPropertyAssertion.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "NegativeDataPropertyAssertion";
						annotationObject.axiom = [];
						const PropertyName = await getFullName(NegativeDataPropertyAssertion[axiom]["Property"]);

						annotationObject.axiom.push({IRI: PropertyName})
						annotationObject.axiom.push({IRI: await getFullName(className)})
						annotationObject.axiom.push({value: NegativeDataPropertyAssertion[axiom]["Value"]})
						annotationObject.axiom.push(await qualifierValueFields(
                            NegativeDataPropertyAssertion[axiom].Type, NegativeDataPropertyAssertion[axiom].Value, ontology, false))
						ontologyObject.push(annotationObject);
					}

					//Annotations
					const annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Annotation",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);

					for(let axiom = 0; axiom < annotations.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = await getAnnotationPropertyName(annotations[axiom]["AnnotationType"]);
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(className)})
						annotationObject.axiom.push({value: annotations[axiom]["Value"]})
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);
					}
				} else if(elem_type[elemType]["name"] === "ObjectPropertyAssertion"){
					let clazzS = await getElementsFromPath(["end", "start"], elemOWLGrEd);
					let clazzO = await getElementsFromPath(["start", "end"], elemOWLGrEd);
					if(clazzS && clazzO){
						let objectName = await clazzS.getCompartmentValue("Name");
						const domain = await getFullName(objectName);
						
						let subjectName = await clazzO.getCompartmentValue("Name");
						const range = await getFullName(subjectName);
						
						let Property = await elemOWLGrEd.getCompartmentValue("Property");
						let IsNegativeAssertion = await elemOWLGrEd.getCompartmentValue("isNegative");

						if(Property){
							ontologyObject = createExportStructureElement(ontology, "NamedIndividual", objectName);
							let annotationObject = {};
							if(IsNegativeAssertion === "true")annotationObject.type = "NegativeObjectPropertyAssertion";
							else annotationObject.type = "ObjectPropertyAssertion";
							annotationObject.axiom = [];
							annotationObject.axiom.push({IRI: await getFullName(Property)})
							annotationObject.axiom.push({IRI: domain})
							annotationObject.axiom.push({IRI: range})
							ontologyObject.push(annotationObject);		
							
							let qualifierProperties = [];
							annotationObject.axiom.push({axiom: qualifierProperties})
							//Qualifiers
							let qualifiers = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Qualifiers");
							for(let axiom = 0; axiom < qualifiers.length; axiom++){
								let property = qualifiers[axiom]["Property"];
								let value = qualifiers[axiom]["Value"];
								let type = qualifiers[axiom]["Type"];
								
								if(property && value != null && (rdf12 || functionalSyntax || value !== "")){
									qualifierProperties.push(
									  {
										"type": "Annotation",
										"axiomSymbol": await getFullName(property),
										"value": value, 
										...await qualifierValueFields(type, value, ontology, rdf12 || functionalSyntax)
									  }	
									)

								}
								
							}
						}
						
					}
				} else if(elem_type[elemType]["name"] === "DataPropertyAssertion"){
					let clazzS = await getElementsFromPath(["end", "start"], elemOWLGrEd);
					if(clazzS){
						let objectName = await clazzS.getCompartmentValue("Name");
						const domain = await getFullName(objectName);

						let Property = await elemOWLGrEd.getCompartmentValue("Property");
						let Value = await elemOWLGrEd.getCompartmentValue("Value");
						let Type = await elemOWLGrEd.getCompartmentValue("Type");
						let IsNegativeAssertion = await elemOWLGrEd.getCompartmentValue("isNegative");

						if(Property && Value != null){
							ontologyObject = createExportStructureElement(ontology, "NamedIndividual", objectName);
							let annotationObject = {};
							if(IsNegativeAssertion === "true")annotationObject.type = "NegativeDataPropertyAssertion";
							else annotationObject.type = "DataPropertyAssertion";
							annotationObject.axiom = [];
							annotationObject.axiom.push({IRI: await getFullName(Property)})
							annotationObject.axiom.push({IRI: domain})
							annotationObject.axiom.push({value: Value})
							annotationObject.axiom.push(await qualifierValueFields(Type, Value, ontology, rdf12))
							ontologyObject.push(annotationObject); 
							
							
							let qualifierProperties = [];
							annotationObject.axiom.push({axiom: qualifierProperties})
							//Qualifiers
							let qualifiers = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Qualifiers");
							for(let axiom = 0; axiom < qualifiers.length; axiom++){
								let property = qualifiers[axiom]["Property"];
								let value = qualifiers[axiom]["Value"];
								let type = qualifiers[axiom]["Type"];
								
								if(property && value != null && (rdf12 || functionalSyntax || value !== "")){
									qualifierProperties.push(
									  {
										"type": "Annotation",
										"axiomSymbol": await getFullName(property),
										"value": value, 
										...await qualifierValueFields(type, value, ontology, rdf12 || functionalSyntax)
									  }	
									)

								}
								
							}
						}
					}
				} else if(elem_type[elemType]["name"] === "LinkObject"){
					let clazz = await getElementsFromPath(["start"], elemOWLGrEd);
					let objectName = await clazz.getCompartmentValue("Name");
					const domain = await getFullName(objectName);
					clazz = await getElementsFromPath(["end"], elemOWLGrEd);
					let subjectName = await clazz.getCompartmentValue("Name");
					const range = await getFullName(subjectName);

					let Property = await elemOWLGrEd.getCompartmentValue("Property");
					let IsNegativeAssertion = await elemOWLGrEd.getCompartmentValue("IsNegativeAssertion");

					let InvProperty = await elemOWLGrEd.getCompartmentValue("InvProperty");
					let InvIsNegativeAssertion = await elemOWLGrEd.getCompartmentValue("InvIsNegativeAssertion");

					if(Property){
						ontologyObject = createExportStructureElement(ontology, "NamedIndividual", objectName);
						let annotationObject = {};
						if(IsNegativeAssertion === "true")annotationObject.type = "NegativeObjectPropertyAssertion";
						else annotationObject.type = "ObjectPropertyAssertion";
						annotationObject.axiom = [];
						annotationObject.axiom.push({IRI: await getFullName(Property)})
						annotationObject.axiom.push({IRI: domain})
						annotationObject.axiom.push({IRI: range})
						ontologyObject.push(await withDiagramAxiomAnnotations(annotationObject,elemOWLGrEd,"Annotation"));
					}

					if(InvProperty){
						ontologyObject = createExportStructureElement(ontology, "NamedIndividual", subjectName);
						let annotationObject = {};
						if(InvIsNegativeAssertion === "true")annotationObject.type = "NegativeObjectPropertyAssertion";
						else annotationObject.type = "ObjectPropertyAssertion";
						annotationObject.axiom = [];
						annotationObject.axiom.push({IRI: await getFullName(InvProperty)})
						annotationObject.axiom.push({IRI: range})
						annotationObject.axiom.push({IRI: domain})
						ontologyObject.push(await withDiagramAxiomAnnotations(annotationObject,elemOWLGrEd,"AnnotationInv"));
					}
				} else if(elem_type[elemType]["name"] === "DataProperty"){
					let path = ["end", "start"];
					let clazz = await getElementsFromPath(path, elemOWLGrEd);
					let className;
					if(clazz) className = await getClassReference(clazz);
					else {
						className = await elemOWLGrEd.getCompartmentValue("Domain");
						if(!className) className = "Thing";
					}
					ontologyObject = createExportStructureElement(ontology, "Class", className);
					let range = await elemOWLGrEd.getCompartmentValue("Range");
					let property = await elemOWLGrEd.getCompartmentValue("Name");
					

					//Range type
					if(range && property){
						let attrName = await getFullName(property);
						let attributeObject = {};
						attributeObject.type = "DataPropertyRange";
						attributeObject.axiom = [];
						attributeObject.axiom.push({IRI: attrName});
						attributeObject.axiom.push({IRI: await getTypeExpression(range, ontology)});
						ontologyObject.push(attributeObject);
					}
					
					// Multiplicity
					let multip = await elemOWLGrEd.getCompartmentValue("Multiplicity");
					if(multip){
						let attrName = await getFullName(property);
						let multiplicity = getMultiplicity(multip);
						let attributeObject = {};
						attributeObject.type = "SubClassOf";
						attributeObject.axiom = [];
						if (isNamedClassReference(className)) {
							attributeObject.axiom.push({IRI: await getFullName(className)})
						} else if(className){
							let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
							attributeObject.axiom.push({"Expression": parsed_exp_data});
						}

						if(multiplicity.type === "max") attributeObject.axiom.push({type: "DataMaxCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, {IRI: await getTypeExpression(range, ontology)}]});
						if(multiplicity.type === "min") attributeObject.axiom.push({type: "DataMinCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, {IRI: await getTypeExpression(range, ontology)}]});
						if(multiplicity.type === "exact") attributeObject.axiom.push({type: "DataExactCardinality", axiom: [{Number : multiplicity.value}, {IRI: attrName}, {IRI: await getTypeExpression(range, ontology)}]});
						if(multiplicity.type === "range") {
							attributeObject.axiom.push({type: "DataMaxCardinality", axiom: [{Number : multiplicity.max}, {IRI: attrName}, {IRI: await getTypeExpression(range, ontology)}]});
							ontologyObject.push(attributeObject);
							attributeObject = {};
							attributeObject.type = "SubClassOf";
							attributeObject.axiom = [];
							if (isNamedClassReference(className)) {
								attributeObject.axiom.push({IRI: await getFullName(className)})
							} else if(className){
								let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
								attributeObject.axiom.push({"Expression": parsed_exp_data});
							}
							attributeObject.axiom.push({type: "DataMinCardinality", axiom: [{Number : multiplicity.min}, {IRI: attrName}, {IRI: await getTypeExpression(range, ontology)}]});
						}
						ontologyObject.push(attributeObject);
				    }
					
					// Functional Property
					let IsFunctional = await elemOWLGrEd.getCompartmentValue("IsFunctional");
					if(IsFunctional === "true" || IsFunctional === true){
						let attrName = await getFullName(property);
						let attributeObject = {};
						attributeObject.type = "FunctionalDataProperty";
						attributeObject.axiom = {IRI: attrName};
						ontologyObject.push(attributeObject);
					}
					const annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Annotation",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);

					for(let axiom = 0; axiom < annotations.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = await getAnnotationPropertyName(annotations[axiom]["AnnotationType"]);
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(className)})
						annotationObject.axiom.push({value:  annotations[axiom]["Value"]})
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);
					}
					
					let qualifiers = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Qualifiers");
					for(let axiom = 0; axiom < qualifiers.length; axiom++){
						
						let propertyName = await elemOWLGrEd.getCompartmentValue("Name");
						let property = qualifiers[axiom]["Property"];
						let type = qualifiers[axiom]["Type"];
						let multiplicity = qualifiers[axiom]["Multiplicity"];
						
						let annotationPropertyObject = createExportStructureElement(ontology, "AnnotationProperty", qualifiers[axiom]["Property"]);
						annotationPropertyObject.push(
							{
								"type": "Declaration",
								"axiom": {
									"type": "AnnotationProperty",
									"axiom": {
										"IRI": await getFullName(property)
									}
								}
							}
						)
						
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = "http://lumii.lv/2011/1.0/extended#qualifier";
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(propertyName)});
						annotationObject.axiom.push({IRI: await getFullName(property)});
						annotationObject.axiom.push({language: ""});
						
						let qualifierProperties = [];
						annotationObject.axiom.push({axiom: qualifierProperties})
						if(type){
							qualifierProperties.push(
							  {
								"type": "Annotation",
								"axiomSymbol": "http://www.w3.org/2000/01/rdf-schema#range",
								"axiom": {IRI: await qualifierTypeIri(type, ontology)}
							  }	
							)

						}
						if(multiplicity){
							multiplicity = getMultiplicity(multiplicity);
							if (rdf12 || functionalSyntax) {
								const terms = {
									max: [["maxCardinality", multiplicity.value]],
									min: [["minCardinality", multiplicity.value]],
									exact: [["cardinality", multiplicity.value]],
									range: [["minCardinality", multiplicity.min], ["maxCardinality", multiplicity.max]]
								}[multiplicity.type] || [];
								for (const [predicate, value] of terms) {
									qualifierProperties.push({
										type: "Annotation", axiomSymbol: "http://www.w3.org/2002/07/owl#" + predicate,
										axiom: {Number: value}
									});
								}
								ontologyObject.push(annotationObject);
								continue;
							}
							let axiomSymbol;
							let multiplicityValue = multiplicity.value;
							if(multiplicity.type === "max") {
								axiomSymbol = "http://www.w3.org/2002/07/owl#maxCardinality";
							}
							if(multiplicity.type === "min") {
								axiomSymbol = "http://www.w3.org/2002/07/owl#minCardinality";
							}
							if(multiplicity.type === "exact") {
								axiomSymbol = "http://www.w3.org/2002/07/owl#qualifiedCardinality";
							}
							if(multiplicity.type === "range") {
								
							}
							
							qualifierProperties.push(
							  {
								"type": "Annotation",
								"axiomSymbol": axiomSymbol,
								"axiom": {Number: multiplicityValue}
							  }	
							)

						}
						
						ontologyObject.push(annotationObject);
							
					}
					
				} else if(elem_type[elemType]["name"] === "Association" || elem_type[elemType]["name"] === "ObjectProperty"){
					let propertyName = await elemOWLGrEd.getCompartmentValue("Name");
					ontologyObject = createExportStructureElement(ontology, "ObjectProperty", propertyName);
					let annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Annotation",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);

					for(let axiom = 0; axiom < annotations.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = await getAnnotationPropertyName(annotations[axiom]["AnnotationType"]);
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(propertyName)})
						annotationObject.axiom.push({value: annotations[axiom]["Value"]})
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);
					}

					let Multiplicity  = await elemOWLGrEd.getCompartmentValue("Multiplicity");

					// Multiplicity
					if(propertyName && Multiplicity && Multiplicity !== "*"){
						let path = ["start"];
						if( elem_type[elemType]["name"] === "ObjectProperty") path = ["end", "start"];
						let clazz = await getElementsFromPath(path, elemOWLGrEd);
						let domainObject;
						
						if(clazz){
							let domain = await getDomainOrRange(clazz);
							
							
							if (isNamedClassReference(domain)) {
								let domainOrRange = await getFullName(domain);
								domainObject = {"IRI": domainOrRange}
							} else if(domain){
								let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(domain, {});
								domainObject = {"Expression": parsed_exp_data}
							} 
						}
						path = ["end"];
						if( elem_type[elemType]["name"] === "ObjectProperty") path = ["start", "end"];
						clazz = await getElementsFromPath(path, elemOWLGrEd);
						let rangeObject;
						// const range = await getFullName(await getDomainOrRange(clazz));
						if(clazz){	
							let range = await getDomainOrRange(clazz);
							
							if (isNamedClassReference(range)) {
								let domainOrRange = await getFullName(range);
								rangeObject = {"IRI": domainOrRange}
							} else if(range){
								let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(range, {});
								rangeObject = {"Expression": parsed_exp_data}
							} 
						}
						if(rangeObject && domainObject){
							let multiplicity = getMultiplicity(Multiplicity);
							let attributeObject = {};
							attributeObject.type = "SubClassOf";
							attributeObject.axiom = [];
							attributeObject.axiom.push(domainObject);
							

							if(multiplicity.type === "max") attributeObject.axiom.push({type: "ObjectMaxCardinality", axiom: [{Number : multiplicity.value}, {IRI: await getFullName(propertyName)}, rangeObject]});
							if(multiplicity.type === "min") attributeObject.axiom.push({type: "ObjectMinCardinality", axiom: [{Number : multiplicity.value}, {IRI: await getFullName(propertyName)}, rangeObject]});
							if(multiplicity.type === "exact") attributeObject.axiom.push({type: "ObjectExactCardinality", axiom: [{Number : multiplicity.value}, {IRI: await getFullName(propertyName)}, rangeObject]});
							if(multiplicity.type === "range") {
								attributeObject.axiom.push({type: "ObjectMaxCardinality", axiom: [{Number : multiplicity.max}, {IRI: await getFullName(propertyName)}, rangeObject]});
								ontologyObject.push(attributeObject);
								attributeObject = {};
								attributeObject.type = "SubClassOf";
								attributeObject.axiom = [];
								attributeObject.axiom.push(domainObject);
								attributeObject.axiom.push({type: "ObjectMinCardinality", axiom: [{Number : multiplicity.min}, {IRI: await getFullName(propertyName)}, rangeObject]});
							}
							ontologyObject.push(attributeObject);
						}
					}



					propertyName = await elemOWLGrEd.getCompartmentValue("NameInv");
					annotations = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("AnnotationInv",  [{title:"AnnotationType",name:"AnnotationType"},
					{title:"Value",name:"Value"},
					{title:"Language",name:"Language"}]);

					for(let axiom = 0; axiom < annotations.length; axiom++){
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = await getAnnotationPropertyName(annotations[axiom]["AnnotationType"]);
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(propertyName)})
						annotationObject.axiom.push({value: annotations[axiom]["Value"]})
						annotationObject.axiom.push({language: annotations[axiom]["Language"]})
						ontologyObject.push(annotationObject);
					}

					Multiplicity  = await elemOWLGrEd.getCompartmentValue("MultiplicityInv");
					// MultiplicityInv
					if(propertyName && Multiplicity && Multiplicity !== "*"){

						let clazz = await getElementsFromPath(["end"], elemOWLGrEd);
						// const domain = await getFullName(await getDomainOrRange(clazz));
						let domain = await getDomainOrRange(clazz);
						let domainObject;
						
						if (isNamedClassReference(domain)) {
							let domainOrRange = await getFullName(domain);
							domainObject = {"IRI": domainOrRange}
						} else if(domain){
							let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(domain, {});
							domainObject = {"Expression": parsed_exp_data}
						} 
						
						clazz = await getElementsFromPath(["start"], elemOWLGrEd);
						// const range = await getFullName(await getDomainOrRange(clazz));
						let range = await getDomainOrRange(clazz);
						let rangeObject;
						
						if (isNamedClassReference(range)) {
							let domainOrRange = await getFullName(range);
							rangeObject = {"IRI": domainOrRange}
						} else if(range){
							let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(range, {});
							rangeObject = {"Expression": parsed_exp_data}
						} 
						
						let multiplicity = getMultiplicity(Multiplicity);
						let attributeObject = {};
						attributeObject.type = "SubClassOf";
						attributeObject.axiom = [];
						attributeObject.axiom.push(domainObject);

						if(multiplicity.type === "max") attributeObject.axiom.push({type: "ObjectMaxCardinality", axiom: [{Number : multiplicity.value}, {IRI: await getFullName(propertyName)}, rangeObject]});
						if(multiplicity.type === "min") attributeObject.axiom.push({type: "ObjectMinCardinality", axiom: [{Number : multiplicity.value}, {IRI: await getFullName(propertyName)}, rangeObject]});
						if(multiplicity.type === "exact") attributeObject.axiom.push({type: "ObjectExactCardinality", axiom: [{Number : multiplicity.value}, {IRI: await getFullName(propertyName)}, rangeObject]});
						if(multiplicity.type === "range") {
							attributeObject.axiom.push({type: "ObjectMaxCardinality", axiom: [{Number : multiplicity.max}, {IRI: await getFullName(propertyName)}, rangeObject]});
							ontologyObject.push(attributeObject);
							attributeObject = {};
							attributeObject.type = "SubClassOf";
							attributeObject.axiom = [];
							attributeObject.axiom.push(domainObject);
							attributeObject.axiom.push({type: "ObjectMinCardinality", axiom: [{Number : multiplicity.min}, {IRI: await getFullName(propertyName)}, rangeObject]});
						}
						ontologyObject.push(attributeObject);
					}


					//propertyChain
					let propertyChains = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("PropertyChains");
					for(let axiom = 0; axiom < propertyChains.length; axiom++){
						let propertyName = await elemOWLGrEd.getCompartmentValue("Name");
						let properties = JSON.parse(propertyChains[axiom].PropertyChain);
						if (properties && properties.length > 0) {
							let keysObject = {};
							keysObject.type = "SubObjectPropertyOf";
							keysObject.axiom = [];
							keysObject.axiom.push({IRI:  await getFullName(propertyName)});

							let axiomObjectect = [];
							for(let prop = 0; prop < properties.length; prop++){
								axiomObjectect.push({IRI: await getFullName(properties[prop].value), inverseOf: properties[prop].subCompartments[1].value});
							}
							keysObject.axiom.push({axiom: {type: "ObjectPropertyChain", axiom:axiomObjectect}});
							ontologyObject.push(keysObject);
						}
					}

					propertyChains = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("PropertyChainsInv");
					for(let axiom = 0; axiom < propertyChains.length; axiom++){
						let propertyName = await elemOWLGrEd.getCompartmentValue("NameInv");
						let properties = JSON.parse(propertyChains[axiom].PropertyChain);
						if (properties && properties.length > 0) {
							let keysObject = {};
							keysObject.type = "SubObjectPropertyOf";
							keysObject.axiom = [];
							keysObject.axiom.push({IRI:  await getFullName(propertyName)});

							let axiomObjectect = [];
							for(let prop = 0; prop < properties.length; prop++){
								axiomObjectect.push({IRI: await getFullName(properties[prop].value), inverseOf: properties[prop].subCompartments[1].value});
							}
							keysObject.axiom.push({axiom: {type: "ObjectPropertyChain", axiom:axiomObjectect}});

							ontologyObject.push(keysObject);
						}
					}
					
					let qualifiers = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues("Qualifiers");
					for(let axiom = 0; axiom < qualifiers.length; axiom++){
						
						let propertyName = await elemOWLGrEd.getCompartmentValue("Name");
						let property = qualifiers[axiom]["Property"];
						let type = qualifiers[axiom]["Type"];
						let multiplicity = qualifiers[axiom]["Multiplicity"];
						
						let annotationPropertyObject = createExportStructureElement(ontology, "AnnotationProperty", qualifiers[axiom]["Property"]);
						annotationPropertyObject.push(
							{
								"type": "Declaration",
								"axiom": {
									"type": "AnnotationProperty",
									"axiom": {
										"IRI": await getFullName(property)
									}
								}
							}
						)
						
						let annotationObject = {};
						annotationObject.type = "AnnotationAssertion";
						annotationObject.axiom = [];
						const annotationType = "http://lumii.lv/2011/1.0/extended#qualifier";
						annotationObject.axiom.push({axiomSymbol: annotationType})

						annotationObject.axiom.push({IRI: await getFullName(propertyName)});
						annotationObject.axiom.push({IRI: await getFullName(property)});
						annotationObject.axiom.push({language: ""});
						
						let qualifierProperties = [];
						annotationObject.axiom.push({axiom: qualifierProperties})
						if(type){
							qualifierProperties.push(
							  {
								"type": "Annotation",
								"axiomSymbol": "http://www.w3.org/2000/01/rdf-schema#range",
								"axiom": {IRI: await qualifierTypeIri(type, ontology)}
							  }	
							)

						}
						if(multiplicity){
							multiplicity = getMultiplicity(multiplicity);
							if (rdf12 || functionalSyntax) {
								const terms = {
									max: [["maxCardinality", multiplicity.value]],
									min: [["minCardinality", multiplicity.value]],
									exact: [["cardinality", multiplicity.value]],
									range: [["minCardinality", multiplicity.min], ["maxCardinality", multiplicity.max]]
								}[multiplicity.type] || [];
								for (const [predicate, value] of terms) {
									qualifierProperties.push({
										type: "Annotation", axiomSymbol: "http://www.w3.org/2002/07/owl#" + predicate,
										axiom: {Number: value}
									});
								}
								ontologyObject.push(annotationObject);
								continue;
							}
							let axiomSymbol;
							let multiplicityValue = multiplicity.value;
							if(multiplicity.type === "max") {
								axiomSymbol = "http://www.w3.org/2002/07/owl#maxCardinality";
							}
							if(multiplicity.type === "min") {
								axiomSymbol = "http://www.w3.org/2002/07/owl#minCardinality";
							}
							if(multiplicity.type === "exact") {
								axiomSymbol = "http://www.w3.org/2002/07/owl#qualifiedCardinality";
							}
							if(multiplicity.type === "range") {
								
							}
							
							qualifierProperties.push(
							  {
								"type": "Annotation",
								"axiomSymbol": axiomSymbol,
								"axiom": {Number: multiplicityValue}
							  }	
							)

						}
						
						ontologyObject.push(annotationObject);
							
					}
					
                } else if (elem_type[elemType].name === "HorizontalFork") {
                    const outgoing = normalizeLinks(await elemOWLGrEd.getStartLinks());
                    const incoming = normalizeLinks(await elemOWLGrEd.getEndLinks());
                    const parents = [], branches = [];
                    for (const link of outgoing) {
                      const type = await link.getElementTypeName();
                      if (type === "GeneralizationToFork") parents.push(link);
                      if (type === "AssocToFork") branches.push({link, reversed:true});
                    }
                    for (const link of incoming) if (await link.getElementTypeName() === "AssocToFork")
                      branches.push({link, reversed:false});
                    if (parents.length !== 1) continue;
                    const connector = parents[0];
                    const parent = await connector.getEndElement();
                    const parentName = await getClassReference(parent);
                    if (!parentName) continue;
                    const parentOperand = await classAxiomOperand(parentName);
                    const disjoint = await connector.getCompartmentValue("Disjoint");
                    const complete = await connector.getCompartmentValue("Complete");
                    const members = [];
                    for (const {link:branch,reversed} of branches) {
                      const child = reversed ? await branch.getEndElement() : await branch.getStartElement();
                      const name = await getClassReference(child);
                      if (!name) continue;
                      const operand = await classAxiomOperand(name);
                      members.push(operand);
                      createExportStructureElement(ontology, "Class", name)
                        .push(await withDiagramAxiomAnnotations({type:"SubClassOf",axiom:[operand,parentOperand]},branch));
                    }
                    if (members.length > 1 && members.length === branches.length) {
                      const axioms = createExportStructureElement(ontology, "Class", parentName);
                      if (disjoint === true || disjoint === "true") {
                        axioms.push({type: "DisjointClasses", axiom: members});
                      }
                      if (complete === true || complete === "true") {
                        axioms.push({type: "EquivalentClasses", axiom: [
                          parentOperand, {type: "ObjectUnionOf", axiom: members}
                        ]});
                      }
                    }
                } else if (["EquivalentClasses", "DisjointClasses"].includes(elem_type[elemType].name)) {
                    const classes = removeDuplicatesById([
                      ...await getElementsFromPath2(["start","end"], elemOWLGrEd),
                      ...await getElementsFromPath2(["end","start"], elemOWLGrEd)
                    ]);
                    const references = await Promise.all(classes.map(getClassReference));
                    if (references.length > 1 && references.every(Boolean)) {
                      const operands = await Promise.all(references.map(classAxiomOperand));
                      createExportStructureElement(ontology, "Class", references[0])
                        .push(await withDiagramAxiomAnnotations({type:elem_type[elemType].name,axiom:operands},elemOWLGrEd));
                    }
				} else if(elem_type[elemType]["name"] === "SameAsIndivids" || elem_type[elemType]["name"] === "DifferentIndivids"){
					let classes = await getElementsFromPath2(["start", "end"], elemOWLGrEd)
					let classes2 = await getElementsFromPath2(["end", "start"], elemOWLGrEd)
					classes = classes.concat(classes2);

					if(classes.length > 1){
						const className = await classes[0].getCompartmentValue("Name");
						ontologyObject = createExportStructureElement(ontology, "NamedIndividual", className);
						let disjointObject = {type: elem_type[elemType]["name"], axiom : []}
						for(let d = 0; d < classes.length; d++){
							let disName = await classes[d].getCompartmentValue("Name");
							disName = await getFullName(disName);
							disjointObject.axiom.push({IRI: disName});
						}
						ontologyObject.push(await withDiagramAxiomAnnotations(disjointObject,elemOWLGrEd));
					}
				} else if(elem_type[elemType]["name"] === "Annotation"){

					let annotationType = await elemOWLGrEd.getCompartmentValue("AnnotationType");
					const property = await elemOWLGrEd.getCompartmentValue("Property");
					const language = await elemOWLGrEd.getCompartmentValue("Language");
					const value = await elemOWLGrEd.getCompartmentValue("Value");
					annotationType = await getAnnotationPropertyName(annotationType);

					let classes = await getElementsFromPath2(["start", "end"], elemOWLGrEd)
					let classes2 = await getElementsFromPath2(["end", "start"], elemOWLGrEd)
					classes = classes.concat(classes2);
					if(typeof value !== "undefined" && value !== null && value !=="" &&
						typeof annotationType !== "undefined" && annotationType !== null && annotationType !==""){
						if(typeof property !== "undefined" && property !== null && property !==""){
							ontologyObject = createExportStructureElement(ontology, "Ontology", "Ontology");
							let annotationObject = {};
							annotationObject.type = "AnnotationAssertion";
							annotationObject.axiom = [];
							annotationObject.axiom.push({axiomSymbol: annotationType})

							annotationObject.axiom.push({IRI: await getFullName(property)})
							annotationObject.axiom.push({value: value})
							if(typeof language !== "undefined" && language !== null && language !=="")annotationObject.axiom.push({language: language})
							ontologyObject.push(annotationObject);
						} else if(classes.length === 0){
							ontologyObject = createExportStructureElement(ontology, "Ontology", "Ontology");
							let annotationObject = {type: "Annotation", axiom : []};

							annotationObject.axiom.push({axiomSymbol: annotationType})
							annotationObject.axiom.push({value: value})
							if(typeof language !== "undefined" && language !== null && language !=="")annotationObject.axiom.push({language: language})
							ontologyObject.push(annotationObject);
						} else {
							// for each box create annatation assertion
							for(let c = 0; c < classes.length; c++){
								
								let className = await classes[c].getCompartmentValue("Name");
								if(!className){
									const equivalentClasses = await classes[c].getMultiCompartmentSubCompartmentValues("EquivalentClasses");
									if(equivalentClasses.length> 0) className = equivalentClasses[0].EquivalentClass;
								}
								const elem_type = ElementTypes.findOne({_id:classes[c].obj.elementTypeId, diagramTypeId:active_diagram_type_id});
								let elemTypeMap = {
									"Class":"Class",
									"Object":"NamedIndividual",
									"AnnotationProperty":"AnnotationProperty",
									"DataType":"DataType"
								}
								ontologyObject = createExportStructureElement(ontology, elemTypeMap[elem_type.name], className);

								let annotationObject = {};
								annotationObject.type = "AnnotationAssertion";
								annotationObject.axiom = [];
								annotationObject.axiom.push({axiomSymbol: annotationType})

								if (isNamedClassReference(className)) {
									annotationObject.axiom.push({IRI: await getFullName(className)});
								} else if(className){
									let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(className, {});
									annotationObject.axiom.push({"Expression": parsed_exp_data});
								}
								const connected = ['Class','Object'].includes(elem_type.name) &&
                                  annotationObject.axiom[1]?.IRI && connectedAnnotationExportValue(value,language);
                                if (connected) {
                                  annotationObject.connectedAnnotation = true;
                                  annotationObject.axiom.push(connected.value,{
                                    ...(connected.language ? {language:connected.language} : {}),
                                    ...(connected.value.type ? {type:connected.value.type} : {})
                                  });
                                } else {
                                  annotationObject.axiom.push({value});
                                  if (language) annotationObject.axiom.push({language});
                                }
								ontologyObject.push(annotationObject);

							}
						}
					}

				}
			}
		}
	}

    combineDiagramDataPropertyRanges(ontology.Class);

    // Text and a graphical element can both show the same axiom.
    // Prefer the annotated occurrence when the operands match.
    const annotatedBinary = new Set();
    const binaryKey = (type, operands) => JSON.stringify([type,operands]);
    for (const [name, axioms] of Object.entries(ontology.NamedIndividual)) {
      const explicitExpressions = new Set(axioms.filter(axiom => axiom?.type === 'ClassAssertion' &&
        axiom.axiom?.[0]?.Expression && !classNameConjuncts.has(axiom)).map(axiom => binaryKey(axiom.type,axiom.axiom)));
      ontology.NamedIndividual[name] = axioms.flatMap(axiom => {
        const terms = classNameConjuncts.get(axiom);
        if (!terms) return [axiom];
        // A graphical anonymous Class may intentionally own the complete expression and its annotations.
        if (explicitExpressions.has(binaryKey(axiom.type,axiom.axiom))) return [];
        return terms.map(IRI => ({...axiom,axiom:[{IRI},axiom.axiom[1]]}));
      });
    }
    const annotationPlacementTypes = new Set(["ClassAssertion","SubClassOf","SubObjectPropertyOf",
      "SameIndividual","DifferentIndividuals","EquivalentClasses","DisjointClasses"]);
    for (const bucket of [ontology.Class,ontology.ObjectProperty,ontology.NamedIndividual]) {
      for (const axioms of Object.values(bucket)) for (const axiom of axioms) {
        if (axiom?.annotations?.length && annotationPlacementTypes.has(axiom.type))
          annotatedBinary.add(binaryKey(axiom.type,axiom.axiom));
      }
      for (const [name,axioms] of Object.entries(bucket)) bucket[name] = axioms.flatMap(axiom => {
        if (!annotationPlacementTypes.has(axiom?.type) || axiom.annotations?.length || !Array.isArray(axiom.axiom)) return [axiom];
        const [first,second] = axiom.axiom;
        if (Array.isArray(second)) {
          const remaining = second.filter(operand=>!annotatedBinary.has(binaryKey(axiom.type,[first,operand])));
          return remaining.length ? [{...axiom,axiom:[first,remaining]}] : [];
        }
        return annotatedBinary.has(binaryKey(axiom.type,axiom.axiom)) ? [] : [axiom];
      });
    }
    const classAssertions = new Set();
    for (const [name, axioms] of Object.entries(ontology.NamedIndividual)) {
      ontology.NamedIndividual[name] = axioms.filter(axiom => {
        if (axiom?.type !== "ClassAssertion") return true;
        const key = JSON.stringify(axiom);
        if (classAssertions.has(key)) return false;
        classAssertions.add(key);
        return true;
      });
    }
	// console.log("OOOOOOOOOOOOOOO", ontology);
	return ontology;
 }


function combineDiagramDataPropertyRanges(classes) {
    const rangesByProperty = new Map();
    for (const [owner, axioms] of Object.entries(classes)) {
      classes[owner] = axioms.filter(axiom => {
        if (axiom?.type !== 'DataPropertyRange') return true;
        const [property, range] = axiom.axiom;
        if (!property?.IRI || !range?.IRI) return true;
        const first = !rangesByProperty.has(property.IRI);
        if (first) rangesByProperty.set(property.IRI, {axiom, ranges:new Map()});
        rangesByProperty.get(property.IRI).ranges.set(JSON.stringify(range.IRI), range.IRI);
        return first;
      });
    }
    for (const {axiom, ranges} of rangesByProperty.values()) {
      if (ranges.size < 2) continue;
      // Each displayed range constrains the same property, even when a
      // diagram displays that property in more than one place.
      const items = [...ranges.values()].map(range => typeof range === 'string'
        ? {dataPrimaryType:'datatype', datatype:{type:'IRI', value:{IRItype:'fullIRI', value:range}}}
        : {dataPrimaryType:'dataRange', dataRange:range});
      axiom.axiom[1] = {IRI:{grammarProduction:'dataConjunction', items}};
    }
}

function downloadTextAsFile(text, filename, mime = 'text/plain;charset=utf-8') {
  const blob = new Blob([text], { type: mime });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  URL.revokeObjectURL(url);
}

function guessFilename(onto, format) {
  // Try to extract ontology IRI or fallback name
  const iri = (onto && (onto.iri || onto.IRI || onto.ontologyIRI || onto.name)) || 'ontology';
  const localName = iri.split(/[\/#]/).filter(Boolean).pop() || 'ontology';

  // Pick file extension by RDF serialization format
  const extMap = {
    'text/turtle': 'ttl',
    'application/rdf+xml': 'owl',
    'application/n-triples': 'nt',
    'text/n3': 'n3',
    'application/ld+json': 'jsonld'
  };

  const ext = extMap[format] || 'owl'; // default fallback
  return `${localName}.${ext}`;
}

function mimeForFormat(format) {
  const mimeMap = {
    'text/turtle': 'text/turtle;charset=utf-8',
    'application/rdf+xml': 'application/rdf+xml;charset=utf-8',
    'application/n-triples': 'application/n-triples;charset=utf-8',
    'text/n3': 'text/n3;charset=utf-8',
    'application/ld+json': 'application/ld+json;charset=utf-8'
  };

  return mimeMap[format] || 'application/octet-stream';
}

async function generateRDFLibSyntax(ontology, format, namespaces, filename) {
  const text = await new Promise((resolve, reject) => {
    Meteor.call('generateOwlRDFLib', ontology, namespaces, format, (error, result) => {
      if (error) reject(error);
      else resolve(result);
    });
  });
  downloadTextAsFile(text, filename ?? guessFilename(ontology, format), mimeForFormat(format));
}

function createExportStructureElement(object, topLeveName, name) {
    if(typeof object[topLeveName][name] === "undefined"){
		object[topLeveName][name] = [];
	}

    return object[topLeveName][name];
}

async function diagramAxiomAnnotations(element, compartment = "Annotation") {
    const rows = await element.getMultiCompartmentSubCompartmentValues(compartment);
    const annotations = [];
    for (const row of rows) {
      const cells = row.fulltext?.subCompartments?.[compartment];
      const read = name => row[name] ?? cells?.[name]?.input;
      const AnnotationType = read("AnnotationType"), Value = read("Value"), Language = read("Language");
      if (!AnnotationType || Value == null) continue;
      const language = Language?.trim().replace(/^@/,'');
      const property = await getAnnotationPropertyName(AnnotationType);
      const annotation = {axiomSymbol:await getAnnotationPropertyName(property), axiom:{value:Value}};
      // The graphical annotation rows have a Value and a Language field.
      // Use RDF term notation in Value for IRIs and typed literals.
      if (language) annotation.language = language;
      else if (/^<[^<>\s]+>$/.test(Value)) annotation.axiom = {IRI:Value.slice(1,-1)};
      else if (/^_:[^\s]+$/.test(Value)) annotation.axiom = {IRI:Value};
      else {
        const quoted = /^("(?:[^"\\]|\\.)*")(?:\^\^<([^<>\s]+)>)?$/.exec(Value);
        if (quoted) {
          try {
            annotation.axiom.value = JSON.parse(quoted[1]);
            if (quoted[2]) annotation.datatype = quoted[2];
          } catch { /* A non-JSON quoted value remains an ordinary literal. */ }
        }
      }
      annotations.push(annotation);
    }
    return annotations;
}

async function withDiagramAxiomAnnotations(axiom, element, compartment) {
    const annotations = await diagramAxiomAnnotations(element,compartment);
    return annotations.length ? {...axiom,annotations} : axiom;
}


async function getFilters(parseResult, elemOWLGrEd) {
    let result = false;

    for (const key of Object.keys(parseResult)) {
        if (await getFilter(parseResult[key], elemOWLGrEd) === true) {
            result = true;
        }
    }
    return result;
}


async function getFilter(value, elemOWLGrEd) {
    let filterItem1 = await getFilterItem(value["filterItem1"], elemOWLGrEd);
    let filterItem2 = await getFilterItem(value["filterItem2"], elemOWLGrEd);
    let filterOp = value["filterOp"];
	let compare = await compareFilterItems(filterItem1, filterItem2, filterOp);
    return compare
}

async function getFilterItem(filterItemTable,elemOWLGrEd) {

    if (filterItemTable.function !== undefined) {
        return await createFunctionAxiom(filterItemTable.function, {}, elemOWLGrEd);
    } else if (filterItemTable.string !== undefined) {
        return filterItemTable.string;
	} else if (filterItemTable[0] === "'" && filterItemTable[2] === "'") {
        return filterItemTable[1];
    } else if (filterItemTable.number !== undefined) {
        return filterItemTable.number;
    } else if (filterItemTable.boolean !== undefined) {
        return filterItemTable.boolean;
    } else if (filterItemTable.path !== undefined) {
        return getValueFromPath(filterItemTable.path, elemOWLGrEd);
	} else if (Array.isArray(filterItemTable)) {
    } else if (filterItemTable.pathFunction !== undefined) {

		if(filterItemTable.pathFunction.function !== undefined && filterItemTable.pathFunction.function.functionType !== undefined &&
            filterItemTable.pathFunction.function.functionType === "value"
        ){
			if(filterItemTable.pathFunction.path !== undefined){
			   let compartmentsObjects = [];
               let compartment = await getCompartmentsFromPathSimple(filterItemTable.pathFunction.path, elemOWLGrEd);
               return compartment;
			}
        }else if (
            filterItemTable.pathFunction.function !== undefined &&
            filterItemTable.pathFunction.function === "isEmpty"
        ) {
            let elements;
            if (/^[a-z]/.test(filterItemTable.pathFunction.path[0])) {//?????
                elements = await getElementsFromPath(filterItemTable.pathFunction.path);
            } else {
                elements = await getCompartmentsFromPath(filterItemTable.pathFunction.path);
            }
			// TO DO
			return "";
            // return elements === null || elements.attr("value") === "" ? "true" : "false";
        } else if (
            filterItemTable.pathFunction.function !== undefined &&
            filterItemTable.pathFunction.function === "isURI"
        ) {
            let comp = await getCompartmentsFromPath(filterItemTable.pathFunction.path);
            // let parseResult = URIgrammar().test(comp.attr("value")) ? comp.attr("value") : "NOT";
            // return parseResult !== "NOT" ? "true" : "false";
			//TO DO
			return "false"
        } else if (
            filterItemTable.pathFunction.function !== undefined &&
            filterItemTable.pathFunction.function === "elemType"
        ) {
            // let elements = await getElementsFromPath(filterItemTable.pathFunction.path);
            // return elements.find("/elemType").attr("id");
			// TO DO
			return null;
        }
    }
}

async function compareFilterItems(filterItem1, filterItem2, filterOp) {
    // "==" / "!=" / ">"
    if (filterItem1 !== null && filterItem2 !== null && filterOp !== null) {
        if (filterOp === "==" && filterItem1 === filterItem2) return true;
        else if (filterOp === "!=" && filterItem1 !== filterItem2) return true;
        else if (filterOp === ">" && filterItem1 > filterItem2) return true;
    } else if (filterOp === "!=" && (filterItem1 === null || filterItem2 === null)) {
        return true;
    }
    return false;
}

async function getCompartmentsFromPath(pathTable, elemOWLGrEd){
	let compartments = await elemOWLGrEd.getMultiCompartmentSubCompartmentValues(pathTable[0]);
	return compartments
}

async function getCompartmentsFromPathSimple(pathTable, elemOWLGrEd){
	let compartments = await elemOWLGrEd.getCompartmentValue(pathTable[0])
	return compartments
}

async function getObjectExpression(elem){
	const elemName = await elem.getCompartmentValue("Name");
  return elemName;
  return "TO DO getObjectExpression"
}

async function concatAxiom(parseResult, axiom, ontologyObject, elemOWLGrEd) {
    if (typeof parseResult === "object" && parseResult !== null && typeof parseResult !== "function") {
        let ontologyObjects = [];
		for (let key in parseResult) {
		  if(typeof parseResult[key] !== "function"){
            let value = parseResult[key];
            if (key === "function") {
                ontologyObject =  await createFunctionAxiom(value, {}, elemOWLGrEd);
            } else if(key === "axiomSymbol"){
				ontologyObject["axiomSymbol"] = value;
			} else if(key === "axiom"){
				ontologyObject["type"] = value.string;
				let axiomObject =  await concatAxiom({expressions: value.expressions}, "", {}, elemOWLGrEd);
				ontologyObject["axiom"] = axiomObject;
				// axiom = value.string + "("+ await concatAxiom({expressions: value.expressions}, axiom) + ")";
			} else if (key === "pathFunction" && value["path"] !== undefined) {
				let compartmentsObjects = [];
                let compartments = await getCompartmentsFromPath(value["path"], elemOWLGrEd);
                for (const compartment of compartments) {
					if (value["function"] !== undefined) {
						compartmentsObjects.push(await createFunctionAxiom(value["function"], {}, null, compartment));
					}
				}
				ontologyObject = compartmentsObjects;
            } else if (key === "filter") {
                let filterResult = await getFilters(value, elemOWLGrEd);
				if (!filterResult) generateAxiom = false;
            } else if (key === "optional") {
                let tempA = axiom;
                let tempG = generateAxiom;
                axiom = "";
                generateAxiom = true;
                axiom = await concatAxiom(value, axiom);
                if (generateAxiom) {
					axiom = tempA + axiom;
				} else {
					axiom = tempA;
				}
                generateAxiom = tempG;
            } else if (key === "mandatory") {
                let count = 0;
                let tempA = axiom;
                let tempG = generateAxiom;
                axiom = "";
                generateAxiom = true;
                 axiom = await concatAxiom({ mandatoryExpressions: value["mandatoryExpressions"] }, axiom);
                if (value["filter"] !== undefined && value["filter"]["filterItem1"]["function"] === "count") {
                    let filterItem1 = count;
                    let filterItem2 = Number(await getFilterItem(value["filter"]["filterItem2"]));
                    let filterOp = value["filter"]["filterOp"];
                    generateAxiom = await compareFilterItems(filterItem1, filterItem2, filterOp) ? true : false;
                } else if (count > 0 && axiom !== "" && generateAxiom !== false) {
                    axiom = tempA + axiom;
                } else {
                    generateAxiom = false;
                }
                if (generateAxiom) generateAxiom = tempG;
            } else if ((key === "expression" || key === "mandatoryExpressions") && value["path"] !== undefined) {
                let compartments = await getCompartmentsFromPath(value["path"]);
                let tempSource = source;
                let tempG = generateAxiom;
                for (const compartment of compartments) {
                    let tempA = axiom;
                    axiom = "";
                    source = compartment;
                    generateAxiom = true;
                    delete value["path"];
                    axiom = await concatAxiom(value, axiom);
                    if (generateAxiom) {
						axiom = tempA + axiom;
					} else {
						axiom = tempA;
					}
                };
                generateAxiom = tempG;
                source = tempSource;
            } else {
				ontologyObject = await concatAxiom(value, "", ontologyObject, elemOWLGrEd);

            }
		  }
		ontologyObjects.push(ontologyObject);
        }
		ontologyObjects = ontologyObjects.filter(function (el, i, arr) {
			return arr.indexOf(el) === i;
		});
		if(ontologyObjects.length > 1) ontologyObject = ontologyObjects;
    } else {
        axiom += parseResult;
    }
    return ontologyObject;
}

async function createFunctionAxiom(value, ontologyObject, elemOWLGrEd, compartment, currentComp) {
    if (!currentComp) currentComp = source;
    let axiomPart = "";
    if (generateAxiom) {
        if (value.functionType === "getUri" || value.functionType === "getDataTypeRestrictionName" ) {
            let [name, namespace] = await getNameAndNamespace(value, elemOWLGrEd, currentComp);
            if (name) {
                ontologyObject = {"IRI": await getFullName(name, namespace)}
                // axiomPart += ;
                count++;
            } else {
                // generateAxiom = false;
            }
        } else if (value.functionType === "getAnnotationProperty") {
            let [name, namespace] = await getNameAndNamespace(value, elemOWLGrEd, currentComp);
			
			// let rangeType = await getTypeExpression(name);
			// if(rangeType){
				// ontologyObject = {"IRI": rangeType}
            // } else 
			if (name) {
                ontologyObject = {"IRI": await getFullName(name, namespace)}
                // count++;
            }
        } else if (value.functionType === "getClassExpr") {
            if (!value.pathFilter && !value.path) {
                // ontologyObject = {"IRI": await getFullName(name, namespace)}
                 let classExpr = await getClassExpression(elemOWLGrEd);
				 if (typeof classExpr === "undefined" || classExpr === null || classExpr === "") generateAxiom = false;
                 else if(typeof classExpr === "string")ontologyObject = {"IRI": await getFullName(classExpr)};
				 else {
					 ontologyObject = {"Expression": classExpr};
				 }
                 count++;
            } else if (value.path && !value.path.filter) {
               let clazz = await getElementsFromPath(value.path.path, elemOWLGrEd);
               let classExpr = await getClassExpression(clazz);
                if (typeof classExpr === "undefined" || classExpr === null || classExpr === "") generateAxiom = false;
                else if(typeof classExpr === "string")ontologyObject = {"IRI": await getFullName(classExpr)};
				 else {
					 ontologyObject = {"Expression": classExpr};
				 }
			} else if(value.path && value.path.filter){
				let clazz = await getElementsFromPath(value.path.path.path, elemOWLGrEd);
            } else if (value.pathFilter) {
                let classes = await getElementsFromPath(value.pathFilter.path);
                if (
                    value.pathFilter.filter.filterItem1.function &&
                    value.pathFilter.filter.filterItem1.function === "count"
                ) {
                    let filterItem1 = classes.length;
                    let filterItem2 = Number(await getFilterItem(value.pathFilter.filter.filterItem2));
                    let filterOp = value.pathFilter.filter.filterOp;
                    if (await compareFilterItems(filterItem1, filterItem2, filterOp)) {
                        for (const cls of classes) {
                          axiomPart += await getClassExpression(cls);
                          count++;
                        }
                    } else {
                        generateAxiom = false;
                    }
                } else {
                    // TODO: handle path case
                }
            }
        } else if (value.functionType === "getClassName") {
            if (!value.pathFilter && !value.path) {
                axiomPart += await getClassExpressionShort();
                count++;
            } else if (value.path) {
                let classes = await getElementsFromPath(value.path);
				for (const cls of classes) {
					axiomPart += await getClassExpressionShort(cls);
					count++;
				}

                if (!classes.length) generateAxiom = false;
            } else if (value.pathFilter) {
                let classes = await getElementsFromPath(value.pathFilter.path);
                if (
                    value.pathFilter.filter.filterItem1.function &&
                    value.pathFilter.filter.filterItem1.function === "count"
                ) {
                    let filterItem1 = classes.length;
                    let filterItem2 = Number(await getFilterItem(value.pathFilter.filter.filterItem2));
                    let filterOp = value.pathFilter.filter.filterOp;
                    if (await compareFilterItems(filterItem1, filterItem2, filterOp)) {
						for (const cls of classes) {
							axiomPart += await getClassExpression(cls);
							count++;
						}
                    } else {
                        generateAxiom = false;
                    }
                } else {
                    // TODO: handle path case
                }
            }
        } else if (value.functionType === "getDomainOrRange") {

          if (!value.pathFilter && !value.path) {
                let domainOrRange = await getFullName(await getDomainOrRange(elemOWLGrEd));
                ontologyObject = {"IRI": domainOrRange}
                count++;
          } else if (value.path) {
                let clazz2 = await getElementsFromPath(value.path, elemOWLGrEd);
                let clazz = await getElementsFromPath2(value.path, elemOWLGrEd);

				const active_diagram_type_id = ElementTypes.findOne({_id: elemOWLGrEd.obj.elementTypeId}).diagramTypeId;
				const elemTypeClass = ElementTypes.findOne({name:"Class", diagramTypeId:active_diagram_type_id});
				
				clazz = clazz.filter(item =>
				  item.obj?.elementTypeId === elemTypeClass._id
				);
				
				clazz = clazz[0];
				
				if(clazz !== null && typeof clazz !== "undefined"){

						let domainOrRangeName = await getDomainOrRange(clazz);
						
						if (isNamedClassReference(domainOrRangeName)) {
							let domainOrRange = await getFullName(domainOrRangeName);
							ontologyObject = {"IRI": domainOrRange}
						} else if(domainOrRangeName){
							let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(domainOrRangeName, {});
							ontologyObject = {"Expression": parsed_exp_data}
						} 
				}
                // if (!classes.length) generateAxiom = false;
          }

        } else if (value.functionType === "getObjectExpr") {
            if (!value.pathFilter && !value.path) {
                let objectName = await getObjectExpression(elemOWLGrEd);
                objectName = await getFullName(objectName);
                ontologyObject = {"IRI": objectName}
                count++;
            } else if (value.path) {
			  let clazz = await getElementsFromPath(value.path.path, elemOWLGrEd);
              let objectName = await getObjectExpression(clazz);
              objectName = await getFullName(objectName);
              ontologyObject = {"IRI": objectName}
            }
        } else if (value.functionType === "getRoleExpr") {
            axiomPart += getRoleExpression();
            count++;
        } else if (value.functionType === "getContainer") {
            axiomPart += getContainerName();
            count++;
        } else if (value.functionType === "getDataTypeRestriction") {
            // axiomPart += getDataTypeRestrictionName();
			// ontologyObject = {"IRI": await getTypeExpression(name, namespace)}
            count++;
        } else if (value.functionType === "getDataTypeExpression") {
            axiomPart += getAttributeDataTypeExpression();
            count++;
		} else if (value.functionType === "getExpression") {
			const [name, namespace] = await getNameAndNamespace(value, null, compartment, currentComp, false);

			if (name && isNamedClassReference(namespace ? `${namespace}:${name}` : name)) {
				ontologyObject = {"IRI": await getFullName(name, namespace)}
				count++;
			} else if(name && !namespace){
				let parsed_exp_data = class_expression_grammar_parser_OWLGrEd.parse(name, {});
				ontologyObject = {"Expression": parsed_exp_data}
			} else {
				generateAxiom = false;
			}
      // let a = name.replace(/\\n/g, "\n");
			// TO DO MP.parseClassExpression
		  let expr = "MP.parseClassExpression";
		   // let expr = MP.parseClassExpression(a, diagram, t, classList, datatypeList);
            // if (!expr) {
                // UnParsedExpressions[a] = a;
            // }
			// TO DO /compartType
            // if (currentComp.find("/compartType").attr("id") === "ClassName") {
                // axiomPart += expr;
                // count++;
            // } else
			// if (await getClassExpression() !== expr && expr !== null) {
                // axiomPart += expr;
                // count++;
            // } else {
                // generateAxiom = false;
            // }
   } else if (value.functionType === "getHasKeyProperties") {
       axiomPart = "TO DO getHasKeyProperties";
   } else if (value.functionType === "value") {
            if (value["path"] !== null && value["path"] !== undefined) {
				let compValue = await getValueFromPath(value["path"], elemOWLGrEd);
				if (typeof compValue!== "undefined" && compValue !== null && compValue !== "") {
					if (value["inQuotes"] === true) {
						let campValue = compValue.replace(/\\n/g, "\n").replace(/"/g, '\\"');
						axiomPart += `"${campValue}"`;
					} else {
						axiomPart += compValue;
					}
					count += 1;
				}
				ontologyObject = {"value": axiomPart};



				// let valueValue =
				// compartments.forEach(compartment => {
					// const compValue = compartment.getAttribute("value"); // assuming DOM-like API or similar
					// if (compValue !== "") {
						// if (value["inQuotes"] === "true") {
							// let campValue = compValue.replace(/\\n/g, "\n").replace(/"/g, '\\"');
							// axiomPart += `"${campValue}"`;
						// } else {
							// axiomPart += compValue;
						// }
						// count += 1;
					// }
				// });

				// if (compartments.length === 0 || axiomPart === "") {
					// generateAxiom = false;
				// }
			} else {
				const sourceValue = source.getAttribute("value"); // again, assuming a DOM-like API
				if (sourceValue !== "") {
					if (value["inQuotes"] === "true") {
						let campValue = sourceValue.replace(/\\n/g, "\n").replace(/"/g, '\\"');
						axiomPart += `"${campValue}"`;
					} else {
						axiomPart += sourceValue;
					}
					count += 1;
				} else {
					generateAxiom = false;
				}
			}

			axiomPart = "TO DO value";
        } else if (value.functionType === "getAttributeType") {
            let isObjectAttribute = await getCompartmentsFromPath(value.isObjectAttribute);
            let typeComp = await getValueFromPath(value.type, currentComp);
            axiomPart = typeComp ? MP.generateAttributeType(typeComp, diagram, t, classList, datatypeList, isObjectAttribute)[1] || "DataProperty" : "DataProperty";
        } else if (value.functionType === "getTypeExpression") {
            let isObjectAttribute = await getCompartmentsFromPath(value.isObjectAttribute);
            // core.split_compart_value(currentComp, true);
            let typeComp = await getValueFromPath(value.type, currentComp);
            let typeExpr = MP.generateAttributeType(currentComp.attr("value"), diagram, t, classList, datatypeList, isObjectAttribute)[0] || "";
            if (!typeExpr) generateAxiom = false;
            else count++;
            axiomPart += typeExpr;
        } else if (value.functionType === "getMultiplicity") {
            axiomPart += await getMultiplicity(value);
            count++;
        }
    }
    return ontologyObject; 
}

async function getNameAndNamespace(nameNamespaceTable, elemOWLGrEd, compartment, currentComp, splitPrefix = true) {
    if (!currentComp) currentComp = source;
    let name = null, namespace = null;

    if (nameNamespaceTable.name) {
        if (nameNamespaceTable.name.path) {
            name = await getValueFromPath(nameNamespaceTable.name.path, elemOWLGrEd, compartment, currentComp);
        } else if (nameNamespaceTable.name.string) {
            name = nameNamespaceTable.name.string;
        } else if (nameNamespaceTable.name.value) {
            //name = currentComp.attr("value");
            name = 'TO DO currentComp.attr("value")';
        } else if (nameNamespaceTable.name.function) {
            name = await createFunctionAxiom(nameNamespaceTable.name.function);
        }
    }

    if (splitPrefix && typeof name === "string" && !isAbsoluteExportName(name) && !name.startsWith("_:")) {
      const colon = name.indexOf(":");
      if (colon >= 0) {
        namespace = name.slice(0, colon);
        name = name.slice(colon + 1);
      }
    }

    if (nameNamespaceTable.namespace) {
        if (nameNamespaceTable.namespace.path) {
            namespace = await getValueFromPath(nameNamespaceTable.namespace.path, elemOWLGrEd, currentComp);
        }
    }
	// return ["name", "namespace"];
    return [name, namespace];
}

function isAbsoluteExportName(name) {
    return /^<[^>]+>$/.test(name) || /^(?:[a-z][a-z0-9+.-]*:\/\/|urn:|file:|mailto:|tag:|did:)/i.test(name);
}

function isNamedClassReference(name) {
    if (typeof name !== "string" || !name) return false;
    if (isAbsoluteExportName(name)) return !/\s/.test(name);
    if (/^[\p{L}\p{N}\p{M}_.:-]+$/u.test(name)) return true;
    const separator = name.indexOf(":");
    if (separator < 0) return false;
    const prefix = name.slice(0, separator);
    const local = name.slice(separator + 1);
    return (prefix === "" || Object.hasOwn(namespaceTable, prefix)) && /^[^\s<>{}"]+$/u.test(local);
}

async function getFullName(name, namespace) {
    if (isAbsoluteExportName(name)) return name.startsWith("<") ? name.slice(1, -1) : name;
    if (name.startsWith("_:")) return name;
    const colon = name.indexOf(":");
    if (colon >= 0 && !namespace) {
        namespace = name.slice(0, colon);
        name = name.slice(colon + 1);
    }
	if ((name === "Thing" || name === "Nothing") &&
		(namespace === undefined ||
		 namespace === null ||
		 namespace === "" ||
		 namespace === "owl")) {
	  return "http://www.w3.org/2002/07/owl#" + name;
	}

    if (namespace && namespace !== "") {
        if(typeof namespaceTable[namespace] !== "undefined"){
          return namespaceTable[namespace] + name;
        }
        // TO DO ns_uri_table
        // if (ns_uri_table[namespace]) {
        //     return "<" + ns_uri_table[namespace] + name + ">";
        // }
        // if (namespace.startsWith("http") || namespace.startsWith("www")) {
            // return namespace + "#" + name ;
        // }
        return await getCurrentUri() + name ;
    } else {
        return await getCurrentUri() + name ;
    }
}

async function getAnnotationPropertyName(name, namespace) {
    if (!name) return null;
    if (isAbsoluteExportName(name)) return getFullName(name, namespace);
    if (name.includes(":")) {
        const separator = name.indexOf(":");
        const prefix = name.slice(0, separator);
        const knownNamespace = namespaceTable[prefix] || functionalBuiltInPrefixes[prefix];
        return knownNamespace ? knownNamespace + name.slice(separator + 1) : getFullName(name, namespace);
    }
    let ns_uri_table_annot = [];
	ns_uri_table_annot["backwardcompatiblewith"] = "owl:backwardCompatibleWith"
	ns_uri_table_annot["deprecated"] = "owl:deprecated"
	ns_uri_table_annot["comment"] = "rdfs:comment"
	ns_uri_table_annot["incompatiblewith"] = "owl:incompatibleWith"
	ns_uri_table_annot["isdefinedby"] = "rdfs:isDefinedBy"
	ns_uri_table_annot["label"] = "rdfs:label"
	ns_uri_table_annot["Label"] = "rdfs:label"
	ns_uri_table_annot["priorversion"] = "owl:priorVersion"
	ns_uri_table_annot["seealso"] = "rdfs:seeAlso"
	ns_uri_table_annot["versioninfo"] = "owl:versionInfo"
	ns_uri_table_annot["date"] = "<http://purl.org/dc/elements/1.1/date>"

	// get annotation properties
	// for k, v in pairs(getAnnotationPropertyNS(diagram, ns_uri_table)) do
		// ns_uri_table_annot[string.lower(k)] = v
	// end
   if (namespace && namespace !== "") {
		// TO DO ns_uri_table
        // if (ns_uri_table[namespace]) {
            // return "<" + ns_uri_table[namespace] + name + ">";
        // }
        if (namespace.startsWith("http") || namespace.startsWith("www")) {
            return "<" + namespace + "#" + name + ">";
        }
        return "<" + await getCurrentUri() + name + ">";
    } else {
		// TO DO ns_uri_table_annot
        if (ns_uri_table_annot[name.toLowerCase()]) {
            return ns_uri_table_annot[name.toLowerCase()];
        }
        return  await getCurrentUri() + name ;
    }
}

async function getCurrentUri(pathTable, currentComp){
  return namespaceTable[":"] || "http://owlgred.lumii.lv/web/2026#"
}

async function getEquivalentClassRows(elem) {
  const rows = await elem.getMultiCompartmentSubCompartmentValues("EquivalentClasses");
  return rows.sort((a, b) => (a.fulltext?.index ?? 0) - (b.fulltext?.index ?? 0))
    .map(row => row.EquivalentClass?.trim()).filter(Boolean);
}

async function getClassReference(elem) {
  if (!elem) return;
  const name = (await elem.getCompartmentValue("Name"))?.trim();
  if (name) return name;
  return (await getEquivalentClassRows(elem))[0];
}

async function classAxiomOperand(text) {
  if (!text) return;
  return isNamedClassReference(text) ? {IRI: await getFullName(text)} :
    {Expression: class_expression_grammar_parser_OWLGrEd.parse(text, {})};
}

function isClassOperand(operand) {
  return Boolean(operand?.IRI || operand?.Expression || operand?.type);
}

async function getClassExpression(elem) {
  const text = await getClassReference(elem);
  if (!text || isNamedClassReference(text)) return text;
  return class_expression_grammar_parser_OWLGrEd.parse(text, {});
}

async function getClassExpressionShort(elem) {
    // if (!elem) elem = utilities.getElementFromCompartment(source);

    // if (elem.find("/elemType").attr("id") === "Class") {
        // let name = elem.find("/compartment/subCompartment:has(/compartType[id='Name'])").attr("value");

        // if (name && name !== "") {
            // let namespace = elem.find("/compartment/subCompartment:has(/compartType[id='Namespace'])").attr("value");
            // return name;
        // }
    // }
	return "TO DO getClassExpressionShort";
    generateAxiom = false;
    return "";
}

async function getDomainOrRange(elem) {
  return getClassReference(elem);
}

// async function getMultiplicity(value){
	// console.log("TO DO getMultiplicity")
	// return -1
// }

function getMultiplicity(str) {
  str = str.toString().trim();

  // Case 1: unlimited (*)
  if (str === "*") {
    return { type: "unbounded" };
  }

  // Case 2: exact number (no "..")
  if (!str.includes("..")) {
    const num = parseInt(str, 10);
    if (isNaN(num)) throw new Error("Invalid cardinality: " + str);
    return { type: "exact", value: num };
  }

  // Case 3: has ".."
  const [minStr, maxStr] = str.split("..").map(s => s.trim());

  const min = minStr === "*" ? null : parseInt(minStr, 10);
  const max = maxStr === "*" ? null : parseInt(maxStr, 10);

  if (isNaN(min) && min !== null) throw new Error("Invalid min cardinality: " + minStr);
  if (isNaN(max) && max !== null) throw new Error("Invalid max cardinality: " + maxStr);

  // Patterns
  if (min === 0 && max !== null) {
    return { type: "max", value: max };
  }
  if (max === null && min !== null) {
    return { type: "min", value: min };
  }
  if (min !== null && max !== null) {
    return { type: "range", min, max };
  }

  // Edge case: "..*" only
  return { type: "unboundedRange" };
}

async function getValueFromPath(pathTable, elemOWLGrEd, compartment, currentComp) {
  let object = currentComp || source;
  // const elemOWLGrEd = await Create_OWLGrEd_Element(object);

  let returnValue = null;
  for (const v of pathTable) {
    if (v === "..") {
      // object = object.find("/parentCompartment, /element");
    } else {
	  if(elemOWLGrEd !== null) returnValue = await elemOWLGrEd.getCompartmentValue(v);
	  else {
		  returnValue = compartment[v];
	  }
      // object = object
        // .find("/compartment, /subCompartment")
        // .filter(com => com.find("/compartType").attr("id") === v);
    }
  }
  return returnValue;
}


async function getElementsFromPath(pathTable, elemOWLGrEd){
  let elementFromPath;
  for (const v of pathTable) {
	if(v === "start") {
		if(elemOWLGrEd.obj.type === "Line") {
			elementFromPath = await elemOWLGrEd.getStartElement();
			elemOWLGrEd = elementFromPath;
		}else {
			elementFromPath = await elemOWLGrEd.getStartLinks();
			
			if(elementFromPath.length>0){
				elemOWLGrEd = elementFromPath[0]["link"];
				elementFromPath = elemOWLGrEd;
			} else return null;
		}
	} else if(v === "end") {
		if(elemOWLGrEd.obj.type === "Line") {
			elementFromPath = await elemOWLGrEd.getEndElement();
			elemOWLGrEd = elementFromPath;
		}else {
			elementFromPath = await elemOWLGrEd.getEndLinks();
			
			if(elementFromPath.length>0){
				elemOWLGrEd = elementFromPath[0]["link"];
				elementFromPath = elemOWLGrEd;
			}else return null;
		}
	} else {
		elementFromPath = null;
	}

  }
  return elementFromPath
}

// Helper: dedupe by a stable id if available (obj.id → id → fallback to object ref)
function dedupe(elements) {
  const seen = new Set();
  const out = [];
  for (const e of elements) {
    if (!e) continue;
    const key = e?.obj?.id ?? e?.id ?? e; // best-effort
    if (!seen.has(key)) {
      seen.add(key);
      out.push(e);
    }
  }
  return out;
}

// Helper: normalize start/end "Links" result to an array of elements (link targets)
function normalizeLinks(links) {
  if (!links) return [];
  // Links can be array of objects with { link: <elem> } or already elements
  const arr = Array.isArray(links) ? links : [links];
  return arr
    .map(x => (x && typeof x === "object" && "link" in x ? x.link : x))
    .filter(Boolean);
}

/**
 * Walk a path like ["start","end","start", ...] through the model,
 * exploring all branches. Returns ALL elements reached at the end.
 *
 * @param {string[]} pathTable - each step is "start" or anything else ("end")
 * @param {*} elemOWLGrEd - starting element (node or line)
 * @returns {Promise<array>} - array of reached elements (deduped)
 */
async function getElementsFromPath2(pathTable, elemOWLGrEd) {
  // frontier starts with the initial element
  let frontier = [elemOWLGrEd];

  for (const step of pathTable) {
    const next = [];

    // Expand each element in the current frontier
    for (const el of frontier) {
      const isLine = el?.obj?.type === "Line";

      if (step === "start") {
        if (isLine) {
          // single element
          const startEl = await el.getStartElement();
          if (startEl) next.push(startEl);
        } else {
          // possibly many links
          const links = await el.getStartLinks();
          next.push(...normalizeLinks(links));
        }
      } else { // treat anything not "start" as "end"
        if (isLine) {
          const endEl = await el.getEndElement();
          if (endEl) next.push(endEl);
        } else {
          const links = await el.getEndLinks();
          next.push(...normalizeLinks(links));
        }
      }
    }

    // Prepare next layer (dedup to avoid explosions / cycles)
    frontier = dedupe(next);

    // Early exit if nothing more to traverse
    if (frontier.length === 0) break;
  }

  // Return ALL elements reached after the last step
  return dedupe(frontier);
}

async function qualifierTypeIri(type, ontology) {
  if (/^<[^>]+>$/.test(type)) return type.slice(1, -1);
  if (/^(https?:\/\/|urn:)/.test(type)) return type;
  if (type.includes(":") || Object.hasOwn(ontology.Class, type)) return getFullName(type);
  const expression = await getTypeExpression(type, ontology);
  return typeof expression === "string" ? expression : getFullName(type);
}

async function qualifierValueFields(type, value, ontology, rdf12) {
  if (type === "IRI") return {IRI: /^<[^>]+>$/.test(value) ? value.slice(1, -1) :
    /^(https?:\/\/|urn:)/.test(value) ? value : await getFullName(value)};
  if (type?.startsWith("@")) return {language: type.slice(1)};
  return {type: rdf12 && type ? await qualifierTypeIri(type, ontology) : await getTypeExpression(type, ontology)};
}

async function getTypeExpression(dataType, ontology) {

  const builtInDatatypePrefixes = {
	  Literal: "http://www.w3.org/2000/01/rdf-schema#",
	  NCName: "http://www.w3.org/2001/XMLSchema#",
	  NMTOKEN: "http://www.w3.org/2001/XMLSchema#",
	  Name: "http://www.w3.org/2001/XMLSchema#",
	  PlainLiteral: "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
	  XMLLiteral: "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
	  anyURI: "http://www.w3.org/2001/XMLSchema#",
	  base64Binary: "http://www.w3.org/2001/XMLSchema#",
	  boolean: "http://www.w3.org/2001/XMLSchema#",
	  byte: "http://www.w3.org/2001/XMLSchema#",
	  dateTime: "http://www.w3.org/2001/XMLSchema#",
	  dateTimeStamp: "http://www.w3.org/2001/XMLSchema#",
	  decimal: "http://www.w3.org/2001/XMLSchema#",
	  double: "http://www.w3.org/2001/XMLSchema#",
	  float: "http://www.w3.org/2001/XMLSchema#",
	  hexBinary: "http://www.w3.org/2001/XMLSchema#",
	  int: "http://www.w3.org/2001/XMLSchema#",
	  integer: "http://www.w3.org/2001/XMLSchema#",
	  language: "http://www.w3.org/2001/XMLSchema#",
	  long: "http://www.w3.org/2001/XMLSchema#",
	  negativeInteger: "http://www.w3.org/2001/XMLSchema#",
	  nonNegativeInteger: "http://www.w3.org/2001/XMLSchema#",
	  nonPositiveInteger: "http://www.w3.org/2001/XMLSchema#",
	  normalizedString: "http://www.w3.org/2001/XMLSchema#",
	  positiveInteger: "http://www.w3.org/2001/XMLSchema#",
	  rational: "http://www.w3.org/2002/07/owl#",
	  real: "http://www.w3.org/2002/07/owl#",
	  short: "http://www.w3.org/2001/XMLSchema#",
	  string: "http://www.w3.org/2001/XMLSchema#",
	  token: "http://www.w3.org/2001/XMLSchema#",
	  unsignedByte: "http://www.w3.org/2001/XMLSchema#",
	  unsignedInt: "http://www.w3.org/2001/XMLSchema#",
	  unsignedLong: "http://www.w3.org/2001/XMLSchema#",
	  unsignedShort: "http://www.w3.org/2001/XMLSchema#",
	  date: "http://www.w3.org/2001/XMLSchema#",
	  time: "http://www.w3.org/2001/XMLSchema#"
	};


  if (!dataType) return null;

  // Case-insensitive lookup
  const foundKey = Object.keys(builtInDatatypePrefixes)
    .find(k => k.toLowerCase() === dataType.toLowerCase());

  if (foundKey) {
	return builtInDatatypePrefixes[foundKey] + foundKey;
  } else if (ontology?.DataType && Object.hasOwn(ontology.DataType, dataType)) {
    return getFullName(dataType);
  } else {
	 let parsed_exp_data = data_range_grammar_parser_OWLGrEd.parse(dataType, {});
	 return parsed_exp_data;
  }

  return null; // or just return dataType if you prefer
}

function removeDuplicatesById(elements) {
  const seen = new Set();
  const unique = [];

  for (const el of elements) {
    const id = el?.obj?._id;
    if (!id) continue; // skip if invalid object

    if (!seen.has(id)) {
      seen.add(id);
      unique.push(el);
    }
  }

  return unique;
}

export { defaultDiagramExportFormat, diagramExportFormatGroups, diagramExportFormats, diagramExportFileStem, exportDiagram };
