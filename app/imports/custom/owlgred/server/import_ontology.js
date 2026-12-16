import { Random } from 'meteor/random';
import { DiagramTypes, ElementTypes, CompartmentTypes, Versions, Diagrams, Elements, Compartments, DiagramLogs } from '/imports/db/platform/collections'
import { isBuiltInDatatype } from './builtInDatatypes_OWLGrEd.js';
import './readImportAxiomInventory_OWLGrEd.js';

Meteor.methods({
	importOntologyOWLGrEd: async function(list, ontology, ontologyName, importSettings) {

		var user_id = Meteor.userId();

        const version = await Versions.findOneAsync({_id: list.versionId, projectId: list.projectId});
        if (!version?.toolId || !version.toolVersionId) {
            throw new Meteor.Error('owlgred-import-missing-tool-version',
                'The selected project version has no tool configuration.');
        }

        // Match the tool version used by the diagram editor's publications.
        const diagram_type = await DiagramTypes.findOneAsync({
            name: 'Seed',
            toolId: version.toolId,
            versionId: version.toolVersionId
        });
        if (!diagram_type) {
            throw new Meteor.Error('owlgred-import-missing-diagram-type',
                'The selected project version has no OWLGrEd Seed diagram type.');
        }

		// Keep the import source for provenance and synchronization before rendering
		// mutates the ontology. Exports read the active diagram.
		if (!ontology || typeof ontology !== 'object' || Array.isArray(ontology)) {
			throw new Error('OWLGrEd import needs a structured ontology DTO');
		}
		const importSourceJSON = JSON.stringify(ontology);
		if (typeof importSourceJSON !== 'string') {
			throw new Error('OWLGrEd could not serialize the ontology import source');
		}
		// Mongo has a 16 MiB BSON-document limit. Reject too-large snapshots before
		// creating ANY diagram, instead of silently dropping axioms or leaving a
		// partly-created diagram. Keep substantial headroom for diagram metadata.
		let importSourceBytes = 0;
		for (const ch of importSourceJSON) {
			const cp = ch.codePointAt(0);
			importSourceBytes += cp <= 0x7f ? 1 : cp <= 0x7ff ? 2 : cp <= 0xffff ? 3 : 4;
			if (importSourceBytes > 8 * 1024 * 1024) {
				throw new Error('OWLGrEd source DTO exceeds safe per-diagram snapshot limit; import rejected before writes');
			}
		}
		const originalImportDTO = JSON.parse(importSourceJSON);
        const inventoryDisabled = importSettings?.keepUnsupportedAxioms === false &&
            importSettings?.keepUnvisualizedAxioms !== true;
        const inventory = inventoryDisabled ? undefined : originalImportDTO.importAxiomInventory;
        delete originalImportDTO.importAxiomInventory;

        // v0.12: refuse structurally invalid DTOs before any database insert.
        const isRecordV12 = v => v !== null && typeof v === 'object' && !Array.isArray(v);
        if (!isRecordV12(ontology.prefixes) ||
            !Object.values(ontology.prefixes).every(v => typeof v === 'string') ||
            !isRecordV12(ontology.ontology) ||
            !(isRecordV12(ontology.ontology.annotations) || Array.isArray(ontology.ontology.annotations))) {
            throw new Error('OWLGrEd import requires prefixes and ontology.annotations records');
        }

		let ontologyPrefixes = ontology.prefixes;

		let diagram_object = {name: ontologyName,
				owlGrEdImportSource: {
					schemaVersion: 1,
					format: 'owlgred-ontology-import-dto',
					serializedUtf8Bytes: importSourceBytes,
					source: originalImportDTO,
                    ...(inventory ? {axiomInventory: inventory} : {}),
                    ...(inventoryDisabled ? {axiomInventoryDisabled: true} : {})
				},
								diagramTypeId: diagram_type._id,
								style: diagram_type.style,
								createdAt: new Date(),
								createdBy: user_id,
								editorType: "ajooEditor",
								imageUrl: "https://placehold.co/770x347",
								parentDiagrams: [],
								allowedGroups: [],
								editing: {},
								seenCount: 0,
								projectId: list.projectId,
								versionId: list.versionId,
								isLayoutComputationNeededOnLoad: 1
                                // description: "add dascription"
							};

        // Stage the graph under a fresh ID. The project list and diagram
        // publications cannot open the diagram until its document exists.
        const new_diagram_id = Random.id();
        try {
		// v0.14: RDF IRIs are NOT globally unique graphical element identifiers.
		// Keep independent entity-kind lookup spaces. A property definition and
		// any number of assertions may share the same property IRI.
		// Anonymous helper elements are still referenced by their actual DB IDs.
        const axiomRecords = ontology.graphicalAxiomAnnotations ?? [];
        const symmetricAxioms = new Set(['EquivalentClasses','DisjointClasses','SameIndividual','DifferentIndividuals']);
        const operandKey = (type, operands) => JSON.stringify(symmetricAxioms.has(type) ? [...operands].sort() : operands);
        const rowsFor = (type, operands, property) => {
            const matching = axiomRecords.filter(record => record.type === type && record.property === property);
            const exact = matching.filter(record => operandKey(type,record.operands) === operandKey(type,operands));
            if (exact.length || operands.length < 3 || !['EquivalentClasses','SameIndividual'].includes(type))
                return exact.flatMap(record => record.rows);
            // The OWL RDF mapping writes these n-ary axioms as a chain.
            // Use a group compartment only when every member is connected
            // by edges carrying the same annotations.
            const signatures = new Map();
            for (const record of matching) {
                if (record.operands.length !== 2 || !record.operands.every(member => operands.includes(member))) continue;
                const signature = JSON.stringify(record.rows.map(row=>JSON.stringify(row)).sort());
                if (!signatures.has(signature)) signatures.set(signature,{rows:record.rows, edges:[]});
                signatures.get(signature).edges.push(record.operands);
            }
            for (const {rows,edges} of signatures.values()) {
                const reached = new Set([operands[0]]);
                let previous;
                do {
                    previous = reached.size;
                    for (const [left,right] of edges) {
                        if (reached.has(left) || reached.has(right)) {
                            reached.add(left);
                            reached.add(right);
                        }
                    }
                } while (reached.size > previous);
                if (reached.size === operands.length) return rows;
            }
            return [];
        };
        const writeAxiomAnnotations = async (id, elementType, type, operands, property) => {
            const rows = rowsFor(type,operands,property);
            const compartments = {diagram_id:new_diagram_id, diagram_type_id:diagram_type._id,
                projectId:list.projectId, versionId:list.versionId, element_id:id, element_type_id:elementType._id};
            const seen = new Set();
            for (const row of rows) {
                const signature = JSON.stringify(row);
                if (seen.has(signature)) continue;
                seen.add(signature);
                await addCompartmentSubCompartments2(compartments,'Annotation',row);
            }
        };
        const preserveAnnotatedPairs = (type, groups) => {
            const existing = new Set(groups.map(members=>operandKey(type,members)));
            return [...groups,...axiomRecords.flatMap(record=>{
                if (record.type !== type || record.operands.length !== 2) return [];
                const key = operandKey(type,record.operands);
                if (existing.has(key) || !groups.some(group=>group.length > 2 &&
                    record.operands.every(member=>group.includes(member)))) return [];
                const represented = groups.some(group=>group.length > 2 &&
                    record.operands.every(member=>group.includes(member)) &&
                    record.rows.every(row=>rowsFor(type,group).some(value=>JSON.stringify(value)===JSON.stringify(row))));
                if (represented) return [];
                existing.add(key);
                return [record.operands];
            })];
        };
		let element_map = Object.create(null);
		const classElementIdsV14 = Object.create(null);
		const individualElementIdsV14 = Object.create(null);
		const objectPropertyElementIdsV14 = Object.create(null);
        const objectPropertyBoxIds = Object.create(null);
		const dataPropertyElementIdsV14 = Object.create(null);

		//Namespaces
		let elemType = await ElementTypes.findOneAsync({name: "Namespaces", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No Namespaces type");
		}

		let namespaceStyle = elemType["styles"][0];
		let namespaceElem = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, namespaceStyle, false)

		let new_box_id = await Elements.insertAsync(namespaceElem);

		let listForCompartment = {
			diagram_id: new_diagram_id,
			diagram_type_id: diagram_type._id,
			projectId: list.projectId,
			versionId: list.versionId,
			element_id: new_box_id,
			element_type_id: elemType._id
		}

		let prefixes = ontology.prefixes;

		for (const iri in prefixes) {
			if(iri === "") {
				await add_one_compartment(listForCompartment, "Dafault Namespace", prefixes[iri], "Default: <"+ prefixes[iri] + ">");
			}
			else {
				await addCompartmentSubCompartments2(listForCompartment, "Namespaces declarations",[
				{name:"Prefix",value:iri},
				{name:"Namespace",value:prefixes[iri]}
				])
			}
		}
		//Annotation 
		elemType = await ElementTypes.findOneAsync({name: "Annotation", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No Class type");
		}
		for (const key of Object.keys(ontology.ontology.annotations)) {
			const item = ontology.ontology.annotations[key];

			// Distinct annotation records are not looked up as element endpoints.
			// Do not suppress one because another OWL entity has the same IRI.
			let elemStyle = elemType["styles"][0];
			let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

			let new_box_id = await Elements.insertAsync(object);

			let listForCompartment = {
				diagram_id: new_diagram_id,
				diagram_type_id: diagram_type._id,
				projectId: list.projectId,
				versionId: list.versionId,
				element_id: new_box_id,
				element_type_id: elemType._id
			}
			//Type
			await add_one_compartment(listForCompartment, "AnnotationType", item[0].value, "<<"+item[0].value+">>");
			//Value
			await add_one_compartment(listForCompartment, "Value", item[1].value, 'Value: "'+item[1].value + '"');
			// Language
			if(item[2].value !== "")await add_one_compartment(listForCompartment, "Language", item[2].value, 'Language: '+item[2].value);
		}

		// Class
		elemType = await ElementTypes.findOneAsync({name: "Class", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No Class type");
		}

        const classifierViews = ontology.classifierViews ?? [];
        const {classes: classifierClasses, datatypes: classifierDatatypes} = projectClassifierViews(ontology, classifierViews, importSettings);
        if (classifierViews.length) {
            const classifierType = await ElementTypes.findOneAsync({name: 'Classifier', diagramTypeId: diagram_type._id});
            if (!classifierType) throw new Error('No Classifier type');
            const labels = {
                'Datatype enumeration (DataOneOf)': '<<Datatype classifier>>',
                'Individual enumeration': '<<Classifier>>',
                'SKOS vocabulary': '<<SKOS vocabulary>>',
                'Individual enumeration + SKOS': '<<Classifier vocabulary>>'
            };
            for (const view of classifierViews) {
                const box = await Create_New_OWLGrEd_Element(list, classifierType, diagram_type,
                    new_diagram_id, classifierType.styles[0], false);
                const id = await Elements.insertAsync(box);
                element_map[id] = id;
                const compartments = {diagram_id: new_diagram_id, diagram_type_id: diagram_type._id,
                    projectId: list.projectId, versionId: list.versionId, element_id: id,
                    element_type_id: classifierType._id};
                const displayName = iriToPrefixed(view.iri, ontologyPrefixes);
                await add_one_compartment(compartments, 'Name', displayName, displayName);
                await add_one_compartment(compartments, 'Label', labels[view.mode], labels[view.mode]);
                await add_one_compartment(compartments, 'ExportMode', view.mode, view.mode);
                await setHorizontalLine(compartments, 'HorizontalLine1');
                for (const value of view.values) {
                    const name = classifierDatatypes.has(view.iri) ? value : iriToPrefixed(value, ontologyPrefixes);
                    await addCompartmentSubCompartments2(compartments, 'Values', [{name: 'Name', value: name}]);
                }
                await setHorizontalLine(compartments, 'HorizontalLine2');
                if (classifierClasses.has(view.iri)) {
                    await add_one_compartment(compartments, 'ClosedClassifier', 'true', '{closed}');
                    await add_one_compartment(compartments, 'DifferentIndividuals', String(view.different),
                        view.different ? '{different}' : '');
                }
            }
        }
        const showClassAnnotations = (importSettings?.showClassAnnotations ?? true) === true;
        for (const [key, item] of Object.entries(ontology.classes)) {
            if (classifierClasses.has(key)) continue;

			if (classElementIdsV14[key]) {
				throw new Error('Duplicate Class IRI during import: ' + key);
			}

            let elemStyle = elemType["styles"][0];
			let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

			let new_box_id = await Elements.insertAsync(object);
			classElementIdsV14[key] = new_box_id;

			let listForCompartment = {
				diagram_id: new_diagram_id,
				diagram_type_id: diagram_type._id,
				projectId: list.projectId,
				versionId: list.versionId,
				element_id: new_box_id,
				element_type_id: elemType._id
			}

			//Name
			await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
			// await add_one_compartment(listForCompartment, "HorizontalLine1", " ", " ")
			await setHorizontalLine(listForCompartment, "HorizontalLine1")

			//Comment
			if (showClassAnnotations && item.comment) await add_one_compartment(listForCompartment, "Comment", item.comment, item.comment)

			// Every RDF label is an independent lexical/language pair. A single
			// display label is only a fallback if no structured labels[] are present.
			const classLabelLiterals = !showClassAnnotations ? [] : (Array.isArray(item.labels) && item.labels.length)
				? item.labels.map(l => ({value: String(l.v ?? l.value ?? ''), lang: String(l.lang ?? '')}))
				: (item.label ? [{value: String(item.label), lang: ''}] : []);
			//Annotations
			if (showClassAnnotations && (importSettings?.showClassAnnotationsType_graph ?? true) === true) {
			  let elemTypeAn = await ElementTypes.findOneAsync({name: "Annotation", diagramTypeId: diagram_type._id});
			  if (!elemTypeAn) {
					throw new Error("No Class type");
			  }
			  let elemStyleAn = elemTypeAn["styles"][0];
			  
			  let elemTypeAnC = await ElementTypes.findOneAsync({name: "Connector", diagramTypeId: diagram_type._id});
				if (!elemTypeAnC) {
					throw new Error("No Class type");
				}
			  let elemStyleAnC = elemTypeAnC["styles"][0];
			  let line_layoutSettings = ( elemStyleAnC.layoutSettings !== undefined) ?  elemStyleAnC.layoutSettings : {};
			  
			  // All literal labels are drawn as Annotation boxes connected to this class.
			  for(const labelLiteral of classLabelLiterals) {
				let object = await Create_New_OWLGrEd_Element(list, elemTypeAn, diagram_type, new_diagram_id, elemStyleAn, false);
				let new_box_id_An = await Elements.insertAsync(object);
				element_map[new_box_id_An] = new_box_id_An;
				let listForCompartmentAn = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_box_id_An,
					element_type_id: elemTypeAn._id
				};
				await add_one_compartment(listForCompartmentAn, 'AnnotationType', 'label', '<<label>>');
				await add_one_compartment(listForCompartmentAn, 'Value', labelLiteral.value, 'Value: "' + labelLiteral.value + '"');
				if (labelLiteral.lang) await add_one_compartment(listForCompartmentAn, 'Language', labelLiteral.lang, 'Language: ' + labelLiteral.lang);
				let objectC = await Create_New_OWLGrEd_Element(list, elemTypeAnC, diagram_type, new_diagram_id, elemStyleAnC, true, new_box_id_An, new_box_id, line_layoutSettings);
				let new_line_id_An = await Elements.insertAsync(objectC);
				element_map[new_line_id_An] = new_line_id_An;
			  }

			  for (const itemAn of item.annotations ?? []) {
				if (itemAn?.[0] && itemAn[1]) {
					let object = await Create_New_OWLGrEd_Element(list, elemTypeAn, diagram_type, new_diagram_id, elemStyleAn, false)

					let new_box_id_An = await Elements.insertAsync(object);
					element_map[new_box_id_An] = new_box_id_An;

					let listForCompartmentAn = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_box_id_An,
						element_type_id: elemTypeAn._id
					}
					
					//Type
					await add_one_compartment(listForCompartmentAn, "AnnotationType", itemAn[0].value, "<<"+itemAn[0].value+">>");
					//Value
					await add_one_compartment(listForCompartmentAn, "Value", itemAn[1].value, 'Value: "'+itemAn[1].value + '"');
					// Language
					if (itemAn[2]?.value) await add_one_compartment(listForCompartmentAn, "Language", itemAn[2].value, 'Language: '+itemAn[2].value);
					
					
				    let objectC = await Create_New_OWLGrEd_Element(list, elemTypeAnC, diagram_type, new_diagram_id, elemStyleAnC, true, new_box_id_An, new_box_id, line_layoutSettings);

				    let new_line_id_An = await Elements.insertAsync(objectC);
				    element_map[new_line_id_An] = new_line_id_An;
				}
			  }
			} else if (showClassAnnotations) {
			    // Label literals in text compartments, with each original language.
				for(const labelLiteral of classLabelLiterals) {
					await addCompartmentSubCompartments2(listForCompartment, 'Annotation', [
						{name: 'AnnotationType', value: 'label'},
						{name: 'Value', value: labelLiteral.value},
						{name: 'Language', value: labelLiteral.lang}
					]);
				}
			  for (const annotation of item.annotations ?? []) {
				if (annotation?.[0] && annotation[1]) {
				  await addCompartmentSubCompartments2(listForCompartment, "Annotation", annotation);
				}
			  }
			}

			// Qualified attributes have their own property boxes.
			const attributeRows = item.dataProperties.filter(Array.isArray);
			for (const row of attributeRows) {
				await addCompartmentSubCompartments2(listForCompartment, "Attributes", row);
			}
			if (attributeRows.length) {
				await setHorizontalLine(listForCompartment, "HorizontalLine6");
			}

			//superClasses
			for(let i = 0; i < item.superClasses.length; i++){
			   await addCompartmentSubCompartments2(listForCompartment, "SuperClasses", item.superClasses[i])
			}
			if(item.superClasses.length>0){
				await setHorizontalLine(listForCompartment, "HorizontalLine3")
			}

			// DisjointClasses
			for(let i = 0; i < item.disjointWith.length; i++){
				if(typeof item.disjointWith[i] !== "string")await addCompartmentSubCompartments2(listForCompartment, "DisjointClasses", item.disjointWith[i])
			}

			if(item.disjointWith.length>0){
				await setHorizontalLine(listForCompartment, "HorizontalLine4")
			}

			// EquivalentClasses
			for(let i = 0; i < item.equivalentClasses.length; i++){
			   if(typeof item.equivalentClasses[i] !== "string")await addCompartmentSubCompartments2(listForCompartment, "EquivalentClasses", item.equivalentClasses[i])
			}

			if(item.equivalentClasses.length>0){
				await setHorizontalLine(listForCompartment, "HorizontalLine2")
			}

			// Keys
			for(let i = 0; i < item.keys.length; i++){
			   await addCompartmentSubCompartments2(listForCompartment, "Keys", item.keys[i])
			}

			if(item.keys.length>0){
				await setHorizontalLine(listForCompartment, "HorizontalLine5")
			}
			
			// Individuals
			if(item.individuals){
			  let individualCount = importSettings?.individualCountInList || 100000;
			  for(let i = 0; i < item.individuals.length; i++){
				  
				let line =
						i < individualCount
						? item.individuals[i][0].input
						: "";
					
				await addCompartmentSubCompartments2(listForCompartment, "Individuals", [
							{
								name: "Individual",
								input: line,
								value: item.individuals[i][0].value
							}
						]);  
				  
				  
			    // await addCompartmentSubCompartments2(listForCompartment, "Individuals", item.individuals[i])
			  }
			}
		  }

		//Super Classes as boxes
		let superClasses = ontology.superClasses;
		for (const iri in superClasses) {
			let subClasses = superClasses[iri];
			if(subClasses.length > 1){
			  if((importSettings?.showSubclassesGraphicsType_forks ?? true) === true){
				// HorizontalFork
				  elemType = await ElementTypes.findOneAsync({name: "HorizontalFork", diagramTypeId: diagram_type._id});
				  if (!elemType) {
						throw new Error("No HorizontalFork type");
				  }

				  let elemStyle = elemType["styles"][0];
				  let horizontalFork = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

				  let horizontalFork_box_id = await Elements.insertAsync(horizontalFork);
				  element_map[horizontalFork_box_id] = horizontalFork_box_id;
				  
				  

				  // GeneralizationToFork
				  elemType = await ElementTypes.findOneAsync({name: "GeneralizationToFork", diagramTypeId: diagram_type._id});
				  if (!elemType) {
						throw new Error("No GeneralizationToFork type");
				  }

				  elemStyle = elemType["styles"][0];
				  let line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};
				  if(classElementIdsV14[iri]){
					  let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, element_map[horizontalFork_box_id], classElementIdsV14[iri], line_layoutSettings);

					  let generalizationToFork_box_id = await Elements.insertAsync(object);
					  element_map[generalizationToFork_box_id] = generalizationToFork_box_id;
					  
					  
					  if(importSettings?.showDisjointClassesMarkAtForks === true){
						let res = containsSameArrayAndRemove(subClasses, ontology.allDisjointClasses);
						if(res.found === true && !rowsFor("DisjointClasses",subClasses).length){
						  ontology.allDisjointClasses = res.list;
					  
						  let listForCompartmentAn = {
							diagram_id: new_diagram_id,
							diagram_type_id: diagram_type._id,
							projectId: list.projectId,
							versionId: list.versionId,
							element_id: generalizationToFork_box_id,
							element_type_id: elemType._id
							}
							
							//Disjoint
							await add_one_compartment(listForCompartmentAn, "Disjoint", "true", "{disjoint}");
						}
					  }
				  } else {console.error("No superclass for GeneralizationToFork", iri)}
				  

				  // AssocToFork
				  elemType = await ElementTypes.findOneAsync({name: "AssocToFork", diagramTypeId: diagram_type._id});
				  if (!elemType) {
						throw new Error("No AssocToFork type");
				  }
				  elemStyle = elemType["styles"][0];
				  line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};

				  for(let sc = 0; sc < subClasses.length; sc++){
					  if( classElementIdsV14[subClasses[sc]]){
						  let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[subClasses[sc]], element_map[horizontalFork_box_id], line_layoutSettings);
						  let new_line_id = await Elements.insertAsync(object);
						  element_map[new_line_id] = new_line_id;
                          await writeAxiomAnnotations(new_line_id,elemType,"SubClassOf",[subClasses[sc],iri]);
					  } else {console.error("No sub class for GeneralizationToFork", subClasses[sc])}
				  }
			  
			  }else if((importSettings?.showSubclassesGraphicsType_lines ?? true) === true){
				  // Generalization
				  elemType = await ElementTypes.findOneAsync({name: "Generalization", diagramTypeId: diagram_type._id});
				  if (!elemType) {
						throw new Error("No Generalization type");
				  }

				  let elemStyle = elemType["styles"][0];
				  let line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};
				  
				  for(let sc = 0; sc < subClasses.length; sc++){
					if( classElementIdsV14[subClasses[sc]] && classElementIdsV14[iri]){
					  let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[subClasses[sc]], classElementIdsV14[iri], line_layoutSettings);
					  let new_line_id = await Elements.insertAsync(object);
					  element_map[new_line_id] = new_line_id;
                          await writeAxiomAnnotations(new_line_id,elemType,"SubClassOf",[subClasses[sc],iri]);
					} else {
						if(!classElementIdsV14[iri]) console.error("No superclass for Generalization", iri);
						if(!classElementIdsV14[subClasses[sc]]) console.error("No sub class for Generalization", subClasses[sc]);
					}
				  }
				  
			  }

			} else {
			  // Generalization
			  if( classElementIdsV14[subClasses[0]] && classElementIdsV14[iri]){
			    elemType = await ElementTypes.findOneAsync({name: "Generalization", diagramTypeId: diagram_type._id});
			    if (!elemType) {
					throw new Error("No Generalization type");
			    }
		
			    let elemStyle = elemType["styles"][0];
			    let line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};

			    let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[subClasses[0]], classElementIdsV14[iri], line_layoutSettings);

			    let generalizationToFork_box_id = await Elements.insertAsync(object);
			    element_map[generalizationToFork_box_id] = generalizationToFork_box_id;
                await writeAxiomAnnotations(generalizationToFork_box_id,elemType,"SubClassOf",[subClasses[0],iri]);
			  }else {
				if(!classElementIdsV14[iri]) console.error("No superclass for Generalization", iri);
				if(!classElementIdsV14[subClasses[0]]) console.error("No sub class for Generalization", subClasses[sc]);
			  }
			}
		}
		
		//Data Property
		 elemType = await ElementTypes.findOneAsync({name: "DataProperty", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No DataProperty type");
		}

		let elemStyle = elemType["styles"][0];
		
		if((importSettings?.showDataProperties ?? true) === true){
		  for (const key of Object.keys(ontology.dataProperties)) {
			const item = ontology.dataProperties[key];
			if(item.domain.length === 1 && item.Qualifiers.length > 0){
			  if(item.domain[0]){
				let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)
				  
				 let new_line_id = await Elements.insertAsync(object);
				  dataPropertyElementIdsV14[key] = new_line_id;
				  
				  // linePropertyClass
				  let elemTypeLine = await ElementTypes.findOneAsync({name: "linePropertyClass", diagramTypeId: diagram_type._id});
				  if (!elemTypeLine) {
						throw new Error("No linePropertyClass type");
				  }

				  elemStyle = elemTypeLine["styles"][0];
				  let line_layoutSettings = ( elemTypeLine.layoutSettings !== undefined) ?  elemTypeLine.layoutSettings : {};
				  const d = item.domain[0];
				  let objectLine = await Create_New_OWLGrEd_Element(list, elemTypeLine, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[d], new_line_id, line_layoutSettings);

				  let objectLine_id = await Elements.insertAsync(objectLine);
				  element_map[objectLine_id] = objectLine_id;
				  				
				  let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_line_id,
					element_type_id: elemType._id
				  }
				  await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
				  const range = !item.rangeExpressionIssue && (item.rangeExpression ||
					(item.range.length === 1 && (getDatatypeLocalName(item.range[0]) ||
					  iriToPrefixed(item.range[0], ontologyPrefixes))));
				  if (range) await add_one_compartment(listForCompartment, "Range", range, "Range = " + range);
				  await setHorizontalLine(listForCompartment, "HorizontalLine19")
				  
				  // SuperProperty
				for(let i = 0; i < item.superProperties.length; i++){
				   await addCompartmentSubCompartments2(listForCompartment, "SuperProperties", item.superProperties[i])
				}
				// DisjointProperty
				for(let i = 0; i < item.disjointProperties.length; i++){
				   await addCompartmentSubCompartments2(listForCompartment, "DisjointProperties", item.disjointProperties[i])
				}
				// EquivalentProperty
				for(let i = 0; i < item.equivalentProperties.length; i++){
				   await addCompartmentSubCompartments2(listForCompartment, "EquivalentProperties", item.equivalentProperties[i])
				}
				// Label
				if(item.label) {await addCompartmentSubCompartments2(listForCompartment, "Annotation",[
				  {name:"AnnotationType",value:"label"},
				  {name:"Value",value:item.label},
				  {name:"Language",value:""},
				 ])
				}
				// Annotation
				for(let i = 0; i < item.annotations.length; i++){
				   await addCompartmentSubCompartments2(listForCompartment, "Annotation", item.annotations[i])
				}
				  
				  // qualifiers
				  const qualifiers = item.Qualifiers || [];
				  for (let i = 0; i < qualifiers.length; i++) {
					await addCompartmentSubCompartments2(listForCompartment, "Qualifiers", qualifiers[i])
				  }
			  }else{console.error("No domain class for data property", item)}
			}
		  }
		}
		
		// Association
		elemType = await ElementTypes.findOneAsync({name: "Association", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No Line type");
		}

		// Keep the correct metamodel element kind across qualified property boxes.
		// A later Association must never inherit the prior ObjectProperty box type.
		const associationTypeV141 = elemType;
		const selfAssociationRouteIndexV141 = Object.create(null);
		let assocStyles = associationTypeV141["styles"];
		elemStyle = assocStyles.find(s => s.name === 'Association_direct');

        let line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};
		if((importSettings?.showObjectProperties ?? true) === true){
		  // Stable graphical creation order independent of Turtle statement ordering.
		  // Insert non-self properties first; follow with valid self-associations.
		  // Use full IRI as a tie-breaker. Never use the property IRI as an
		  // assertion-line ID or change the Class box endpoint lookup.
		  const orderedObjectPropertyKeys = Object.keys(ontology.objectProperties).sort((a, b) => {
		    const isSelf = (key) => {
		      const prop = ontology.objectProperties[key];
		      return Array.isArray(prop?.domain) && prop.domain.length === 1 &&
		        Array.isArray(prop?.range) && prop.range.length === 1 &&
		        prop.domain[0] === prop.range[0];
		    };
		    const x = Number(isSelf(a)) - Number(isSelf(b));
		    return x || (a < b ? -1 : a > b ? 1 : 0);
		  });
		  for (const key of orderedObjectPropertyKeys) {
			const item = ontology.objectProperties[key];
			if (!item.Qualifiers.length && importSettings?.showObjectPropertiesType_graph !== true) continue;
			if(!item.handled && item.domain.length === 1 && item.range.length === 1 && classElementIdsV14[item.domain[0]] && classElementIdsV14[item.range[0]]){
			  let object;
			  let new_line_id;
			  const d = item.domain[0], r = item.range[0];
			  if(classElementIdsV14[d] && classElementIdsV14[r]){
				if(item.Qualifiers.length > 0){
					
				  elemType = await ElementTypes.findOneAsync({name: "ObjectProperty", diagramTypeId: diagram_type._id});
				  if (!elemType) {
						throw new Error("No ObjectProperty type");
				  }

				  elemStyle = elemType["styles"][0];
				  object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)
				  
				  new_line_id = await Elements.insertAsync(object);
				  objectPropertyElementIdsV14[key] = new_line_id;
                  objectPropertyBoxIds[key] = new_line_id;
				  
				  // linePropertyClass
				  let elemTypeLine = await ElementTypes.findOneAsync({name: "linePropertyClass", diagramTypeId: diagram_type._id});
				  if (!elemTypeLine) {
						throw new Error("No linePropertyClass type");
				  }

				  elemStyle = elemTypeLine["styles"][0];
				  let line_layoutSettings = ( elemTypeLine.layoutSettings !== undefined) ?  elemTypeLine.layoutSettings : {};

				  let objectLine = await Create_New_OWLGrEd_Element(list, elemTypeLine, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[d], new_line_id, line_layoutSettings);

				  let objectLine_id = await Elements.insertAsync(objectLine);
				  element_map[objectLine_id] = objectLine_id;
				  
				  objectLine = await Create_New_OWLGrEd_Element(list, elemTypeLine, diagram_type, new_diagram_id, elemStyle, true, new_line_id, classElementIdsV14[r], line_layoutSettings);

				  objectLine_id = await Elements.insertAsync(objectLine);
				  element_map[objectLine_id] = objectLine_id;
				
				  let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_line_id,
					element_type_id: elemType._id
				  }
				  await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
					if (item.FunctionalProperty)        await add_one_compartment(listForCompartment, "Functional", "true", "{func}");
					if (item.InverseFunctionalProperty) await add_one_compartment(listForCompartment, "InverseFunctional", "true", "{invf}");
					if (item.TransitiveProperty)        await add_one_compartment(listForCompartment, "Transitive", "true", "{tran}");
					if (item.SymmetricProperty)         await add_one_compartment(listForCompartment, "Symmetric", "true", "{sym}");
					if (item.AsymmetricProperty)        await add_one_compartment(listForCompartment, "Asymmetric", "true", "{asym}");
					if (item.ReflexiveProperty)         await add_one_compartment(listForCompartment, "Reflexive", "true", "{ref}");
					if (item.IrreflexiveProperty)       await add_one_compartment(listForCompartment, "Irreflexive", "true", "{iref}");
					if (item.multiplicity) {
					await add_one_compartment(listForCompartment, "Multiplicity", item.multiplicity, "["+item.multiplicity+"]");
					}
					// SuperProperty
					for(let i = 0; i < item.superProperties.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "SuperProperties", item.superProperties[i])
					}
					// DisjointProperty
					for(let i = 0; i < item.disjointProperties.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "DisjointProperties", item.disjointProperties[i])
					}
					// EquivalentProperty
					for(let i = 0; i < item.equivalentProperties.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "EquivalentProperties", item.equivalentProperties[i])
					}
					// Annotation
					for(let i = 0; i < item.annotations.length; i++){
						if(item.annotations[i][0]["value"] !== "ex:qualifier") await addCompartmentSubCompartments2(listForCompartment, "Annotation", item.annotations[i])
					}
					// PropertyChains
					for(let i = 0; i < item.propertyChains.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "PropertyChains", item.propertyChains[i])
					}
					  
				  // qualifiers
				  const qualifiers = item.Qualifiers || [];
				  for (let i = 0; i < qualifiers.length; i++) {
					await addCompartmentSubCompartments2(listForCompartment, "Qualifiers", qualifiers[i])
				  }
				   await setHorizontalLine(listForCompartment, "HorizontalLine14")
				  
				} else {
				
					
					// v0.14.1: a qualified property above changed elemType to the
					// ObjectProperty BOX type. Restore the Association LINE type for
					// *each* unqualified property, and reset any previous inverse style.
					elemType = associationTypeV141;
					elemStyle = assocStyles.find(s => s.name ===
						(item.inverseOf.length > 0 ? 'Association_both_end' : 'Association_direct'));
					if (!elemStyle) throw new Error('Missing Association style for '+key);
					object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[d], classElementIdsV14[r], line_layoutSettings);

					// Preserve the OWLGrEd self-association notation: ONE Association
					// joining the SAME Class, never an ObjectProperty box. For multiple
					// such associations, do not hand the editor identical short
					// placeholder segments. Seed separate, nonzero orthogonal routes.
					// These are INITIAL waypoints; Ajoo may recalculate them in layout.
					if (d === r) {
						const physicalId = classElementIdsV14[d];
						const number = selfAssociationRouteIndexV141[physicalId] || 0;
						selfAssociationRouteIndexV141[physicalId] = number + 1;
						const left = 11 + (number % 4) * 0.4;
						const right = 14 - (number % 4) * 0.4;
						const bottom = 15;
						const depth = bottom + 40 + number * 18;
						object.points = [left, bottom, left, depth, right, depth, right, bottom];
					}

					new_line_id = await Elements.insertAsync(object);
					objectPropertyElementIdsV14[key] = new_line_id;
				
				
				
					let listForCompartment = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_line_id,
						element_type_id: elemType._id
					}
					await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
					if (item.FunctionalProperty)        await add_one_compartment(listForCompartment, "Functional", "true", "{func}");
					if (item.InverseFunctionalProperty) await add_one_compartment(listForCompartment, "InverseFunctional", "true", "{invf}");
					if (item.TransitiveProperty)        await add_one_compartment(listForCompartment, "Transitive", "true", "{tran}");
					if (item.SymmetricProperty)         await add_one_compartment(listForCompartment, "Symmetric", "true", "{sym}");
					if (item.AsymmetricProperty)        await add_one_compartment(listForCompartment, "Asymmetric", "true", "{asym}");
					if (item.ReflexiveProperty)         await add_one_compartment(listForCompartment, "Reflexive", "true", "{ref}");
					if (item.IrreflexiveProperty)       await add_one_compartment(listForCompartment, "Irreflexive", "true", "{iref}");
					if (item.multiplicity) {
					await add_one_compartment(listForCompartment, "Multiplicity", item.multiplicity, "["+item.multiplicity+"]");
					}
					// SuperProperty
					for(let i = 0; i < item.superProperties.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "SuperProperties", item.superProperties[i])
					}
					// DisjointProperty
					for(let i = 0; i < item.disjointProperties.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "DisjointProperties", item.disjointProperties[i])
					}
					// EquivalentProperty
					for(let i = 0; i < item.equivalentProperties.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "EquivalentProperties", item.equivalentProperties[i])
					}
					// Annotation
					for(let i = 0; i < item.annotations.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "Annotation", item.annotations[i])
					}
					// PropertyChains
					for(let i = 0; i < item.propertyChains.length; i++){
					   await addCompartmentSubCompartments2(listForCompartment, "PropertyChains", item.propertyChains[i])
					}

					if(item.inverseOf.length > 0 && item.prefixedInv){

						await add_one_compartment(listForCompartment, "NameInv", item.prefixedInv, item.prefixedInv)
						if (item.FunctionalPropertyInv)        await add_one_compartment(listForCompartment, "FunctionalInv", "true", "{func}");
						if (item.InverseFunctionalPropertyInv) await add_one_compartment(listForCompartment, "InverseFunctionalInv", "true", "{invf}");
						if (item.TransitivePropertyInv)        await add_one_compartment(listForCompartment, "TransitiveInv", "true", "{tran}");
						if (item.SymmetricPropertyInv)         await add_one_compartment(listForCompartment, "SymmetricInv", "true", "{sym}");
						if (item.AsymmetricPropertyInv)        await add_one_compartment(listForCompartment, "AsymmetricInv", "true", "{asym}");
						if (item.ReflexivePropertyInv)         await add_one_compartment(listForCompartment, "ReflexiveInv", "true", "{ref}");
						if (item.IrreflexivePropertyInv)       await add_one_compartment(listForCompartment, "IrreflexiveInv", "true", "{iref}");
						if (item.multiplicityInv) {
							await add_one_compartment(listForCompartment, "MultiplicityInv", item.multiplicityInv, item.multiplicityInv);
						}
						// SuperProperty
						const superProps = item.superPropertiesInv || [];
						for (let i = 0; i < superProps.length; i++) {
						   await addCompartmentSubCompartments2(listForCompartment, "SuperPropertiesInv", superProps[i])
						}
						// DisjointProperty
						const disjointProps = item.disjointPropertiesInv || [];
						for(let i = 0; i < disjointProps.length; i++){
						   await addCompartmentSubCompartments2(listForCompartment, "DisjointPropertiesInv", disjointProps[i])
						}
						// EquivalentProperty
						const equivalentProps = item.equivalentPropertiesInv || [];
						for(let i = 0; i < equivalentProps.length; i++){
						   await addCompartmentSubCompartments2(listForCompartment, "EquivalentPropertiesInv", equivalentProps[i])
						}
						// Annotation
						const annot = item.annotationsInv || [];
						for(let i = 0; i < annot.length; i++){
						   await addCompartmentSubCompartments2(listForCompartment, "AnnotationInv", annot[i])
						}
						// PropertyChains
						const propertyChainsInv = item.propertyChainsInv || [];
						for(let i = 0; i < propertyChainsInv.length; i++){
						   await addCompartmentSubCompartments2(listForCompartment, "PropertyChainsInv", propertyChainsInv[i])
						}
					}
				  }
				} else {
					if(!classElementIdsV14[d]) console.error("Object property DOMAIN not found", item)
					if(!classElementIdsV14[r]) console.error("Object property RANGE not found", item)
				}
			}
		  }
		}

		// Restriction
		elemType = await ElementTypes.findOneAsync({name: "Restriction", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No Restriction type");
		}

		elemStyle = elemType["styles"][0];
        line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};

		for (const key of Object.keys(ontology.restrictions)) {
		  const item = ontology.restrictions[key];

		  let objectR;
		  let isAllValuesFrom = false;
		  if(item.allValuesFrom !== null) {
			objectR = item.allValuesFrom;
			isAllValuesFrom = true;
		  } else if(item.someValuesFrom !== null) objectR = item.someValuesFrom;
		  else objectR = item.onClass;
		  if(item.subject && objectR && classElementIdsV14[item.subject] && classElementIdsV14[objectR]){

			let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[item.subject], classElementIdsV14[objectR], line_layoutSettings);

			let new_line_id = await Elements.insertAsync(object);
			element_map[new_line_id] = new_line_id;

			let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_line_id,
					element_type_id: elemType._id
			}

			  let roleName = ontology.objectProperties[item.onProperty].prefixed || iriToPrefixed(item.onProperty, ontologyPrefixes);
			  let roleNameInput = roleName;
			  if(item.inverse) {
				await add_one_compartment(listForCompartment, "IsInverse", "true");
				roleNameInput = "inverse("+ roleNameInput + ")";
			  }
			  await add_one_compartment(listForCompartment, "Role", roleName, roleNameInput);

			  if(item.allValuesFrom)  await add_one_compartment(listForCompartment, "Only", "true", "only");
			  if(item.someValuesFrom) await add_one_compartment(listForCompartment, "Some", "true", "some");

			  let multiplicity = formatCardinalityRange(item);
			  if(multiplicity !== null && multiplicity !== "0..*"){
				await add_one_compartment(listForCompartment, "Multiplicity", multiplicity, "["+multiplicity+"]");
			  }
		  } else {
			  if(!item.subject) console.error("No restriction subject", item);
			  if(!objectR) console.error("No restriction object", item);
			  if(!item.subject) console.error("No restriction subject class", item);
			  if(!item.subject) console.error("No restriction object class", item);
		  }
		}

        for (const [sub,sup] of ontology.graphicalSuperProperties ?? []) {
            const start = objectPropertyBoxIds[sub], end = objectPropertyBoxIds[sup];
            if (!start || !end) continue;
            const type = await ElementTypes.findOneAsync({name:'GeneralizationProperty',diagramTypeId:diagram_type._id});
            if (!type) throw new Error('No GeneralizationProperty type');
            const line = await Create_New_OWLGrEd_Element(list,type,diagram_type,new_diagram_id,
                type.styles[0],true,start,end,type.layoutSettings ?? {});
            const id = await Elements.insertAsync(line);
            await writeAxiomAnnotations(id,type,'SubObjectPropertyOf',[sub,sup]);
        }

		// ComplementOf
		elemType = await ElementTypes.findOneAsync({name: "ComplementOf", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No ComplementOf type");
		}

		elemStyle = elemType["styles"][0];
        line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};

		if(ontology.complementOf){
			for (const key of Object.keys(ontology.complementOf)) {
			  const item = ontology.complementOf[key];
			  if(classElementIdsV14[item.subject] && classElementIdsV14[item.object]){

			    let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[item.subject], classElementIdsV14[item.object], line_layoutSettings);

			    let new_line_id = await Elements.insertAsync(object);
			    element_map[new_line_id] = new_line_id;

			    let listForCompartment = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_line_id,
						element_type_id: elemType._id
			    }
			    await add_one_compartment(listForCompartment, "Label", "<<complementOf>>", "<<complementOf>>");
                await writeAxiomAnnotations(new_line_id,elemType,"ComplementOf",[item.subject,item.object]);
			  } else {
				if(!classElementIdsV14[item.subject]) console.error("No sybject class for ComplementOf", item);
				if(!classElementIdsV14[item.object]) console.error("No sybject object for ComplementOf", item);
			  }
			}
		}
		//Individuals
		elemType = await ElementTypes.findOneAsync({name: "Object", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No Object type");
		}

		for (const key of Object.keys(ontology.individuals)) {
			const item = ontology.individuals[key];
			// if (element_map[key]) {
				// console.error("Key already exists", key, element_map);
				// continue;
			// }

            let elemStyle = elemType["styles"][0];
			let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

			let new_box_id = await Elements.insertAsync(object);
			individualElementIdsV14[key] = new_box_id;

			let listForCompartment = {
				diagram_id: new_diagram_id,
				diagram_type_id: diagram_type._id,
				projectId: list.projectId,
				versionId: list.versionId,
				element_id: new_box_id,
				element_type_id: elemType._id
			}

			//Name
			if(item.prefixed)await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
			//Class name
			if(item.className)await add_one_compartment(listForCompartment, "ClassName", item.className, ": "+item.className)
			await setHorizontalLine(listForCompartment, "HorizontalLine12")
			
			if(item.classID){
			  let elemTypeAnC = await ElementTypes.findOneAsync({name: "InstanceOf", diagramTypeId: diagram_type._id});
			  if (!elemTypeAnC) {
				throw new Error("No Class type");
			  }
			  let elemStyleAnC = elemTypeAnC["styles"][0];
			  let line_layoutSettings = ( elemStyleAnC.layoutSettings !== undefined) ?  elemStyleAnC.layoutSettings : {};
			  
			  for(let t = 0; t < item.classID.length; t++){
                  if (classifierClasses.has(item.classID[t])) continue;
				  if(classElementIdsV14[item.classID[t]]){
					let objectC = await Create_New_OWLGrEd_Element(list, elemTypeAnC, diagram_type, new_diagram_id, elemStyleAnC, true, new_box_id, classElementIdsV14[item.classID[t]], line_layoutSettings);

					let new_line_id_An = await Elements.insertAsync(objectC);
					element_map[new_line_id_An] = new_line_id_An;
					  
					let listForCompartmentL = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_line_id_An,
						element_type_id: elemTypeAnC._id
					}
					  
					await add_one_compartment(listForCompartmentL, "Label", "<<instanceOf>>", "<<instanceOf>>");
                await writeAxiomAnnotations(new_line_id_An,elemTypeAnC,"ClassAssertion",[key,item.classID[t]]);
				  } else {
					  console.error("No Class for individual", item, t)
				  }
			  }	
			}
			
			//Annotations
			if((importSettings?.showIndividualAnnotationType_graph ?? true) === true){
			  let elemTypeAn = await ElementTypes.findOneAsync({name: "Annotation", diagramTypeId: diagram_type._id});
			  if (!elemTypeAn) {
					throw new Error("No Class type");
			  }
			  let elemStyleAn = elemTypeAn["styles"][0];
			  
			  let elemTypeAnC = await ElementTypes.findOneAsync({name: "Connector", diagramTypeId: diagram_type._id});
				if (!elemTypeAnC) {
					throw new Error("No Class type");
				}
			  let elemStyleAnC = elemTypeAnC["styles"][0];
			  let line_layoutSettings = ( elemStyleAnC.layoutSettings !== undefined) ?  elemStyleAnC.layoutSettings : {};
			  
			  //Label
			  if(item.label) {
					const itemAn = item.label;
					let object = await Create_New_OWLGrEd_Element(list, elemTypeAn, diagram_type, new_diagram_id, elemStyleAn, false)

					let new_box_id_An = await Elements.insertAsync(object);
					element_map[new_box_id_An] = new_box_id_An;

					let listForCompartmentAn = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_box_id_An,
						element_type_id: elemTypeAn._id
					}
					
					//Type
					await add_one_compartment(listForCompartmentAn, "AnnotationType", "label", "<<label>>");
					//Value
					await add_one_compartment(listForCompartmentAn, "Value", item.label, 'Value: "'+item.label + '"');
					
				    let objectC = await Create_New_OWLGrEd_Element(list, elemTypeAnC, diagram_type, new_diagram_id, elemStyleAnC, true, new_box_id_An, new_box_id, line_layoutSettings);

				    let new_line_id_An = await Elements.insertAsync(objectC);
				    element_map[new_line_id_An] = new_line_id_An;
					
			  }	

			  for(let i = 0; i < item.annotations.length; i++){

				const itemAn = item.annotations[i];
				if(itemAn !== null){
					let object = await Create_New_OWLGrEd_Element(list, elemTypeAn, diagram_type, new_diagram_id, elemStyleAn, false)

					let new_box_id_An = await Elements.insertAsync(object);
					element_map[new_box_id_An] = new_box_id_An;

					let listForCompartmentAn = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_box_id_An,
						element_type_id: elemTypeAn._id
					}
					
					//Type
					await add_one_compartment(listForCompartmentAn, "AnnotationType", itemAn[0].value, "<<"+itemAn[0].value+">>");
					//Value
					await add_one_compartment(listForCompartmentAn, "Value", itemAn[1].value, 'Value: "'+itemAn[1].value + '"');
					// Language
					if(itemAn[2].value !== "")await add_one_compartment(listForCompartmentAn, "Language", itemAn[2].value, 'Language: '+itemAn[2].value);
					
					
				    let objectC = await Create_New_OWLGrEd_Element(list, elemTypeAnC, diagram_type, new_diagram_id, elemStyleAnC, true, new_box_id_An, new_box_id, line_layoutSettings);

				    let new_line_id_An = await Elements.insertAsync(objectC);
				    element_map[new_line_id_An] = new_line_id_An;
				}
			  }
			} else {
			
				// Label
				if(item.label) {await addCompartmentSubCompartments2(listForCompartment, "Annotation",[
						  {name:"AnnotationType",value:"label"},
						  {name:"Value",value:item.label},
						  {name:"Language",value:""},
						 ])
				}
				// Annotations
				for(let i = 0; i < item.annotations.length; i++){
					await addCompartmentSubCompartments2(listForCompartment, "Annotation", item.annotations[i])
				}
			}
			// DataPropertyAssertions
			if(item.dataPropertyAssertions){
			  for(let i = 0; i < item.dataPropertyAssertions.length; i++){
				await addCompartmentSubCompartments2(listForCompartment, "DataPropertyAssertion", item.dataPropertyAssertions[i])
			  }
			}
			// NegativeDataPropertyAssertions
			if(item.negativeDataPropertyAssertions){
			  for(let i = 0; i < item.negativeDataPropertyAssertions.length; i++){
				await addCompartmentSubCompartments2(listForCompartment, "NegativeDataPropertyAssertion", item.negativeDataPropertyAssertions[i])
			  }
			}
			if(item.dataPropertyAssertions && item.dataPropertyAssertions.length > 0){
				await setHorizontalLine(listForCompartment, "HorizontalLine10")
			}
			if(item.negativeDataPropertyAssertions && item.negativeDataPropertyAssertions.length > 0){
				await setHorizontalLine(listForCompartment, "HorizontalLine9")
			}
			// DifferentIndividuals
			if(item.differentIndividuals){
			  for(let i = 0; i < item.differentIndividuals.length; i++){
				await addCompartmentSubCompartments2(listForCompartment, "DifferentIndividuals", item.differentIndividuals[i])
			  }
			}
			// SameIndividuals
			if(item.sameIndividuals){
			  for(let i = 0; i < item.sameIndividuals.length; i++){
				await addCompartmentSubCompartments2(listForCompartment, "SameIndividuals", item.sameIndividuals[i])
			  }
			}
			if((item.sameIndividuals && item.sameIndividuals.length > 0) || (item.differentIndividuals && item.differentIndividuals.length > 0)){
				await setHorizontalLine(listForCompartment, "HorizontalLine11")
			}
		}
		
		
		// v0.13: render owl:sameAs / owl:differentFrom graphical identities.
		// Previously the server ignored ontology.sameAsIndivids and
		// ontology.allDifferent, leaving only textual compartments/provenance.
		// All endpoint IDs below are scoped to the just-created diagram.
		const identityObjectsV13 = ontology.individuals || {};
		if ((importSettings?.showIndividuals ?? true) === true &&
		    (importSettings?.showIndividualsType_object ?? true) === true) {
			const drawIdentityV13 = async (groups, kind, enabled, graphEnabled, groupAsBoxes) => {
				if (!enabled || !graphEnabled) return;
                const axiomType = kind === 'same' ? 'SameIndividual' : 'DifferentIndividuals';
                groups = preserveAnnotatedPairs(axiomType,groups);
				if (!Array.isArray(groups)) throw new Error('Invalid '+kind+' identity groups');
				const seenEdges = new Set();
				const displayedGroups = new Set();
				// A group box with three or more members represents all pairwise
				// relations, so redundant two-member links are omitted.
				const boxed = groups.filter(g => Array.isArray(g) && new Set(g).size > 2 && groupAsBoxes);
				const coveredByBox = (a,b) => boxed.some(g => g.includes(a) && g.includes(b));
				const linkTypeName = kind === 'same' ? 'SameAsIndivid' : 'DifferentIndivid';
				const groupTypeName = kind === 'same' ? 'SameAsIndivids' : 'DifferentIndivids';
				for (const rawGroup of groups) {
					if (!Array.isArray(rawGroup)) throw new Error('Invalid '+kind+' group');
					const members = [...new Set(rawGroup)];
					if (members.length < 2) continue;
					// Missing individuals are not silently omitted in graphical mode.
					for (const iri of members) if (!identityObjectsV13[iri] || !individualElementIdsV14[iri])
						throw new Error('Missing graphical identity individual '+iri+' in '+kind);
					if (groupAsBoxes && members.length > 2) {
						const k = JSON.stringify([...members].sort());
						if (displayedGroups.has(k)) continue;
						displayedGroups.add(k);
						const groupType = await ElementTypes.findOneAsync({name:groupTypeName, diagramTypeId:diagram_type._id});
						if (!groupType) throw new Error('No '+groupTypeName+' type');
						const groupStyle = groupType.styles[0];
						const groupBox = await Create_New_OWLGrEd_Element(list, groupType, diagram_type,
							new_diagram_id, groupStyle, false);
						const groupId = await Elements.insertAsync(groupBox);
						const groupCompartments = {diagram_id:new_diagram_id, diagram_type_id:diagram_type._id,
							projectId:list.projectId, versionId:list.versionId,
							element_id:groupId, element_type_id:groupType._id};
						const groupLabel = kind === 'same' ? '<<sameAs>>' : '<<different>>';
						await add_one_compartment(groupCompartments,'Label',groupLabel,groupLabel);
                await writeAxiomAnnotations(groupId,groupType,axiomType,members);
						const memberType = await ElementTypes.findOneAsync({name:'Line',diagramTypeId:diagram_type._id});
						if (!memberType) throw new Error('No Line type for identity group');
						const memberStyle = memberType.styles[0];
						const memberLayout = memberType.layoutSettings || {};
						for (const iri of members) {
							const memberLine = await Create_New_OWLGrEd_Element(list,memberType,diagram_type,
								new_diagram_id,memberStyle,true,groupId,individualElementIdsV14[iri],memberLayout);
							await Elements.insertAsync(memberLine);
						}
					} else {
						const linkType = await ElementTypes.findOneAsync({name:linkTypeName,diagramTypeId:diagram_type._id});
						if (!linkType) throw new Error('No '+linkTypeName+' type');
						const linkStyle = linkType.styles[0];
						const linkLayout = linkType.layoutSettings || {};
						// In line mode expand explicit owl:AllDifferent n-ary groups
						// to every pair; do not infer transitivity for differentFrom.
						for (let i=0;i<members.length;i++) for (let j=i+1;j<members.length;j++) {
							const [a,b] = [members[i],members[j]].sort();
							const k=a+'||'+b;
							if (seenEdges.has(k) || (groupAsBoxes && coveredByBox(a,b) && !rowsFor(axiomType,[a,b]).length)) continue;
							seenEdges.add(k);
							const edge = await Create_New_OWLGrEd_Element(list,linkType,diagram_type,
								new_diagram_id,linkStyle,true,individualElementIdsV14[a],individualElementIdsV14[b],linkLayout);
							const edgeId=await Elements.insertAsync(edge);
							const edgeCompartments={diagram_id:new_diagram_id,diagram_type_id:diagram_type._id,
								projectId:list.projectId,versionId:list.versionId,
								element_id:edgeId,element_type_id:linkType._id};
							const label=kind==='same' ? '<<sameAs>>' : '<<different>>';
							await add_one_compartment(edgeCompartments,'Label',label,label);
                await writeAxiomAnnotations(edgeId,linkType,axiomType,[a,b]);
						}
					}
				}
			};
			await drawIdentityV13(ontology.sameAsIndivids || [],'same',
				(importSettings?.showSameIndividuals ?? true) === true,
				(importSettings?.showSameIndividualsType_graph ?? true) === true,
				(importSettings?.showSameIndividualsGraphicsGroupAsBoxes ?? true) === true);
			await drawIdentityV13(ontology.allDifferent || [],'different',
				(importSettings?.showDifferentIndividuals ?? true) === true,
				(importSettings?.showDifferentIndividualsType_graph ?? true) === true,
				(importSettings?.showDifferentIndividualsGraphicsGroupAsBoxes ?? true) === true);
		}

		// ontology.classes
		//Individual List
		elemType = await ElementTypes.findOneAsync({name: "ObjectList", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No ObjectList type");
		}
		
		let individualCount = importSettings?.individualCountInList || 100000;

		for (const key of Object.keys(ontology.individualList ?? {})) {
			
			//console.log("IIIIIIIII", key, ontology.classes[key], ontology.individualList[key])
			let individClass = ontology.classes[key];
			let individClassName = key;
			if(individClass) {
				individClassName = individClass.prefixed;
				
				const item = ontology.individualList[key];
				let elemStyle = elemType["styles"][0];
				let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

				let new_box_id = await Elements.insertAsync(object);
				element_map[new_box_id] = new_box_id;

				let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_box_id,
					element_type_id: elemType._id
				}

				//Class name
				await add_one_compartment(listForCompartment, "ClassName", individClassName, "Individual list of " + individClassName);
				
				let classDataPropertyies = individClass.dataProperties;
				let classObjectPropertyies = individClass.objectProperties;

				classDataPropertyies = transformProperties(classDataPropertyies, ontology.prefixes);

				const columns = buildColumns(
					  classDataPropertyies,
					  classObjectPropertyies,
					  ontology
				);

				const rows = buildRows(item, columns);
				
				const visibleValuesByRowId = makeTextTable(columns, rows);

				for(let r = 0; r < rows.length; r++){

					let line =
					r < individualCount
					? visibleValuesByRowId[r+2]
					: "";
					
					if(r==0) line = visibleValuesByRowId[0]+"\n"+visibleValuesByRowId[1]+"\n"+line;
					await addCompartmentSubCompartments2(listForCompartment, "Individuals", [
							{
								name: "Individual",
								input: line,
								value: JSON.stringify(rows[r].cells)
							}
						]);
				}
				
			}
			
		}


		// objectPropertyAssertions
		elemType = await ElementTypes.findOneAsync({name: "LinkObject", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No LinkObject type");
		}

		assocStyles = elemType.styles;
		elemStyle= assocStyles.find(s => s.name === 'Link_direct');
        line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};
		
		if(ontology.objectPropertyAssertions){
			for (const key of Object.keys(ontology.objectPropertyAssertions)) {
			  const item = ontology.objectPropertyAssertions[key];
			  if(item.createLink !== false){
				  if(individualElementIdsV14[item.source] && individualElementIdsV14[item.target]){
					let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, individualElementIdsV14[item.source], individualElementIdsV14[item.target], line_layoutSettings);

					let new_line_id = await Elements.insertAsync(object);
					element_map[new_line_id] = new_line_id;

					let listForCompartment = {
							diagram_id: new_diagram_id,
							diagram_type_id: diagram_type._id,
							projectId: list.projectId,
							versionId: list.versionId,
							element_id: new_line_id,
							element_type_id: elemType._id
					}
					let propertyInput = item.prefixed;
					if(item.negative === true){
						await add_one_compartment(listForCompartment, "IsNegativeAssertion", "true");
						propertyInput = "\u27C2"+propertyInput;
					}
					await add_one_compartment(listForCompartment, "Property", item.prefixed, propertyInput);
                await writeAxiomAnnotations(new_line_id,elemType,item.negative ? "NegativeObjectPropertyAssertion" :
                      "ObjectPropertyAssertion",[item.source,item.target],item.iri);
				  } else {
					console.error("No Individual box for object Property Assertion", item); 
				  }
			  }
			}
		}

		// Qualified assertions use their configured box and connector types.
		if (ontology.qualifierAssertionBoxes?.length) {
			const [objectAssertion, dataAssertion, connector] = await Promise.all(
				["ObjectPropertyAssertion", "DataPropertyAssertion", "linePropertyObject"].map(name =>
					ElementTypes.findOneAsync({name, diagramTypeId: diagram_type._id}))
			);
			if (!objectAssertion || !dataAssertion || !connector) {
				throw new Error("The diagram configuration is missing property assertion boxes or connectors.");
			}
			for (const item of ontology.qualifierAssertionBoxes) {
				const sourceId = individualElementIdsV14[item.source];
				const targetId = individualElementIdsV14[item.target];
				if (!sourceId || (!item.isData && !targetId)) continue;

				const boxType = item.isData ? dataAssertion : objectAssertion;
				const box = await Create_New_OWLGrEd_Element(list, boxType, diagram_type,
					new_diagram_id, boxType.styles[0], false);
				const boxId = await Elements.insertAsync(box);
				element_map[boxId] = boxId;

				const fields = {
					diagram_id: new_diagram_id, diagram_type_id: diagram_type._id,
					projectId: list.projectId, versionId: list.versionId,
					element_id: boxId, element_type_id: boxType._id
				};
				await add_one_compartment(fields, "Property", item.property, item.property);
				if (item.negative) await add_one_compartment(fields, "isNegative", "true");
				if (item.isData) {
					await add_one_compartment(fields, "Value", item.value, item.value);
					if (item.type) await add_one_compartment(fields, "Type", item.type, item.type);
				}
				for (const qualifier of item.qualifiers) {
					await addCompartmentSubCompartments2(fields, "Qualifiers", qualifier);
				}

				const endpoints = [[sourceId, boxId]];
				if (!item.isData) endpoints.push([boxId, targetId]);
				for (const [start, end] of endpoints) {
					const line = await Create_New_OWLGrEd_Element(list, connector, diagram_type,
						new_diagram_id, connector.styles[0], true, start, end, connector.layoutSettings || {});
					const lineId = await Elements.insertAsync(line);
					element_map[lineId] = lineId;
				}
			}
		}


		//AnnotationProperty
		elemType = await ElementTypes.findOneAsync({name: "AnnotationProperty", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No AnnotationProperty type");
		}

		for (const key of Object.keys(ontology.annotationProperties)) {
		  if (!(key in ontology.dataProperties))  {
			const item = ontology.annotationProperties[key];
			// Separate AnnotationProperty record: never deduplicate against an
			// Association, Class or individual with an equal RDF IRI.

            let elemStyle = elemType["styles"][0];
			let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

			let new_box_id = await Elements.insertAsync(object);
			element_map[new_box_id] = new_box_id;

			let listForCompartment = {
				diagram_id: new_diagram_id,
				diagram_type_id: diagram_type._id,
				projectId: list.projectId,
				versionId: list.versionId,
				element_id: new_box_id,
				element_type_id: elemType._id
			}

			//Name
			if(item.prefixed)await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
            for (const [field, values] of [['Domain', item.domain], ['Range', item.range]]) {
                const type = await CompartmentTypes.findOneAsync({name: field, elementTypeId: elemType._id});
                if (!type) continue;
                const names = [...new Set(values ?? [])]
                    .map(iri => annotationPropertyEndpointName(iri, field, ontologyPrefixes))
                    .filter(Boolean);
                if (type.inputType?.templateName === 'multiField') {
                    for (const name of names) {
                        await addCompartmentSubCompartments2(listForCompartment, field, [{name: field, value: name}]);
                    }
                } else if (names.length === 1) {
                    await add_one_compartment(listForCompartment, field, names[0], field + ': ' + names[0]);
                }
            }
			// SuperProperties
			for (const sp of item.superProperties || []) {
			  await addCompartmentSubCompartments2(listForCompartment, "SuperProperties", [
				{ name: "SuperProperty", value: ontology.annotationProperties[sp]?.prefixed || iriToPrefixed(sp, ontologyPrefixes) }
			  ]);
			}

			if(item.superProperties.length>0){
				await setHorizontalLine(listForCompartment, "HorizontalLine7");
				await setHorizontalLine(listForCompartment, "HorizontalLine8");
		   }

			// Annotations
            const labels = item.labels?.length ? item.labels : item.label ?
                [{p: 'http://www.w3.org/2000/01/rdf-schema#label', v: item.label}] : [];
            for (const annotation of [...labels, ...item.annotations]) {
                const annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
                const language = annotation.lang || "";
                let value = annotation.iri ? `<${annotation.iri}>` : annotation.v;
                // Escape literal text that would otherwise be read as an IRI.
                if (!annotation.iri && !language && /^\\*<[^<>\s]+>$/.test(value)) value = '\\' + value;
                if (value != null && value !== "" && annotationType != null) {
                    await addCompartmentSubCompartments2(listForCompartment, "Annotation", [
                        {name:"AnnotationType",value:annotationType},
                        {name:"Value",value},
                        {name:"Language",value:language},
                    ]);
                }
            }
		  }
		}


		//DataType
		elemType = await ElementTypes.findOneAsync({name: "DataType", diagramTypeId: diagram_type._id});
		if (!elemType) {
			throw new Error("No DataType type");
		}

		for (const key of Object.keys(ontology.dataTypes)) {
			if (isBuiltInDatatype(key) || classifierDatatypes.has(key)) continue;
			const item = ontology.dataTypes[key];
			
			// A named datatype is a distinct entity kind, not an element_map
			// collision with another graphical type.
				elemType = await ElementTypes.findOneAsync({name: "DataType", diagramTypeId: diagram_type._id});
				let elemStyle = elemType["styles"][0];
				let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

				let new_box_id = await Elements.insertAsync(object);
				element_map[new_box_id] = new_box_id;

				let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_box_id,
					element_type_id: elemType._id
				}
				await add_one_compartment(listForCompartment, "Label", "<<DataType>>", "<<DataType>>")
				//Name
				if(item.prefixed) await add_one_compartment(listForCompartment, "Name", item.prefixed, item.prefixed)
				
				// DataTypeDefinition
				const definition = item.definitionExpression ||
				  (item.base && (getDatatypeLocalName(item.base) || `<${item.base}>`));
				if (!item.definitionRangeIssue && definition)
				  await add_one_compartment(listForCompartment, "DataTypeDefinition", definition, definition);

				// Annotation
				for(let an = 0; an < item.annotations.length; an++){
					  let annotation = item.annotations[an];
					  let annotationType = getBuiltInAnnotationShortName(annotation.p, ontology.annotationProperties);
					  let value = annotation.v;
					  let language = annotation.lang || "";
					  if(value !== null && annotationType !== null){
						await addCompartmentSubCompartments2(listForCompartment, "Annotation",[
							  {name:"AnnotationType",value:annotationType},
							  {name:"Value",value:value},
							  {name:"Language",value:language},
							])
					  }
				}
		}

		//DisjointClasses
		for (const item of preserveAnnotatedPairs("DisjointClasses",ontology.allDisjointClasses)) {
			// if (element_map[key]) {
				// console.error("Key already exists", key, element_map);
				// return;
			// }

			if(item.length > 2){
				elemType = await ElementTypes.findOneAsync({name: "DisjointClasses", diagramTypeId: diagram_type._id});
				if (!elemType) {
					throw new Error("No DisjointClasses type");
				}
				let elemStyle = elemType["styles"][0];
				let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

				let new_box_id = await Elements.insertAsync(object);
				element_map[new_box_id] = new_box_id;

				let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_box_id,
					element_type_id: elemType._id
				}
				await add_one_compartment(listForCompartment, "Label", "<<disjoint>>", "<<disjoint>>");
                await writeAxiomAnnotations(new_box_id,elemType,"DisjointClasses",item);

				let elemTypeLine = await ElementTypes.findOneAsync({name: "Line", diagramTypeId: diagram_type._id});
				if (!elemTypeLine) {
					throw new Error("No Line type");
				}

				elemStyle = elemTypeLine["styles"][0];
				line_layoutSettings = ( elemTypeLine.layoutSettings !== undefined) ?  elemTypeLine.layoutSettings : {};

				for (let c = 0; c < item.length; c++) {
				  if(classElementIdsV14[item[c]]){
					let object = await Create_New_OWLGrEd_Element(list, elemTypeLine, diagram_type, new_diagram_id, elemStyle, true, element_map[new_box_id], classElementIdsV14[item[c]], line_layoutSettings);

					let new_line_id = await Elements.insertAsync(object);
					element_map[new_line_id] = new_line_id;
				  } else {
					console.error("No Disjoint Class", item[c]);
				  }
				}
		  } else if(item.length === 2 && classElementIdsV14[item[0]] && classElementIdsV14[item[1]]){
			  // Disjoint
				elemType = await ElementTypes.findOneAsync({name: "Disjoint", diagramTypeId: diagram_type._id});
				if (!elemType) {
					throw new Error("No Disjoint type");
				}
			  elemStyle = elemType["styles"][0];
			  line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};

			  let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[item[0]], classElementIdsV14[item[1]], line_layoutSettings);

			  let new_line_id = await Elements.insertAsync(object);
			  element_map[new_line_id] = new_line_id;

			  let listForCompartment = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_line_id,
						element_type_id: elemType._id
			  }
			  await add_one_compartment(listForCompartment, "Label", "<<disjoint>>", "<<disjoint>>");
                await writeAxiomAnnotations(new_line_id,elemType,"DisjointClasses",item);
		  } else {
			  if(!classElementIdsV14[item[0]])console.error("No Disjoint Class", item[0]);
			  if(!classElementIdsV14[item[1]])console.error("No Disjoint Class", item[1]);
		  }
		}

		//EquivalentClasses
		for (const item of preserveAnnotatedPairs("EquivalentClasses",ontology.equivalentClasses)) {
			// Keys here are source-list indices, not global element IDs.
			// Do not drop an equivalence group because a different kind
			// happened to use the same lexical key.

			if(item.length > 2){
				elemType = await ElementTypes.findOneAsync({name: "EquivalentClasses", diagramTypeId: diagram_type._id});
				if (!elemType) {
					throw new Error("No EquivalentClasses type");
				}
				let elemStyle = elemType["styles"][0];
				let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, false)

				let new_box_id = await Elements.insertAsync(object);
				element_map[new_box_id] = new_box_id;

				let listForCompartment = {
					diagram_id: new_diagram_id,
					diagram_type_id: diagram_type._id,
					projectId: list.projectId,
					versionId: list.versionId,
					element_id: new_box_id,
					element_type_id: elemType._id
				}
				await add_one_compartment(listForCompartment, "Label", "<<equivalent>>", "<<equivalent>>");
                await writeAxiomAnnotations(new_box_id,elemType,"EquivalentClasses",item);

				let elemTypeLine = await ElementTypes.findOneAsync({name: "Line", diagramTypeId: diagram_type._id});
				if (!elemTypeLine) {
					throw new Error("No Line type");
				}

				elemStyle = elemTypeLine["styles"][0];
				line_layoutSettings = ( elemTypeLine.layoutSettings !== undefined) ?  elemTypeLine.layoutSettings : {};

				for (let c = 0; c < item.length; c++) {
				  if(classElementIdsV14[item[c]]){
					let object = await Create_New_OWLGrEd_Element(list, elemTypeLine, diagram_type, new_diagram_id, elemStyle, true, element_map[new_box_id], classElementIdsV14[item[c]], line_layoutSettings);

					let new_line_id = await Elements.insertAsync(object);
					element_map[new_line_id] = new_line_id;
				  } else {console.error("No Equivalent Class", item[c]);}
				}
		  } else if(item.length === 2 && classElementIdsV14[item[0]] && classElementIdsV14[item[1]]){
			  // Disjoint
				elemType = await ElementTypes.findOneAsync({name: "EquivalentClass", diagramTypeId: diagram_type._id});
				if (!elemType) {
					throw new Error("No EquivalentClass type");
				}

			  elemStyle = elemType["styles"][0];
			  line_layoutSettings = ( elemType.layoutSettings !== undefined) ?  elemType.layoutSettings : {};

			  let object = await Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, true, classElementIdsV14[item[0]], classElementIdsV14[item[1]], line_layoutSettings);

			  let new_line_id = await Elements.insertAsync(object);
			  element_map[new_line_id] = new_line_id;

			  let listForCompartment = {
						diagram_id: new_diagram_id,
						diagram_type_id: diagram_type._id,
						projectId: list.projectId,
						versionId: list.versionId,
						element_id: new_line_id,
						element_type_id: elemType._id
			  }
			  await add_one_compartment(listForCompartment, "Label", "<<equivalent>>", "<<equivalent>>");
                await writeAxiomAnnotations(new_line_id,elemType,"EquivalentClasses",item);
		  }else {
			  if(!classElementIdsV14[item[0]])console.error("No Equivalent Class", item[0]);
			  if(!classElementIdsV14[item[1]])console.error("No Equivalent Class", item[1]);
		  }
		}
            await Diagrams.insertAsync({...diagram_object, _id: new_diagram_id});
        } catch (importError) {
            // Remove all writes belonging to this import, including element logs.
            const scope = {diagramId: new_diagram_id, projectId: list.projectId, versionId: list.versionId};
            const cleanupErrors = [];
            for (const [collection, query] of [
                [Compartments, scope],
                [Elements, scope],
                [DiagramLogs, scope],
                [Diagrams, {_id: new_diagram_id, projectId: list.projectId, versionId: list.versionId}]
            ]) {
                try { await collection.removeAsync(query); }
                catch (error) { cleanupErrors.push(error); }
            }
            if (cleanupErrors.length) {
                throw new AggregateError([importError, ...cleanupErrors],
                    'OWLGrEd import failed and cleanup was incomplete; inspect orphan records');
            }
            throw importError;
        }
        return new_diagram_id;

	},


});

async function add_one_compartment_from_list(list, compartmentName, value_list, pref, cut_info, sort = true, isGroup = false) {
    const input = ( sort ) ? replace_newline(value_list.map(a => a.name).sort().join('\n')) : replace_newline(value_list.map(a => a.name).join('\n'));
    const length = value_list.length;
    let max_count = value_list.length;
    if ( compartmentName === 'ClassList' ||  compartmentName === 'Name' ) {
      const nList = value_list.map(a => a.shortName)
      await add_one_compartment(list, 'SchemaInformation', JSON.stringify(nList), JSON.stringify(nList));
    }
    if ( !list.compactClassView && compartmentName !== 'ClassList')
        cut_info.cut = false;
    if ( cut_info.cut ) {
        const values75 = value_list.filter(function(v){ return v.cnt > 0.75*cut_info.class_cnt; });
        const values50 = value_list.filter(function(v){ return v.cnt > 0.5*cut_info.class_cnt; });
        //const values10 = value_list.filter(function(v){ return v.cnt > 0.1*cut_info.class_cnt; });
        if ( values75.length > cut_info.max )
            max_count = values75.length;
        else if ( values50.length > cut_info.max )
            max_count = values50.length;
        //else if ( values10.length > cut_info.max )
        //    max_count = values10.length;
        else
            max_count = cut_info.max;

        if ( length - max_count < 3 )
            max_count = length;
    }

    if ( max_count < length ) {
        value_list = value_list.slice(0, max_count);
    }
    let value = ( sort ) ? replace_newline(value_list.map(a => `${pref}${a.name}`).sort().join('\n')) : replace_newline(value_list.map(a => `${pref}${a.name}`).join('\n'));
    if ( max_count < length )  value = `${value}\n...(${length-max_count})...`;

    if ( compartmentName === 'ClassList' && !isGroup ) { // ( compartmentName === 'ClassList' && value_list.length === 1 ) {
      value = '';
    }
    await add_one_compartment(list, compartmentName, input, value);
}

/*
function add_one_compartment_from_list(list, compartmentName, value_list, pref, proc, diagram_id, diagram_type_id, element_id, element_type_id, sort = true) {
    const input = ( sort ) ? replace_newline(value_list.map(a => a.name).sort().join('\n')) : replace_newline(value_list.map(a => a.name).join('\n'));
    const max_count = Math.round(value_list.length*proc/100);
    const length = value_list.length;
    if ( value_list.length < 3 || length-max_count === 1) proc = 100; // TODO šis ir lai nesanāk dīvaini
    if ( proc < 100 ) {
        value_list = value_list.slice(0, max_count);
    }
    let value = ( sort ) ? replace_newline(value_list.map(a => `${pref}${a.name}`).sort().join('\n')) : replace_newline(value_list.map(a => `${pref}${a.name}`).join('\n'));
    if ( proc < 100 )  value = `${value}\n...(${length-max_count})...`;

    add_one_compartment(list, compartmentName, input, value);
} */

async function add_one_compartment(list, compartmentName, input, value) {
	// console.log("add_one_compartment", list, compartmentName, input, value)
	let compartment_type = await CompartmentTypes.findOneAsync({elementTypeId: list.element_type_id, name:compartmentName});
	if (!compartment_type) {
		throw new Error('OWLGrEd missing compartment type: ' + compartmentName);
	}

	let style_obj = compartment_type["styles"][0];
	let style = style_obj["style"];

	let compart_obj = {diagramId: list.diagram_id,
						diagramTypeId: list.diagram_type_id,
						projectId: list.projectId,
						versionId: list.versionId,
						elementId: list.element_id,
						elementTypeId: list.element_type_id,
						compartmentTypeId: compartment_type._id,
						type: compartment_type["type"] || "text",
						style: style,
						styleId: style_obj["id"],
						isObjectRepresentation: false,
						index: compartment_type.index,
						input: input,
						value: value,
						valueLC: value,
					};

	await Compartments.insertAsync(compart_obj);
}

async function addCompartmentSubCompartments2(list, compartment_name, subcompartment_value_list) {
    var ct =  await CompartmentTypes.findOneAsync({name: compartment_name, elementTypeId: list.element_type_id});
		if (ct) {
		let prefix = ct["prefix"] || "";
		let sufix = ct["suffix"] || "";
      var c_to_create = {
                compartment: {
                  projectId: list.projectId,
                  versionId: list.versionId,

                  diagramId: list.diagram_id,
                  diagramTypeId: list.diagram_type_id,
                  elementTypeId: list.element_type_id,

                  compartmentTypeId: ct._id,
                  elementId: list.element_id,

                  index: ct.index,
                //???  input: input,
                //???  value: value,
                  subCompartments: {},
                  isObjectRepresentation: false,

                  style: ct.styles[0]["style"],
                  styleId: ct.styles[0]["id"],
                },
              };
      c_to_create["compartment"]["subCompartments"][compartment_name] = {};
      const root = c_to_create.compartment.subCompartments[compartment_name];
      const subtypes = ct.subCompartmentTypes;
      const nested = subtypes.find(child=>child.name === compartment_name && child.subCompartmentTypes?.length);
      const fields = nested ? (root[compartment_name] = {}) : root;

      if (ct.inputType.type === "custom") {
      // if (ct.inputType.type === "custom" && ct.inputType.templateName === "multiField") {
           var ct_comparts_indexes = await Compartments.find({compartmentTypeId: ct._id, elementId: list.element_id}, {sort: {index: 1}})
                                    .map(function(c) {return c.index; });
			// search for hole in the array of indexes
           for (var idx of ct_comparts_indexes) {
             if (idx > c_to_create.compartment.index) { break; };
             c_to_create.compartment.index += 1;
           }
		  }

      var sorted_sub_compart_types = _.sortBy(nested?.subCompartmentTypes ?? subtypes, function(sct) {return sct.index} );
      var value_array = [];

      _.each(sorted_sub_compart_types, function(sub_c) {
         fields[sub_c.name] = {};
        var sc_value = "";
        // var sc = _.find(subcompartment_value_list, function(s) {return s.name === sub_c.name});
        const sc = _.find(subcompartment_value_list, s => s.name === sub_c.name);

// Check for nested subCompartments
		if (sc) {
		  if (sc.subCompartments && Array.isArray(sc.subCompartments)) {
			// Nested subCompartments case (like "Keys")
			const nested_sorted = _.sortBy(sub_c.subCompartmentTypes, sct => sct.index);
			fields[sub_c.name] = {};

			const value_parts = [];

			nested_sorted.forEach(nested_sub => {
			  const nested_value = _.find(sc.subCompartments, ns => ns.name === nested_sub.name);
			  if (nested_value) {
				const transformer = nested_value.transformer || (v => v);
				let mapped_value;

				if (nested_sub.inputType.type === "checkbox") {
				  mapped_value = _.find(nested_sub.inputType.values, s => transformer(nested_value.value) === s.input)?.value;
				}
				if (typeof nested_value.input !== "undefined") mapped_value = nested_value.input;

				const built = buildCompartmentValue(nested_sub, transformer(nested_value.value), mapped_value);

				fields[sub_c.name][nested_sub.name] = {
				  input: transformer(nested_value.value),
				  value: built
				};

				if (built) {
				  value_parts.push(built);
				  value_parts.push(ct.concatStyle);
				}
			  }
			});

			if (value_parts.length) {
			  value_parts.pop();
			  const joined = value_parts.join("");
			  fields[sub_c.name]["value"] = joined;
			  fields[sub_c.name]["input"] = joined;
			  value_array.push(joined);
			  value_array.push(ct.concatStyle);
			}

          } else if (compartment_name==='Attributes' && sc.name==='Type' && sc.value==='') {
            fields[sub_c.name] = {input:'',value:''};
		  } else if (sc.name && (sc.value ||
		      (compartment_name === 'Values' && sc.name === 'Name' && sc.value === '') ||
              (compartment_name === 'Annotation' && sc.name === 'Value' && sc.value === ''))) {
			// Flat subCompartment (existing behavior)
			const transformer = sc.transformer || (v => v);
			let mapped_value;

			if (sub_c.inputType.type === "checkbox") {
			  mapped_value = _.find(sub_c.inputType.values, s => transformer(sc.value) === s.input)?.value;
			}
			if (typeof sc.input !== "undefined") mapped_value = sc.input;

			const sc_value = buildCompartmentValue(sub_c, transformer(sc.value), mapped_value);
			fields[sub_c.name] = {
			  input: transformer(sc.value),
			  value: sc_value
			};

			if (sc_value) {
			  value_array.push(sc_value);
			  value_array.push(ct.concatStyle);
			}
		  }
		} else {
          // THIS probably doesn't work
          sc_value = buildCompartmentValue(sub_c);
          fields[sub_c.name]["input"] = sc_value;
          fields[sub_c.name]["value"] = sc_value;
        };

        if (sc_value) {
          value_array.push(sc_value);
          value_array.push(ct["concatStyle"])
        };
      });
      value_array.pop();

      c_to_create["compartment"]["value"] = value_array.join("");
      c_to_create["compartment"]["input"] = c_to_create["compartment"]["value"];
	  c_to_create["compartment"]["value"] = value_array.join("");
	  if(!c_to_create["compartment"]["value"].startsWith(prefix)) c_to_create["compartment"]["value"] = prefix + c_to_create["compartment"]["value"];
	  if(!c_to_create["compartment"]["value"].endsWith(sufix)) c_to_create["compartment"]["value"] = c_to_create["compartment"]["value"] + sufix;
	  // c_to_create["compartment"]["value"] = prefix + value_array.join("") + sufix;
	  // console.log("c_to_create", c_to_create)
	  await Compartments.insertAsync(c_to_create.compartment);
    } else {
      throw new Error('OWLGrEd missing grouped compartment type: ' + compartment_name);
    }
  }

function replace_newline(str) {
	str = str || "";
	return str.replace(/\\n/g, "\n");
}

async function Create_New_OWLGrEd_Element(list, elemType, diagram_type, new_diagram_id, elemStyle, isLine, source, target, line_layoutSettings) {

  if (isLine) {
    let object = {diagramId: new_diagram_id,
				type: "Line",
				points: [0, 10, 10, 10],
				startElement: source,
				endElement: target,
				styleId: elemStyle["id"],
				style:{
					elementStyle: elemStyle.elementStyle,
					startShapeStyle: elemStyle.startShapeStyle,
					endShapeStyle: elemStyle.endShapeStyle,
					lineType: "Orthogonal",
				},
				layoutSettings: line_layoutSettings,
				elementTypeId: elemType._id,
				diagramTypeId: diagram_type._id,
				projectId: list.projectId,
				versionId: list.versionId,
			};
	return object
  } else {
	let object = {diagramId: new_diagram_id,
		type: "Box",
		location: {x: 10, y: 10, width: 5, height: 5},
		styleId: elemStyle["id"],
		style: elemStyle,
		elementTypeId: elemType._id,
		diagramTypeId: diagram_type._id,
		projectId: list.projectId,
		versionId: list.versionId,
	};
	return object
  }

};

// Returns a string like "0..n", "1..*", or "n..m"
function formatCardinalityRange(restriction) {
  // 1) Exact cardinality dominates (qualified preferred)
  const exact =
    (Number.isInteger(restriction.qualifiedCardinality) ? restriction.qualifiedCardinality : null) ??
    (Number.isInteger(restriction.cardinality) ? restriction.cardinality : null);

  if (exact !== null) {
    return exact;
  }

  // 2) Otherwise use min/max (qualified preferred)
  let min =
    (Number.isInteger(restriction.minQualifiedCardinality) ? restriction.minQualifiedCardinality : null) ??
    (Number.isInteger(restriction.minCardinality) ? restriction.minCardinality : null);

  let max =
    (Number.isInteger(restriction.maxQualifiedCardinality) ? restriction.maxQualifiedCardinality : null) ??
    (Number.isInteger(restriction.maxCardinality) ? restriction.maxCardinality : null);

  // 3) Existential-style fillers imply at least 1
  //    - someValuesFrom(C) ⇒ ∃R.C ⇒ min ≥ 1
  //    - hasValue(v)       ⇒ ∃R.{v} ⇒ min ≥ 1
  // if ((restriction.someValuesFrom || restriction.hasValue) && (min === null || min < 1)) {
    // min = 1;
  // }

  // 4) Defaults for missing bounds
  if (min === null) min = 0;
  const maxStr = (max === null) ? '*' : String(max);

  return `${min}..${maxStr}`;
  // return null;
}

const builtInDatatypePrefixes = {
  "http://www.w3.org/2000/01/rdf-schema#": [
    "Literal"
  ],
  "http://www.w3.org/2001/XMLSchema#": [
    "NCName", "NMTOKEN", "Name", "anyURI", "base64Binary", "boolean",
    "byte", "dateTime", "dateTimeStamp", "decimal", "double", "float",
    "hexBinary", "int", "integer", "language", "long", "negativeInteger",
    "nonNegativeInteger", "nonPositiveInteger", "normalizedString",
    "positiveInteger", "short", "string", "token", "unsignedByte",
    "unsignedInt", "unsignedLong", "unsignedShort", "date", "time"
  ],
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#": [
    "PlainLiteral", "XMLLiteral"
  ],
  "http://www.w3.org/2002/07/owl#": [
    "rational", "real"
  ]
};

function getDatatypeLocalName(iri) {
  if (!iri) return null;

  // Find which prefix matches
  for (const [prefix, names] of Object.entries(builtInDatatypePrefixes)) {
    if (iri.startsWith(prefix)) {
      const localName = iri.substring(prefix.length);
      if (names.includes(localName)) {
        return localName;
      }
    }
  }

  return null; // or iri if you prefer returning unchanged
}

// Short datatype names are reserved when reading an annotation property range.
const shortRangeDatatypeNames = new Set([
    ...Object.values(builtInDatatypePrefixes).flat(),
    'duration', 'ENTITY', 'ENTITIES', 'gDay', 'gMonth', 'gMonthDay', 'gYear',
    'gYearMonth', 'ID', 'IDREF', 'IDREFS', 'NMTOKENS', 'NOTATION', 'QName'
]);

// Annotation property endpoints can be any IRI, including a datatype or a
// resource outside the diagram's namespaces. Keep built-in aliases unambiguous.
function annotationPropertyEndpointName(iri, field, prefixes = {}) {
    if (typeof iri !== 'string' || !/^[a-z][a-z0-9+.-]*:[^\s<>{}"]+$/i.test(iri)) return null;
    const namespaces = {
        '': prefixes[''] || prefixes[':'] || '',
        rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
        rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
        owl: 'http://www.w3.org/2002/07/owl#',
        xsd: 'http://www.w3.org/2001/XMLSchema#',
        ...prefixes
    };
    for (const [prefix, base] of Object.entries(namespaces).sort((a, b) => b[1].length - a[1].length)) {
        if (!base || !iri.startsWith(base)) continue;
        const local = iri.slice(base.length);
        if (!/^[\p{L}\p{N}_][\p{L}\p{N}\p{M}_.-]*$/u.test(local)) continue;
        if (prefix && prefix !== ':') {
            if (/^(?:urn|file|mailto|tag|did)$/i.test(prefix) || prefix === '_') continue;
            return prefix + ':' + local;
        }
        const datatypeAlias = field === 'Range' && shortRangeDatatypeNames.has(local);
        return datatypeAlias || local === 'Thing' || local === 'Nothing' ? ':' + local : local;
    }
    return '<' + iri + '>';
}

// convert IRI to prefixed name ---
function iriToPrefixed(iri, prefixes = {}) {
  for (const [prefix, base] of Object.entries(prefixes)) {
    if (iri.startsWith(base)) {
      const local = iri.slice(base.length);

      // Rule 2: default prefix ("" or ":") → just the local name
      if (prefix === '' || prefix === ':') {
        return local || ':';
      }

      // Rule 1: normal prefix → prefix:localName
      return `${prefix}:${local}`;
    }
  }

  // Rule 3: prefix unknown → return full IRI
  return iri;
}

function buildCompartmentValue(compart_type, input, mapped_value, elemStyleId, compartStyleId) {

		//if there is no mapped values, then value <== input
		var value;
		if (mapped_value || mapped_value === "") {
			value = mapped_value;
		}

		else {
			if (input || input === "") {
				value = input;
			}
			else {
				// var default_value = compart_type["defaultValue"];
				var default_value = compart_type["defaultValue"];
				value = default_value;
			}
		}

		var prefix = compart_type["prefix"] || "";
		var suffix = compart_type["suffix"] || "";

		//adding the prefix and suffix to the value
		if (value) {
			value = prefix + value + suffix;
		}

		return value;
}

  async function setHorizontalLine(list, compartmentName){
	  	// console.log("add_one_compartment", list, compartmentName, input, value)
	let compartment_type = await CompartmentTypes.findOneAsync({elementTypeId: list.element_type_id, name:compartmentName});
	if (!compartment_type) {
		throw new Error('OWLGrEd missing compartment type: ' + compartmentName);
	}

	let style_obj = compartment_type["styles"][0];
	let style = style_obj["style"];
	style.visible = true;

	let compart_obj = {diagramId: list.diagram_id,
						diagramTypeId: list.diagram_type_id,
						projectId: list.projectId,
						versionId: list.versionId,
						elementId: list.element_id,
						elementTypeId: list.element_type_id,
						compartmentTypeId: compartment_type._id,
						type: compartment_type["type"] || "text",
						style: style,
						styleId: style_obj["id"],
						isObjectRepresentation: false,
						index: compartment_type.index,
						input: " ",
						value: " ",
						valueLC: " ",
					};

	await Compartments.insertAsync(compart_obj);
  }

function getBuiltInAnnotationShortName(iri, annotationProperties) {
  const map = {
    // RDFS annotation properties
    "http://www.w3.org/2000/01/rdf-schema#label": "label",
    "http://www.w3.org/2000/01/rdf-schema#comment": "comment",
    "http://www.w3.org/2000/01/rdf-schema#seeAlso": "seeAlso",
    "http://www.w3.org/2000/01/rdf-schema#isDefinedBy": "isDefinedBy",

    // OWL annotation properties
    "http://www.w3.org/2002/07/owl#versionInfo": "versionInfo",
    "http://www.w3.org/2002/07/owl#versionIRI": "versionIRI",
    "http://www.w3.org/2002/07/owl#priorVersion": "priorVersion",
    "http://www.w3.org/2002/07/owl#backwardCompatibleWith": "backwardCompatibleWith",
    "http://www.w3.org/2002/07/owl#incompatibleWith": "incompatibleWith",
    "http://www.w3.org/2002/07/owl#deprecated": "deprecated",
  };

  // Return short name if found, otherwise try to derive from IRI
  if (map[iri]) return map[iri];

  if(annotationProperties[iri]) return annotationProperties[iri].prefixed;

  return null;

  // Fallback: extract local name after '#' or last '/'
  // const cut = Math.max(iri.lastIndexOf('#'), iri.lastIndexOf('/'));
  // return cut >= 0 ? iri.slice(cut + 1) : iri;
}

function sameElements(a, b) {
  if (a.length !== b.length) return false;

  const counts = new Map();
  for (const x of a) counts.set(x, (counts.get(x) || 0) + 1);

  for (const x of b) {
    const n = counts.get(x);
    if (!n) return false;
    if (n === 1) counts.delete(x);
    else counts.set(x, n - 1);
  }
  return counts.size === 0;
}

function containsSameArrayAndRemove(target, listOfArrays) {
  const idx = listOfArrays.findIndex(arr => sameElements(target, arr));

  if (idx === -1) {
    return { found: false, list: listOfArrays.slice() }; // unchanged copy
  }

  const newList = listOfArrays.slice();
  newList.splice(idx, 1); // remove matched array
  return { found: true, list: newList };
}


function getLocalName(iri) {
  if (!iri) return "";
  return iri.split("#").pop().split("/").pop();
}


function buildColumns(dataProperties = [], objectProperties = [], ontology = {}) {
  const columns = [
    {
      id: "IRI",
      name: "IRI",
      kind: "iri",
    },
  ];

  for (const propertyIri of dataProperties) {
    const property = ontology.dataProperties?.[propertyIri];

    if (!property) continue;

    columns.push({
      id: property.iri,
      name: property.prefixed || property.label || getLocalName(property.iri),
      kind: "data",
    });
  }

  for (const propertyIri of objectProperties) {
    const property = ontology.objectProperties?.[propertyIri];

    if (!property) continue;

    const firstRangeIri = property.range?.[0];

    columns.push({
      id: property.iri,
      name: property.prefixed || property.label || getLocalName(property.iri),
      kind: "object",
      targetClassName: getLocalName(firstRangeIri),
    });
  }

  return columns;
}

function buildRows(itemList = [], columns = []) {
  return itemList.map(item => {
    const cells = columns.map(column => {
      if (column.kind === "iri") {
        return {
          id: column.id,
          columnKind: column.kind,
          value: item.prefixed || getLocalName(item.iri),
		  name: column.name,
        };
      }

      if (column.kind === "data") {
        const fact = item.dataFacts?.find(f => f.p === column.id && !f.negative);

        return {
          id: column.id,
          columnKind: column.kind,
          value: fact?.value || "",
		  name: column.name,
        };
      }

      if (column.kind === "object") {
        const fact = item.objFacts?.find(f => f.p === column.id && !f.negative);

        return {
          id: column.id,
          columnKind: column.kind,
          value: fact ? getLocalName(fact.object) : "",
		  name: column.name,
        };
      }

      return {
        id: column.id,
        columnKind: column.kind,
        value: "",
		name: column.name,
      };
    });

    return { cells };
  });
}


function makeTextTable(columns = [], rows = []) {
  const VERTICAL = "\u2502";   // │
  const HORIZONTAL = "\u2500"; // ─
  const CROSS = "\u253C";      // ┼

  const headerValues = columns.map(column => column.name);

  const rowValues = rows.map(row => {
    return columns.map(column => {
      const cell = row.cells.find(c => c.id === column.id);
      return cell?.value ?? "";
    });
  });

  const allValues = [headerValues, ...rowValues];

  const columnWidths = columns.map((_, columnIndex) => {
    return Math.max(
      ...allValues.map(row => String(row[columnIndex] ?? "").length)
    );
  });

  function padValue(value, columnIndex) {
    return String(value ?? "").padEnd(columnWidths[columnIndex], " ");
  }

  function makeLine(values) {
    return values
      .map((value, index) => padValue(value, index))
      .join(` ${VERTICAL} `);
  }

  const headerLine = makeLine(headerValues);

  const horizontalLine = columnWidths
    .map(width => HORIZONTAL.repeat(width))
    .join(`${HORIZONTAL}${CROSS}${HORIZONTAL}`);

  const dataLines = rowValues.map(makeLine);

  const lines = [
    headerLine,
    horizontalLine,
    ...dataLines,
  ];

  return Object.fromEntries(
    lines.map((line, index) => [index, line])
  );
}

function transformProperties(data, prefixes) {
  const defaultPrefix = prefixes[""] || "";

  return data
    .map(propertyFields => {
      const nameField = propertyFields.find(field => field.name === "Name");

      if (!nameField || !nameField.value) {
        return null;
      }

      const name = nameField.value.trim();

      // If name has prefix, use only the local part
      // Example: ex:studentName -> studentName
      const localName = name.includes(":")
        ? name.split(":").slice(1).join(":")
        : name;

      return defaultPrefix + localName;
    })
    .filter(Boolean);
}

function projectClassifierViews(ontology, views, settings) {
  const classes = new Set(views.filter(view => view.mode.startsWith('Individual enumeration')).map(view => view.iri));
  const datatypes = new Set(views.filter(view => view.mode === 'Datatype enumeration (DataOneOf)').map(view => view.iri));
  if (!views.length) return {classes, datatypes};

  const hide = new Map();
  const schemes = new Map();
  const distinct = [];
  const skos = 'http://www.w3.org/2004/02/skos/core#';
  const coveredProperties = new Set();
  const showObjectProperties = settings?.showObjectProperties !== false;
  const represent = (iri, type) => {
    if (!hide.has(iri)) hide.set(iri, new Set());
    hide.get(iri).add(type);
  };

  for (const view of views) {
    if (datatypes.has(view.iri)) continue;
    const members = new Set(view.values);
    if (view.scheme) {
      schemes.set(view.scheme, members);
      represent(view.scheme, skos + 'ConceptScheme');
    }
    for (const member of members) {
      if (view.scheme) represent(member, skos + 'Concept');
      if (classes.has(view.iri)) represent(member, view.iri);
    }
    if (view.different) distinct.push(members);
    if (!showObjectProperties) continue;
    for (const {property, domain, restriction} of view.uses ?? []) {
      if (coveredProperties.has(property) || classes.has(domain) ||
          !addClassifierAttribute(ontology, property, domain, view.iri, settings)) continue;
      coveredProperties.add(property);
      const cls = ontology.classes[domain];
      const expression = cls.superClassBlankExpressions?.[restriction];
      if (expression && cls.superClasses) {
        cls.superClasses = cls.superClasses.filter(row => row[0]?.value !== expression);
      }
    }
  }

  // Preserve unrelated property definitions and their chosen representation.
  for (const [iri, property] of Object.entries(ontology.objectProperties)) {
    if (!showObjectProperties || coveredProperties.has(iri) || property.domain?.length !== 1 ||
        classes.has(property.domain[0]) || property.range?.length !== 1 ||
        !classes.has(property.range[0])) continue;
    if (addClassifierAttribute(ontology, iri, property.domain[0], property.range[0], settings)) {
      coveredProperties.add(iri);
    }
  }
  for (const iri of coveredProperties) delete ontology.objectProperties[iri];

  // Membership and distinctness represented by a classifier do not need
  // separate individual boxes or links. Keep members used in other facts.
  const keep = new Set();
  ontology.objectPropertyAssertions = (ontology.objectPropertyAssertions ?? []).filter(assertion => {
    if (assertion.iri === skos + 'inScheme' && !assertion.negative &&
        schemes.get(assertion.target)?.has(assertion.source)) return false;
    keep.add(assertion.source);
    keep.add(assertion.target);
    return true;
  });
  ontology.allDifferent = (ontology.allDifferent ?? []).filter(group =>
    !distinct.some(members => group.every(iri => members.has(iri))));
  for (const group of [...ontology.allDifferent, ...(ontology.sameAsIndivids ?? [])]) {
    for (const iri of group) keep.add(iri);
  }

  const isRepresented = (individual, iri) => {
    const represented = hide.get(iri);
    return represented && !keep.has(iri) && !individual.label &&
      !individual.annotations?.length && !individual.dataFacts?.length &&
      individual.types?.every(type => represented.has(type)) !== false;
  };
  const representedNames = new Set();
  for (const [iri, individual] of Object.entries(ontology.individuals)) {
    if (!isRepresented(individual, iri)) continue;
    representedNames.add(individual.prefixed);
    delete ontology.individuals[iri];
  }
  for (const cls of Object.values(ontology.classes)) {
    if (cls.individuals?.length) {
      cls.individuals = cls.individuals.filter(row => !representedNames.has(row[0]?.input));
    }
  }
  for (const [iri, individuals] of Object.entries(ontology.individualList ?? {})) {
    const remaining = individuals.filter(individual => !isRepresented(individual, individual.iri));
    if (remaining.length) ontology.individualList[iri] = remaining;
    else delete ontology.individualList[iri];
  }
  return {classes, datatypes};
}

function addClassifierAttribute(ontology, iri, domainIri, classifierIri, settings) {
  const property = ontology.objectProperties[iri];
  const domain = ontology.classes[domainIri];
  if (!property || !domain || property.domain?.length !== 1 || property.range?.length !== 1 ||
      property.Qualifiers?.length || property.inverseOf?.length || property.propertyChains?.length ||
      Object.entries(property.characteristics ?? {}).some(([key, value]) => key !== 'FunctionalProperty' && value)) return false;
  domain.dataProperties ||= [];
  const name = property.prefixed || iriToPrefixed(iri, ontology.prefixes);
  if (!domain.dataProperties.some(row => Array.isArray(row) && row[0]?.value === name)) {
    domain.dataProperties.push([
      {name: 'Name', value: name},
      {name: 'Type', value: iriToPrefixed(classifierIri, ontology.prefixes)},
      {name: 'Multiplicity', value: property.multiplicity || ''},
      {name: 'Annotation', input: '', value: JSON.stringify(settings?.showObjectPropertyAnnotations === false ? [] : property.annotations ?? [])},
      {name: 'IsFunctional', value: String(Boolean(property.FunctionalProperty ?? property.characteristics?.FunctionalProperty))},
      {name: 'EquivalentProperties', input: '', value: JSON.stringify(property.equivalentProperties ?? [])},
      {name: 'SuperProperties', input: '', value: JSON.stringify(property.superProperties ?? [])},
      {name: 'DisjointProperties', input: '', value: JSON.stringify(property.disjointProperties ?? [])}
    ]);
  }
  return true;
}
