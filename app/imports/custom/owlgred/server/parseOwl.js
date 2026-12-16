// In server-only code 
import * as $rdf from 'rdflib';

const RDF  = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
const RDFS = "http://www.w3.org/2000/01/rdf-schema#";
const OWL  = "http://www.w3.org/2002/07/owl#";
const XSD  = "http://www.w3.org/2001/XMLSchema#";


Meteor.methods({
  parseOwlTurtle(turtleText) {
    const store = $rdf.graph();
    const baseURI = 'http://example.org#';

    $rdf.parse(turtleText, store, baseURI, 'text/turtle');

    const result = $rdf.serialize(null, store, baseURI, 'application/rdf+xml');
    return result;
  },

  declareOwlClass() {
    const store = $rdf.graph();

    // Namespaces
    const EX = $rdf.Namespace('http://example.org/');
    const OWL = $rdf.Namespace('http://www.w3.org/2002/07/owl#');
    const RDF = $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#');

    // Add OWL class declaration
    store.add(EX('MyClass'), RDF('type'), OWL('Class'));

    // Serialize to Turtle
    const turtle = $rdf.serialize(null, store, 'http://example.org/', 'text/turtle');
	// const rdfxml = $rdf.serialize(null, store, 'http://example.org/', 'application/rdf+xml');
	// const ntriples = $rdf.serialize(null, store, 'http://example.org/', 'application/n-triples');
	// const n3 = $rdf.serialize(null, store, 'http://example.org/', 'text/n3');
	// const jsonld = $rdf.serialize(null, store, 'http://example.org/', 'application/ld+json');

    return turtle;
  },

  generateOwlRDFLib(onto, namespaceTable, format = 'text/turtle') {

	  const store = $rdf.graph();
    const anonymousIndividuals = new Map();
    const individualTerm = identifier => {
      if (!identifier?.startsWith('_:')) return $rdf.sym(identifier);
      if (!anonymousIndividuals.has(identifier)) anonymousIndividuals.set(identifier, $rdf.blankNode());
      return anonymousIndividuals.get(identifier);
    };


    store.namespaces = {
      rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
      owl: 'http://www.w3.org/2002/07/owl#',
      rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
    };
    let BASE;
     for (const key of Object.keys(namespaceTable)){
      if(key === ":") {
		store.namespaces[""] = namespaceTable[key];
		BASE = namespaceTable[key];
		// BASE = $rdf.Namespace(namespaceTable[key]);
	  }
      else store.namespaces[key] = namespaceTable[key]
    }

	  const ns = {
		rdf: $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#'),
		rdfs: $rdf.Namespace('http://www.w3.org/2000/01/rdf-schema#'),
		owl: $rdf.Namespace('http://www.w3.org/2002/07/owl#'),
	  };

	  const annotationPropertyTypes = {
		"rdfs:label": ns.rdfs('label'),
		"rdfs:comment": ns.rdfs('comment'),
		"rdfs:seeAlso": ns.rdfs('seeAlso'),
		"rdfs:isDefinedBy": ns.rdfs('isDefinedBy'),
		"owl:versionInfo": ns.owl('versionInfo'),
		"owl:deprecated": ns.owl('deprecated'),
		"owl:priorVersion": ns.owl('priorVersion'),
		"owl:backwardCompatibleWith": ns.owl('backwardCompatibleWith'),
		"owl:incompatibleWith": ns.owl('incompatibleWith'),
		"dc:title": $rdf.sym('http://purl.org/dc/elements/1.1/title'),
		"dc:creator": $rdf.sym('http://purl.org/dc/elements/1.1/creator'),
		"dc:description": $rdf.sym('http://purl.org/dc/elements/1.1/description'),
		"skos:definition": $rdf.sym('http://www.w3.org/2004/02/skos/core#definition'),
		"skos:altLabel": $rdf.sym('http://www.w3.org/2004/02/skos/core#altLabel'),
		"skos:prefLabel": $rdf.sym('http://www.w3.org/2004/02/skos/core#prefLabel'),
		"owl:annotatedSource": ns.owl('annotatedSource'),
		"owl:annotatedProperty": ns.owl('annotatedProperty'),
		"owl:annotatedTarget": ns.owl('annotatedTarget'),
		"rdf:reifies": ns.rdf('reifies')
	  };

	  const { Ontology, Class, DataType, AnnotationProperty, ObjectProperty, NamedIndividual } = onto;



    const add = (subject, predicate, object) => store.add(subject, $rdf.sym(predicate), object);
    const list = members => makeList($rdf, store, members);
    const cardinalityLiteral = value => $rdf.literal(String(value), $rdf.sym(XSD + "nonNegativeInteger"));
    const expressionTerm = expression => classExpressionAstToRdflib($rdf, store, expression, expressionOptions).term;
    const dataTerm = expression => {
      const {rangeTerm, statements} = dataRangeAstToRdflib(expression, namespaceTable);
      for (const {subject, predicate, object} of statements) store.add(subject, predicate, object);
      return rangeTerm;
    };
    const dataProperties = new Set(onto.DataProperty);
    const expressionOptions = {
      prefixes: namespaceTable,
      individualTerm,
      isObjectProperty: iri => !dataProperties.has(iri)
    };

    function classTerm(operand) {
      if (operand?.Expression) return expressionTerm(operand.Expression);
      if (typeof operand?.IRI === "string") return $rdf.sym(operand.IRI);
      if (!operand?.type) return null;
      const restrictionType = operand.type.match(/^(Object|Data)(Min|Max|Exact)Cardinality$/);
      const quantifier = {ObjectSomeValuesFrom: "someValuesFrom", ObjectAllValuesFrom: "allValuesFrom"}[operand.type];

      if (operand.type === "ObjectUnionOf" || operand.type === "ObjectComplementOf") {
        const value = operand.type === "ObjectUnionOf"
          ? list(operand.axiom.map(classTerm)) : classTerm(operand.axiom);
        if (!value) return null;
        const result = $rdf.blankNode();
        add(result, RDF + "type", $rdf.sym(OWL + "Class"));
        add(result, OWL + (operand.type === "ObjectUnionOf" ? "unionOf" : "complementOf"), value);
        return result;
      }

      if (!restrictionType && !quantifier) return null;
      const [count, property, filler, inverse] = restrictionType ? operand.axiom : [null, ...operand.axiom];
      const propertyTerm = property?.axiom?.type === "ObjectInverseOf" ? property.axiom.axiom : property;
      if (!propertyTerm?.IRI) return null;
      const propertyNode = $rdf.sym(propertyTerm.IRI);
      const inverseFlag = inverse ?? property?.inverseOf;
      const isInverse = propertyTerm !== property || inverseFlag === true || inverseFlag === "true";
      const isData = restrictionType?.[1] === "Data";
      const hasFiller = !!(filler?.IRI || filler?.Expression || filler?.type);
      const dataFiller = filler?.IRI ?? filler?.Expression ?? filler?.type;
      const target = hasFiller && (isData
        ? typeof dataFiller === "string" ? $rdf.sym(dataFiller) : dataTerm(dataFiller)
        : classTerm(filler));
      if ((hasFiller || quantifier) && !target) return null;

      const result = $rdf.blankNode();
      add(result, RDF + "type", $rdf.sym(OWL + "Restriction"));
      const onProperty = isInverse ? $rdf.blankNode() : propertyNode;
      if (isInverse) add(onProperty, OWL + "inverseOf", propertyNode);
      add(result, OWL + "onProperty", onProperty);
      if (quantifier) {
        add(result, OWL + quantifier, target);
      } else {
        const [, , bound] = restrictionType;
        const predicate = {
          Min: target ? "minQualifiedCardinality" : "minCardinality",
          Max: target ? "maxQualifiedCardinality" : "maxCardinality",
          Exact: target ? "qualifiedCardinality" : "cardinality"
        }[bound];
        add(result, OWL + predicate, cardinalityLiteral(count.Number));
        if (target) add(result, OWL + (isData ? "onDataRange" : "onClass"), target);
      }
      return result;
    }

    const graphicalAnnotations = [];
    function writeAnnotatedGraphicalAxiom(axiom) {
      if (axiom?.connectedAnnotation===true) {
        const [predicate,subject,object,suffix] = axiom.axiom;
        const property = annotationPropertyTypes[predicate.axiomSymbol] || $rdf.sym(predicate.axiomSymbol);
        const value = object.IRI ? individualTerm(object.IRI) :
          $rdf.literal(object.value,suffix?.language || (object.type ? $rdf.sym(object.type) : undefined));
        store.add(individualTerm(subject.IRI),property,value);
        return true;
      }
      if (!axiom?.annotations?.length) return false;
      const operands = axiom.axiom;
      const writeRows = subject => {
        for (const {axiomSymbol,axiom: value,datatype,language} of axiom.annotations) {
          const object = makeQualifierLiteral_RDFlib($rdf, {...value, type: datatype, language}, individualTerm);
          const property = annotationPropertyTypes[axiomSymbol] || $rdf.sym(axiomSymbol);
          store.add(subject,property,object);
        }
      };
      const triple = (subject,predicate,object) => {
        add(subject,predicate,object);
        graphicalAnnotations.push(() => {
          const annotation = $rdf.blankNode();
          add(annotation,RDF+'type',$rdf.sym(OWL+'Axiom'));
          add(annotation,OWL+'annotatedSource',subject);
          add(annotation,OWL+'annotatedProperty',$rdf.sym(predicate));
          add(annotation,OWL+'annotatedTarget',object);
          writeRows(annotation);
        });
      };
      const group = (type,members) => {
        const node = $rdf.blankNode();
        add(node,RDF+'type',$rdf.sym(OWL+type));
        add(node,OWL+'members',list(members));
        graphicalAnnotations.push(() => writeRows(node));
      };
      const type = axiom.type;
      if (type === 'SubClassOf') triple(classTerm(operands[0]),RDFS+'subClassOf',classTerm(operands[1]));
      else if (type === 'EquivalentClasses' || type === 'DisjointClasses') {
        const members = operands.map(classTerm);
        if (type === 'DisjointClasses' && members.length > 2) group('AllDisjointClasses',members);
        else for (let i=1;i<members.length;i++) triple(members[i-1],
          OWL+(type === 'DisjointClasses' ? 'disjointWith' : 'equivalentClass'),members[i]);
      } else if (type === 'SameIndividual' || type === 'SameAsIndivids' ||
          type === 'DifferentIndividuals' || type === 'DifferentIndivids') {
        const members = operands.map(item=>individualTerm(item.IRI));
        const different = type.startsWith('Different');
        if (different && members.length > 2) group('AllDifferent',members);
        else for (let i=1;i<members.length;i++) triple(members[i-1],
          OWL+(different ? 'differentFrom' : 'sameAs'),members[i]);
      } else if (type === 'ClassAssertion') triple(individualTerm(operands[1].IRI),RDF+'type',classTerm(operands[0]));
      else if (type === 'SubObjectPropertyOf') triple($rdf.sym(operands[0].IRI),RDFS+'subPropertyOf',$rdf.sym(operands[1].IRI));
      else if (type === 'ObjectPropertyAssertion') triple(individualTerm(operands[1].IRI),operands[0].IRI,
        individualTerm(operands[2].IRI));
      else if (type === 'NegativeObjectPropertyAssertion') {
        const node = $rdf.blankNode();
        add(node,RDF+'type',$rdf.sym(OWL+'NegativePropertyAssertion'));
        add(node,OWL+'sourceIndividual',individualTerm(operands[1].IRI));
        add(node,OWL+'assertionProperty',$rdf.sym(operands[0].IRI));
        add(node,OWL+'targetIndividual',individualTerm(operands[2].IRI));
        graphicalAnnotations.push(() => writeRows(node));
      } else return false;
      return true;
    }

    function writeClassAxiom(type, operands) {
      const predicate = {
        EquivalentClasses: OWL + "equivalentClass",
        DisjointClasses: OWL + "disjointWith",
        SubClassOf: RDFS + "subClassOf"
      }[type];
      // On a class box, the list in the second argument is a list of
      // individual rows. A separate group symbol uses a flat operand list.
      if (!Array.isArray(operands)) {
        const subject = classTerm(operands);
        const object = classTerm(operands.type === "ObjectComplementOf"
          ? {type: operands.type, axiom: operands.axiom} : operands.axiom);
        if (subject && object) add(subject, predicate, object);
      } else if (Array.isArray(operands[1])) {
        if (!operands[1].length) return;
        const subject = classTerm(operands[0]);
        if (!subject) return;
        for (const operand of operands[1]) {
          const object = classTerm(operand);
          if (object) add(subject, predicate, object);
        }
      } else if (operands.length >= 2 && operands.every(operand => operand?.IRI || operand?.Expression || operand?.type)) {
        const members = operands.map(classTerm);
        if (!members.every(Boolean)) return;
        if (type === "DisjointClasses" && members.length > 2) {
          const group = $rdf.blankNode();
          add(group, RDF + "type", $rdf.sym(OWL + "AllDisjointClasses"));
          add(group, OWL + "members", list(members));
        } else {
          for (const member of members.slice(1)) add(members[0], predicate, member);
        }
      }
    }


	  const addTriple = (s, p, o) => store.add(individualTerm(s), $rdf.sym(p), individualTerm(o));
	  for (const key of Object.keys(Ontology)) {
		if(key === "iri"){
			addTriple(Ontology[key], ns.rdf('type').uri, ns.owl('Ontology').uri);
		} else {
		  for (const onto of Object.keys(Ontology[key])) {
			const ax = Ontology[key][onto];
			if(ax.type === "Annotation"){
				let subj = $rdf.namedNode(namespaceTable[":"])
				let annotationType = annotationPropertyTypes[ax.axiom[0]?.axiomSymbol] || $rdf.sym(ax.axiom[0]?.axiomSymbol);
				let annotationValue = ax.axiom[1]?.value;
				let annotationLanguage = ax.axiom[2]?.language;
				// if(annotationLanguage) annotationValue = annotationValue + "@" + annotationLanguage;
				const objLanguage = ax.axiom[2]?.language;
				  if (subj && annotationType && annotationValue) {
					 if (objLanguage) {
						store.add(subj, annotationType, $rdf.literal(annotationValue, objLanguage));
					  } else {
						store.add(subj, annotationType, $rdf.literal(annotationValue));
					  }
				  }
			} else if(ax.type === "AnnotationAssertion") {
				if(typeof ax.axiom[1].IRI !== "undefined" && typeof ax.axiom[2].value !== "undefined"){
				  const subj = ax.axiom[1].IRI;
				  const pred = annotationPropertyTypes[ax.axiom[0]?.axiomSymbol] || $rdf.sym(ax.axiom[0]?.axiomSymbol);
				  let obj = ax.axiom[2].value;
				  const objLanguage = ax.axiom[3]?.language;
				  if (subj && pred && obj) {
					 if (objLanguage) {
						store.add(subj, pred, $rdf.literal(obj, objLanguage));
					  } else {
						store.add(subj, pred, $rdf.literal(obj));
					  }
				  }
				}
			 }
		  }
		}
	  }
	  for (const key of Object.keys(Class)) {
		for (const clazz of Object.keys(Class[key])) {
		  const ax = Class[key][clazz];
          if (writeAnnotatedGraphicalAxiom(ax)) continue;
		  if (ax.type === "Declaration" && ax.axiom.type === "Class" && ax.axiom.axiom.IRI) {
			addTriple(ax.axiom.axiom.IRI, ns.rdf('type').uri, ns.owl('Class').uri);
		  }else if (ax.type === "Declaration" && ax.axiom.type === "DataProperty") {
			addTriple(ax.axiom.axiom.IRI, ns.rdf('type').uri, ns.owl('DatatypeProperty').uri);
		  }else if (ax.type === "Declaration" && ax.axiom.type === "ObjectProperty") {
			addTriple(ax.axiom.axiom.IRI, ns.rdf('type').uri, ns.owl('ObjectProperty').uri);
		  }else if (ax.type === "DataPropertyDomain" || ax.type === "ObjectPropertyDomain") {
			  const attrIRI = ax.axiom[0].IRI;
			  let classIRI = ax.axiom[1].IRI;
			  if(classIRI) classIRI = $rdf.sym(classIRI);
			  else if(ax.axiom[1].Expression){
				  const dataPropertySet = new Set(onto.DataProperty);
				  const { term: exprTerm } = classExpressionAstToRdflib(
					$rdf,
					store,
					ax.axiom[1].Expression,
					{
						prefixes: namespaceTable,
						individualTerm,
						isObjectProperty: (propIri) => !dataPropertySet.has(propIri),
					}
				);
				classIRI = exprTerm;
			  }
  
			  if(attrIRI && classIRI) store.add($rdf.sym(attrIRI), $rdf.sym(ns.rdfs('domain').uri), classIRI);
		  } else if (ax.type === "DataPropertyRange" || ax.type === "ObjectPropertyRange") {
			  const attrIRI = ax.axiom[0].IRI;
			  const classIRI = ax.axiom[1].IRI;
			  if(classIRI !== null && attrIRI !== null && typeof classIRI === "string"){
				 addTriple(attrIRI, ns.rdfs('range').uri, classIRI);
			  } else if(classIRI !== null && attrIRI !== null && typeof classIRI === "object"){
					const statements = buildDataPropertyRangeStatements(attrIRI, classIRI, namespaceTable);
					for (const st of statements) store.add(st.subject, st.predicate, st.object); 
			  }


		  }else if (ax.type === "FunctionalDataProperty" || ax.type === "FunctionalObjectProperty") {
			if(ax.axiom.IRI)addTriple(ax.axiom.IRI, ns.rdf('type').uri, ns.owl('FunctionalProperty').uri);
		  } else if (["EquivalentDataProperties", "DisjointDataProperties", "SubDataPropertyOf", "EquivalentObjectProperties", "DisjointObjectProperties", "SubObjectPropertyOf"].includes(ax.type)) {
			  if (ax.axiom.length >= 2) {
				  const predMap = {
					  EquivalentDataProperties: ns.owl('equivalentProperty').uri,
					  DisjointDataProperties: ns.owl('propertyDisjointWith').uri,
					  SubDataPropertyOf: ns.rdfs('subPropertyOf').uri
					};

				  const base = ax.axiom[0].IRI;
				 
				  for (let i = 1; i < ax.axiom.length; i++) {
					if(ax.axiom[i].length > 0){
						 for (let j = 0; j < ax.axiom[i].length; j++) {
							 if(base && ax.axiom[i][j].IRI) addTriple(base, predMap[ax.type] ,ax.axiom[i][j].IRI);
						 }
					}
					
					else if(base && ax.axiom[i].IRI) addTriple(base, predMap[ax.type] ,ax.axiom[i].IRI);
				  }
				}

          } else if (["EquivalentClasses", "DisjointClasses", "SubClassOf"].includes(ax.type)) {
            writeClassAxiom(ax.type, ax.axiom);
		  } else if (ax.type === "AnnotationAssertion") {
			if(ax.axiom?.[4]?.axiom){
				  addAnnotationAssertionWithAxiomAnnotations(store, ax, individualTerm)
			}
			if((typeof ax.axiom[1].IRI !== "undefined" ||typeof ax.axiom[1].Expression !== "undefined") && typeof ax.axiom[2].value !== "undefined"){
			  
			  const pred = annotationPropertyTypes[ax.axiom[0]?.axiomSymbol] || $rdf.sym(ax.axiom[0]?.axiomSymbol);
			  let obj = ax.axiom[2].value;
			  if(pred && obj){
				  let subj = ax.axiom[1].IRI;
				  if(subj) subj = $rdf.sym(subj);
				  else if(ax.axiom[1].Expression){
					  const dataPropertySet = new Set(onto.DataProperty);
					  const { term: exprTerm } = classExpressionAstToRdflib(
						$rdf,
						store,
						ax.axiom[1].Expression,
						{
							prefixes: namespaceTable,
							individualTerm,
							isObjectProperty: (propIri) => !dataPropertySet.has(propIri),
						}
					);
					subj = exprTerm;
				  }
				  
				  const objLanguage = ax.axiom[3]?.language;
				  // if(objLanguage) obj = obj + "@" + objLanguage;
				  if (subj) {
					  if (objLanguage) {
						store.add(subj, pred, $rdf.literal(obj, objLanguage));
					  } else {
						store.add(subj, pred, $rdf.literal(obj));
					  }
				  }
			  }
			}
		  } else if (ax.type === "HasKey") {

			  const RDF = $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#');
			  const OWL = $rdf.Namespace('http://www.w3.org/2002/07/owl#');
			  const cls = ax.axiom[0];
			  const propsBox = ax.axiom[1];

			  if (!cls?.IRI && !cls?.Expression) throw new Error('HasKey: missing class IRI');
			  if (!propsBox || !Array.isArray(propsBox.axiom) || propsBox.axiom.length === 0) {
				throw new Error('HasKey: properties list is empty');
			  }

              const classNode = classTerm(cls);

			  // Build the list members: either a named node, or a bnode with owl:inverseOf
			  const members = propsBox.axiom.map(p => {
				if (p.inverseOf === true || p.inverseOf === "true") {
				  const inv = $rdf.blankNode();
				  store.add(inv, OWL('inverseOf'), $rdf.namedNode(p.IRI));
				  return inv;
				} else {
				  return $rdf.namedNode(p.IRI);
				}
			  });

			  // Single RDF list with all property expressions
			  const keyList = new $rdf.Collection(members);

			  // :Class owl:hasKey ( ... )
			  store.add(classNode, OWL('hasKey'), keyList);

		  }
		}
	  }

	  for (const key of Object.keys(DataType)) {
		for (const d of Object.keys(DataType[key])) {
		  const ax = DataType[key][d];
		  if (ax.type === "Declaration" && ax.axiom.type === "Datatype") {
			addTriple(ax.axiom.axiom.IRI, ns.rdf('type').uri, ns.rdfs('Datatype').uri);
		  }else if (ax.type === "AnnotationAssertion") {
			if(typeof ax.axiom[1].IRI !== "undefined" && typeof ax.axiom[2].value !== "undefined"){
			  const subj = ax.axiom[1].IRI;
			  const pred = annotationPropertyTypes[ax.axiom[0]?.axiomSymbol] || $rdf.sym(ax.axiom[0]?.axiomSymbol);
			  let obj = ax.axiom[2].value;
			  const objLanguage = ax.axiom[3]?.language;
			  if (subj && pred && obj) {
				 if (objLanguage) {
					store.add(subj, pred, $rdf.literal(obj, objLanguage));
				  } else {
					store.add(subj, pred, $rdf.literal(obj));
				  }
			  }
			}
		 
		  } else if (ax.type === "DataTypeDefinition") {
				const dt = ax.axiom?.[0]?.IRI;
				const definition = ax.axiom?.[1]?.type;

				if (!dt || !definition) {throw new Error("DataTypeDefinition: incomplete axiom");}

				if (typeof definition === "string") {
					store.add($rdf.sym(dt), ns.owl("equivalentClass"), $rdf.sym(definition));
				} else {
					const { rangeTerm, statements } = dataRangeAstToRdflib(definition, namespaceTable);

					for (const st of statements) {
						store.add(st.subject, st.predicate, st.object);
					}

					store.add($rdf.sym(dt), ns.owl("equivalentClass"), rangeTerm);
				}
		  }
		}
	  }

	  for (const key of Object.keys(AnnotationProperty)) {
		for (const p of Object.keys(AnnotationProperty[key])) {
		  const ax = AnnotationProperty[key][p];
		  if (ax.type === "Declaration" && ax.axiom.type === "AnnotationProperty") {
        addTriple(ax.axiom.axiom.IRI, ns.rdf('type').uri, ns.owl('AnnotationProperty').uri);
		  } else if(ax.type === "AnnotationPropertyDomain" || ax.type === "AnnotationPropertyRange"){
		  if(typeof ax.axiom[1].IRI !== "undefined"){
			const typeMap = {
			  AnnotationPropertyDomain: ns.rdfs('domain').uri,
			  AnnotationPropertyRange: ns.rdfs('range').uri,
			};
			addTriple(ax.axiom[0].IRI, typeMap[ax.type], ax.axiom[1].IRI);
	     }
      } else if (ax.type === "AnnotationAssertion") {
        addAnnotationAssertionWithAxiomAnnotations(store, ax, individualTerm);
		  } else if (ax.type === "SubAnnotationPropertyOf") {
        const subj = ax.axiom[0].IRI;
        for (const obj of ax.axiom[1]) {
          addTriple(subj, ns.rdfs('subPropertyOf'), obj.IRI);
        }
		  }
		}
	  }

    for (const key of Object.keys(NamedIndividual)) {
		for (const p of Object.keys(NamedIndividual[key])) {
		  const ax = NamedIndividual[key][p];
          if (writeAnnotatedGraphicalAxiom(ax)) continue;
		  if (ax.type === "Declaration" && ax.axiom.type === "NamedIndividual") {
			const iri = ax.axiom.axiom.IRI;
            if (iri && !iri.startsWith('_:')) addTriple(iri, ns.rdf('type').uri, ns.owl('NamedIndividual').uri);
		  } else if(ax.type === "ClassAssertion"){
			if(typeof ax.axiom[1].IRI !== "undefined"){
				let classIRI = ax.axiom[0].IRI;
				if(classIRI) classIRI = $rdf.sym(classIRI);
				else if(ax.axiom[0].Expression){
					const dataPropertySet = new Set(onto.DataProperty);
					const { term: exprTerm } = classExpressionAstToRdflib(
						$rdf,
						store,
						ax.axiom[0].Expression,
						{
							prefixes: namespaceTable,
							individualTerm,
							isObjectProperty: (propIri) => !dataPropertySet.has(propIri),
						}
					);
					classIRI = exprTerm;
				}
				if(classIRI)store.add(individualTerm(ax.axiom[1].IRI), $rdf.sym(ns.rdf('type').uri), classIRI);
		    }
			
			  // if(typeof ax.axiom[0].IRI !== "undefined" && typeof ax.axiom[1].IRI !== "undefined")addTriple(ax.axiom[1].IRI, ns.rdf('type').uri, ax.axiom[0].IRI);
      } else if (ax.type === "AnnotationAssertion") {
        if(typeof ax.axiom[1].IRI !== "undefined" && typeof ax.axiom[2].value !== "undefined"){
          const subj = ax.axiom[1].IRI && individualTerm(ax.axiom[1].IRI);
          const pred = annotationPropertyTypes[ax.axiom[0]?.axiomSymbol] || $rdf.sym(ax.axiom[0]?.axiomSymbol);
          let obj = ax.axiom[2].value;
		  const objLanguage = ax.axiom[3]?.language;
          if (subj && pred && obj) {
			if (objLanguage) {
			store.add(subj, pred, $rdf.literal(obj, objLanguage));
		  } else {
			store.add(subj, pred, $rdf.literal(obj));
			}
          }
        }
		} else if (ax.type === "DifferentIndividuals" && Array.isArray(ax.axiom) && ax.axiom.length > 2) {
		  const individuals = ax.axiom.map(x => individualTerm(x.IRI));
		  const allDifferent = $rdf.blankNode();

		  store.add(allDifferent, ns.rdf("type"), ns.owl("AllDifferent"));

		  let head = ns.rdf("nil");
		  for (let i = individuals.length - 1; i >= 0; i--) {
			const cell = $rdf.blankNode();
			store.add(cell, ns.rdf("first"), individuals[i]);
			store.add(cell, ns.rdf("rest"), head);
			head = cell;
		  }
		  store.add(allDifferent, ns.owl("members"), head);
		  }else if (["SameIndividual", "DifferentIndividuals"].includes(ax.type)) {
        const typeMap = {
          SameIndividual: ns.owl('sameAs').uri,
          DifferentIndividuals: ns.owl('differentFrom').uri,
        };
        const subj = ax.axiom[0].IRI;
        if(typeof ax.axiom[1].IRI === "undefined"){
          for (const target of ax.axiom[1]) {
            addTriple(subj, typeMap[ax.type], target.IRI);
          }
        } else {
          addTriple(subj, typeMap[ax.type], ax.axiom[1].IRI);
        }
		  } else if(ax.type === "SameAsIndivids"){
			const OWL = $rdf.Namespace('http://www.w3.org/2002/07/owl#');

			// Convert to NamedNodes (dedupe, drop falsy)
			const inds = ax.axiom.map(x => individualTerm(x.IRI));

			if (inds.length >= 2) {

			  const head = inds[0];
			  // for (let i = 1; i < inds.length; i++) {
				// store.add(head, OWL('sameAs'), inds[i]);
			  // }

			  // --- If you prefer full pairwise triples, use this instead ---
			  for (let i = 0; i < inds.length; i++) {
			    for (let j = i + 1; j < inds.length; j++) {
			      store.add(inds[i], OWL('sameAs'), inds[j]);
			      store.add(inds[j], OWL('sameAs'), inds[i]);
			    }
			  }
			}

		  } else if(ax.type === "DifferentIndivids"){
			const RDF = $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#');
			const OWL = $rdf.Namespace('http://www.w3.org/2002/07/owl#');
			  // Convert to RDFLib NamedNodes
			const individuals = ax.axiom.map(x => individualTerm(x.IRI));

			// Step 1: Create a blank node for the axiom
			const axiom = $rdf.blankNode();

			// Step 2: Declare the type owl:AllDifferent
			store.add(axiom, RDF('type'), OWL('AllDifferent'));

			// Step 3: Create an RDF list of individuals
			const listNode = new $rdf.Collection(individuals);

			// Step 4: Link the list to the axiom with owl:members
			store.add(axiom, OWL('members'), listNode);

		  } else if(ax.type === "DataPropertyAssertion"){
			  const p = $rdf.sym(ax.axiom[0].IRI);
			  const s = individualTerm(ax.axiom[1].IRI);
			  const o = makeLiteral_RDFlib($rdf, ax);

			  // Base assertion triple
			  store.add(s, p, o);

			  // Optional axiom annotations: in your example it's ax.axiom[4].axiom
			  const ann = ax.axiom[4] && ax.axiom[4].axiom;
			  if (Array.isArray(ann) && ann.length) {
				  const axiomBNode = $rdf.blankNode();

				  store.add(axiomBNode, ns.rdf("type"), ns.owl("Axiom"));
				  store.add(axiomBNode, ns.owl("annotatedSource"), s);
				  store.add(axiomBNode, ns.owl("annotatedProperty"), p);
				  store.add(axiomBNode, ns.owl("annotatedTarget"), o);

				  for (const a of ann) {
					const pred = $rdf.sym(a.axiomSymbol);

					const obj = makeQualifierLiteral_RDFlib($rdf, a, individualTerm);

					store.add(axiomBNode, pred, obj);
				  }
			  }
		  } else if(ax.type === "NegativeDataPropertyAssertion"){
			  const p = $rdf.sym(ax.axiom[0].IRI);
			  const s = individualTerm(ax.axiom[1].IRI);
			  const o = makeLiteral_RDFlib($rdf, ax);

			  // Blank node for the negative assertion
			  const neg = $rdf.blankNode();

			  // a owl:NegativePropertyAssertion
			  store.add(neg, ns.rdf("type"), ns.owl("NegativePropertyAssertion"));
			  store.add(neg, ns.owl("sourceIndividual"), s);
			  store.add(neg, ns.owl("assertionProperty"), p);
			  store.add(neg, ns.owl("targetValue"), o);

			  // Optional annotations: for NegativeDataPropertyAssertion, assume same position ax.axiom[4].axiom
			  const ann = ax.axiom[4] && ax.axiom[4].axiom;
			  if (Array.isArray(ann) && ann.length) {
				  for (const a of ann) {
					const obj = makeQualifierLiteral_RDFlib($rdf, a, individualTerm);
					store.add(neg, $rdf.sym(a.axiomSymbol), obj);
				  }
			  }
		  }else if(ax.type === "ObjectPropertyAssertion"){
			  const p = $rdf.sym(ax.axiom[0].IRI);
			  const s = individualTerm(ax.axiom[1].IRI);
			  const o = individualTerm(ax.axiom[2].IRI);

			  // Base assertion
			  store.add(s, p, o);

			  // Optional axiom annotations
			  const ann = ax.axiom[3] && ax.axiom[3].axiom;
			  if (Array.isArray(ann) && ann.length) {
				const axiomBNode = $rdf.blankNode();

				store.add(axiomBNode, ns.rdf("type"), ns.owl("Axiom"));
				store.add(axiomBNode, ns.owl("annotatedSource"), s);
				store.add(axiomBNode, ns.owl("annotatedProperty"), p);
				store.add(axiomBNode, ns.owl("annotatedTarget"), o);

				for (const a of ann) {
				  const pred = $rdf.sym(a.axiomSymbol);

				  const obj = makeQualifierLiteral_RDFlib($rdf, a, individualTerm);

				  store.add(axiomBNode, pred, obj);
				}
			  }
		  }else if(ax.type === "NegativeObjectPropertyAssertion"){
			  const p = $rdf.sym(ax.axiom[0].IRI);
			  const s = individualTerm(ax.axiom[1].IRI);
			  const o = individualTerm(ax.axiom[2].IRI);

			  // Blank node for the negative assertion (OWL mapping)
			  const neg = $rdf.blankNode();

			  store.add(neg, ns.rdf("type"), ns.owl("NegativePropertyAssertion"));
			  store.add(neg, ns.owl("sourceIndividual"), s);
			  store.add(neg, ns.owl("assertionProperty"), p);
			  store.add(neg, ns.owl("targetIndividual"), o);

			  const ann = ax.axiom[3] && ax.axiom[3].axiom;
			  if (Array.isArray(ann) && ann.length) {
				  for (const a of ann) {
					const obj = makeQualifierLiteral_RDFlib($rdf, a, individualTerm);
					store.add(neg, $rdf.sym(a.axiomSymbol), obj);
				  }
			  }
		  }
		}
	  }

	  const objectPropertyCharacteristics = Object.fromEntries(
    ['Functional', 'InverseFunctional', 'Symmetric', 'Asymmetric', 'Reflexive', 'Irreflexive', 'Transitive']
      .map(kind => [kind + 'ObjectProperty', kind + 'Property']));
  for (const key of Object.keys(ObjectProperty)) {
		for (const p of Object.keys(ObjectProperty[key])) {
		  const ax = ObjectProperty[key][p];
          if (writeAnnotatedGraphicalAxiom(ax)) continue;
		  if (ax.type === "Declaration" && ax.axiom.type === "ObjectProperty") {
			if(typeof ax.axiom.axiom.IRI !== "undefined")addTriple(ax.axiom.axiom.IRI, ns.rdf('type').uri, ns.owl('ObjectProperty').uri);
		  } else if (["ObjectPropertyDomain", "ObjectPropertyRange", "InverseObjectProperties"].includes(ax.type)) {
			const predMap = {
			  ObjectPropertyDomain: ns.rdfs('domain').uri,
			  ObjectPropertyRange: ns.rdfs('range').uri,
			  InverseObjectProperties: ns.owl('inverseOf').uri,
			};
			
			  let classIRI = ax.axiom[1].IRI;
			  if(classIRI) classIRI = $rdf.sym(classIRI);
			
			if(typeof ax.axiom[0].IRI !== "undefined"){
				if(ax.axiom[1].Expression){
				  const dataPropertySet = new Set(onto.DataProperty);
				  const { term: exprTerm } = classExpressionAstToRdflib(
					$rdf,
					store,
					ax.axiom[1].Expression,
					{
						prefixes: namespaceTable,
						individualTerm,
						isObjectProperty: (propIri) => !dataPropertySet.has(propIri),
					}
				  );
				  classIRI = exprTerm;
				}
				if(classIRI)store.add($rdf.sym(ax.axiom[0].IRI), $rdf.sym(predMap[ax.type]), classIRI);
			}
			
		  } else if (["EquivalentObjectProperties", "DisjointObjectProperties", "SubObjectPropertyOf"].includes(ax.type)) {

			if(typeof ax.axiom[1].axiom !== "undefined" && typeof ax.axiom[1].axiom.type !== "undefined" && ax.axiom[1].axiom.type === "ObjectPropertyChain"){
				const RDF = $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#');
				const OWL = $rdf.Namespace('http://www.w3.org/2002/07/owl#');

				function termFor(item) {
					const isInverse = item.inverseOf === true || item.inverseOf === "true";
					if (isInverse) {
						const inv = $rdf.blankNode();
						store.add(
							inv,
							OWL("inverseOf"),
							$rdf.sym(item.IRI)
						);
						return inv;
					}
					return $rdf.sym(item.IRI);
				}

				const superProp = $rdf.sym(ax.axiom[0].IRI);
				const items = ax.axiom[1].axiom.axiom.map(termFor);

				// rdflib can create RDF Collections directly
				const list = new $rdf.Collection(items);
				store.add(superProp, OWL('propertyChainAxiom'), list);

			} else {


				const predMap = {
				  EquivalentObjectProperties: ns.owl('equivalentProperty').uri,
				  DisjointObjectProperties: ns.owl('propertyDisjointWith').uri,
				  SubObjectPropertyOf: ns.rdfs('subPropertyOf').uri,
				};
				const subj = ax.axiom[0].IRI;
				if(ax.axiom[1].length>0){
					for (const obj of ax.axiom[1]) {
					  addTriple(subj, predMap[ax.type], obj.IRI);
					}
				} else if(ax.axiom[1].IRI) {
					addTriple(subj, predMap[ax.type], ax.axiom[1].IRI);
				}
			}
          } else if (objectPropertyCharacteristics[ax.type]) {
            const iri = ax.axiom[1]?.IRI;
            if (iri) addTriple(iri, ns.rdf('type').uri, ns.owl(objectPropertyCharacteristics[ax.type]).uri);
          } else if (ax.type === "SubClassOf") {
            writeClassAxiom(ax.type, ax.axiom);
		  }else if (ax.type === "AnnotationAssertion") { 
		  
			addAnnotationAssertionWithAxiomAnnotations(store, ax, individualTerm)

		  }
		}
	  }
    for (const write of graphicalAnnotations) write();
    if (format === 'application/rdf+xml') return serializeOntologyRdfXml(store);
    if (format === 'application/n-triples' || format === 'application/ld+json') {
      const statements = expandRdfCollections(store.statements);
      if (format === 'application/ld+json' && statements.some(({predicate, object}) =>
        predicate.value === RDF + 'type' && object.termType === 'BlankNode')) {
        return serializeAnonymousTypesAsJsonLd(statements);
      }
      const expanded = $rdf.graph();
      expanded.namespaces = store.namespaces;
      for (const {subject, predicate, object} of statements) {
        expanded.add(subject, predicate, object);
      }
      return expanded.serialize(null, format);
    }
    return store.serialize(null, format);
	}
});



const FACET_MAP = {
  "<=": XSD + "maxInclusive",
  "<":  XSD + "maxExclusive",
  ">=": XSD + "minInclusive",
  ">":  XSD + "minExclusive",
  "length":    XSD + "length",
  "maxLength": XSD + "maxLength",
  "minLength": XSD + "minLength",
  "pattern":   XSD + "pattern",
  "langPattern": RDF + "langRange",
};

// same as in your N3 code (needed for preferXsdBuiltins mapping)
const XSD_BUILTINS = new Set([
  "string","integer","decimal","float",
  "nonNegativeInteger","nonPositiveInteger",
  "positiveInteger","negativeInteger",
  "long","int","short","byte",
  "unsignedLong","unsignedInt","unsignedShort","unsignedByte",
  "double","boolean","dateTime","dateTimeStamp","date","time","token",
  "NCName","NMTOKEN","Name","anyURI","base64Binary","hexBinary","language","normalizedString",
]);
const datatypePrefixes = {xsd:XSD, rdf:RDF, rdfs:RDFS, owl:OWL};
const shortDatatypeNamespaces = new Map([
  ["Literal",RDFS], ["XMLLiteral",RDF], ["PlainLiteral",RDF], ["langString",RDF],
  ["real",OWL], ["rational",OWL],
]);

function shortDatatypeIri(name) {
  if (XSD_BUILTINS.has(name)) return XSD + name;
  const namespace = shortDatatypeNamespaces.get(name);
  return namespace ? namespace + name : null;
}

function unquote(astQuoted) {
  if (typeof astQuoted !== "string") return "";
  if (astQuoted.length >= 2 && astQuoted[0] === '"' && astQuoted[astQuoted.length - 1] === '"') {
    return astQuoted.slice(1, -1);
  }
  return astQuoted;
}

// Expand RDFLib's internal collections into ordinary RDF list triples.
function expandRdfCollections(source) {
  const statements = [];
  const lists = new Map();
  const first = $rdf.sym(RDF + "first");
  const rest = $rdf.sym(RDF + "rest");
  const nil = $rdf.sym(RDF + "nil");

  function expand(term) {
    if (term.termType !== "Collection") return term;
    if (!term.elements.length) return nil;
    if (lists.has(term.value)) return lists.get(term.value);
    const nodes = term.elements.map(() => $rdf.blankNode());
    lists.set(term.value, nodes[0]);
    term.elements.forEach((item, index) => {
      statements.push($rdf.st(nodes[index], first, expand(item)));
      statements.push($rdf.st(nodes[index], rest, nodes[index + 1] ?? nil));
    });
    return nodes[0];
  }

  for (const {subject, predicate, object} of source) {
    statements.push($rdf.st(expand(subject), predicate, expand(object)));
  }
  return statements;
}

function serializeOntologyRdfXml(store) {
  const statements = expandRdfCollections(store.statements);
  const serializer = $rdf.Serializer(store);
  serializer.suggestNamespaces(store.namespaces);
  const originalRoots = serializer.rootSubjects.bind(serializer);
  const blankSubjects = new Map(statements.filter(st => st.subject.termType === "BlankNode")
    .map(st => [st.subject.toNT(), st.subject]));
  // RDFLib 2.3.6 can nest a typed node element inside parseType="Resource".
  // Write blank subjects separately and link them with rdf:nodeID instead.
  serializer.rootSubjects = function (input) {
    const stats = originalRoots(input);
    for (const [id, subject] of blankSubjects) {
      if (stats.rootsHash[id]) continue;
      stats.incoming[subject] = [];
      stats.rootsHash[id] = true;
      stats.roots.push(subject);
    }
    return stats;
  };
  return serializer.statementsToXML(statements);
}

// RDFLib can inline an anonymous type as an object under @type. Use explicit
// rdf:type properties so the class expression remains an RDF resource.
function serializeAnonymousTypesAsJsonLd(statements) {
  const identifier = term => term.termType === 'BlankNode' ? '_:' + term.value : term.value;
  const nodes = new Map();
  for (const {subject, predicate, object} of statements) {
    const id = identifier(subject);
    if (!nodes.has(id)) nodes.set(id, {'@id': id});
    let value = {'@id': identifier(object)};
    if (object.termType === 'Literal') {
      value = {'@value': object.value};
      if (object.language) value['@language'] = object.language;
      else if (object.datatype && object.datatype.value !== XSD + 'string') value['@type'] = object.datatype.value;
    }
    (nodes.get(id)[predicate.value] ||= []).push(value);
  }
  return JSON.stringify([...nodes.values()], null, 2);
}

function BN($rdf) {
  if (typeof $rdf.blankNode === "function") return $rdf.blankNode();
  if (typeof $rdf.bnode === "function") return $rdf.bnode();
  throw new Error("No blank node factory found (blankNode/bnode)");
}

function blankNodeFromAstBlank($rdf, str) {
  const s = String(str);
  if (s.startsWith("_:")) {
    // rdflib accepts id in blankNode(id) in many builds
    try { return $rdf.blankNode(s.slice(2)); } catch (e) { /* ignore */ }
    // fallback: fresh blank node
  }
  return BN($rdf);
}

/**
 * Create an RDF list in the store.
 * If store.list exists, prefer it (often serializes as "( ... )").
 * Else, explicit rdf:first/rest.
 */
function makeList($rdf, store, elements) {
  if (!elements || elements.length === 0) return $rdf.sym(RDF + "nil");

  // Prefer a Collection object (serializes as (...) in Turtle)
  // Different rdflib builds expose this differently, so we feature-detect.
  if (typeof $rdf.collection === "function") {
    return $rdf.collection(elements);
  }
  if (typeof $rdf.Collection === "function") {
    return new $rdf.Collection(elements);
  }
  if (store && typeof store.list === "function") {
    // Some builds provide store.list([...]) which returns a Collection-like list node
    return store.list(elements);
  }

  // Last resort: explicit rdf:first/rest
  const firstPred = $rdf.sym(RDF + "first");
  const restPred  = $rdf.sym(RDF + "rest");
  const nil       = $rdf.sym(RDF + "nil");

  let head = (typeof $rdf.blankNode === "function") ? $rdf.blankNode() : $rdf.bnode();
  let cur = head;

  for (let i = 0; i < elements.length; i++) {
    store.add(cur, firstPred, elements[i]);
    if (i === elements.length - 1) {
      store.add(cur, restPred, nil);
    } else {
      const next = (typeof $rdf.blankNode === "function") ? $rdf.blankNode() : $rdf.bnode();
      store.add(cur, restPred, next);
      cur = next;
    }
  }
  return head;
}

function iriAstToNode($rdf, iriAst, prefixes = {}, opts = {}) {
  const { preferXsdBuiltins = false } = opts;
  const t = iriAst.IRItype;
  const v = iriAst.value;

  if (t === "fullIRI") {
    const s = String(v);
    const iri = (s.startsWith("<") && s.endsWith(">")) ? s.slice(1, -1) : s;
    return $rdf.sym(iri);
  }

  if (t === "simpleIRI") {
    const name = String(v);

    // ONLY in datatype/data-range context:
    const builtin = preferXsdBuiltins && shortDatatypeIri(name);
    if (builtin) return $rdf.sym(builtin);

    if (/^[a-z][a-z0-9+.-]*:/.test(name)) return $rdf.sym(name);
    if (prefixes.base) return $rdf.sym(prefixes.base + name);
    if (prefixes[":"]) return $rdf.sym(prefixes[":"] + name);
    return $rdf.sym(name);
  }

  if (t === "abbreviatedIRI" || t === "fullNamespaceIRI") {
    const name = v.name;
    const pref = v.prefix;

    const namespace = prefixes[pref] || (preferXsdBuiltins && datatypePrefixes[pref]);
    if (namespace) return $rdf.sym(namespace + name);
    if (/^https?:\/\//.test(pref) || pref.includes("#") || pref.endsWith("/")) return $rdf.sym(pref + name);
    return $rdf.sym(pref + ":" + name);
  }

  throw new Error("Unsupported IRItype: " + t);
}

function iriAsDatatypeNode($rdf, iriAst, prefixes) {
  return iriAstToNode($rdf, iriAst, prefixes, { preferXsdBuiltins: true });
}

/* ----- datatype/literal helpers ----- */

function datatypeToNode($rdf, dtAst, prefixes) {
  if (dtAst.type === "predefined") return $rdf.sym(XSD + String(dtAst.value));
  if (dtAst.type === "IRI") return iriAsDatatypeNode($rdf, dtAst.value, prefixes);
  throw new Error("Unknown datatype.type: " + dtAst.type);
}

function numericHasValueLiteral(value) {
  const name = value?.individualType === "IRI" ? value.individual : null;
  if (name?.IRItype !== "simpleIRI" || typeof name.value !== "string") return null;
  const lexical = name.value;
  if (/^\d+$/.test(lexical)) return {type:"integer", value:lexical};
  if (/^\d+\.\d+$/.test(lexical)) return {type:"decimal", value:lexical};
  if (/^(?:\d+\.)?\d+e[+-]?\d+f$/i.test(lexical)) return {type:"float", value:lexical};
  return null;
}

function literalToNode($rdf, litAst, prefixes) {
  switch (litAst.type) {
    case "stringNoLang":
      return $rdf.literal(litAst.lexical ?? unquote(litAst.value));
    case "stringWithLang":
      // rdflib: lit(value, lang, datatype)
      return $rdf.lit(unquote(litAst.value), String(litAst.language || ""), undefined);
    case "typed":
      return $rdf.lit(unquote(litAst.value), undefined, datatypeToNode($rdf, litAst.datatype, prefixes));
    case "integer":
      return $rdf.lit(String(litAst.value), undefined, $rdf.sym(XSD + "integer"));
    case "decimal":
      return $rdf.lit(String(litAst.value), undefined, $rdf.sym(XSD + "decimal"));
    case "float": {
      const s = String(litAst.value);
      const lex = /[fF]$/.test(s) ? s.slice(0, -1) : s;
      return $rdf.lit(lex, undefined, $rdf.sym(XSD + "float"));
    }
    default:
      throw new Error("Unsupported literal type: " + litAst.type);
  }
}

function datatypeRestrictionToDataRange($rdf, store, dr, prefixes, doc) {
  const dt = datatypeToNode($rdf, dr.datatype, prefixes);
  const restrictionNodes = (dr.restrictions || []).map(r => {
    const facetIri = FACET_MAP[r.facet];
    if (!facetIri) throw new Error("Unknown facet token: " + r.facet);
    const bn = BN($rdf);
    store.add(bn, $rdf.sym(facetIri), literalToNode($rdf, r.value, prefixes), doc);
    return bn;
  });

  const b = BN($rdf);
  store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(RDFS + "Datatype"), doc);
  store.add(b, $rdf.sym(OWL + "onDatatype"), dt, doc);
  store.add(b, $rdf.sym(OWL + "withRestrictions"), makeList($rdf, store, restrictionNodes, doc), doc);
  return b;
}

function literalListToDataOneOf($rdf, store, list, prefixes, doc) {
  const lits = (list || []).map(l => literalToNode($rdf, l, prefixes));
  const b = BN($rdf);
  store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(RDFS + "Datatype"), doc);
  store.add(b, $rdf.sym(OWL + "oneOf"), makeList($rdf, store, lits, doc), doc);
  return b;
}

/**
 * Convert JSON-friendly class-expression AST into rdflib.js structure in a store.
 *
 * @param {$rdf.IndexedFormula} store
 * @param {object} ast
 * @param {object} options
 * @param {object} options.prefixes
 * @param {(propertyIri: string) => boolean} options.isObjectProperty
 * @param {$rdf.NamedNode|undefined} options.doc  graph/context (optional)
 * @returns {{ term: any }}  // term is NamedNode or BlankNode
 */
function classExpressionAstToRdflib($rdf, store, ast, {
  prefixes = {}, isObjectProperty, doc = undefined,
  individualTerm = identifier => blankNodeFromAstBlank($rdf, identifier)
} = {}) {
  if (typeof isObjectProperty !== "function") {
    throw new Error("classExpressionAstToRdflib: options.isObjectProperty(propertyIri) is required");
  }

  function asClassExpr(node) {
    if (!node) throw new Error("Empty class expression");

    switch (node.grammarProduction) {
      case "disjunction": return disjunction(node);
      case "conjunctionNoRestrictions": return conjunctionNoRestrictions(node);
      case "conjunctionWithRestrictions": return conjunctionWithRestrictions(node);
      case "unknownDisjunction": return unknownDisjunction(node);
      case "unknownConjunction": return unknownConjunction(node);
      default:
        if (node.primaryType) return primary(node);
        throw new Error("Unexpected node: " + JSON.stringify(node));
    }
  }

  function disjunction(node) {
    const parts = (node.items || []).map(asClassExpr);
    if (parts.length === 1) return parts[0];

    const b = BN($rdf);
    store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
    store.add(b, $rdf.sym(OWL + "unionOf"), makeList($rdf, store, parts, doc), doc);
    return b;
  }

  function conjunctionNoRestrictions(node) {
    const parts = (node.items || []).map(primary);
    if (parts.length === 1) return parts[0];

    const b = BN($rdf);
    store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
    store.add(b, $rdf.sym(OWL + "intersectionOf"), makeList($rdf, store, parts, doc), doc);
    return b;
  }

  function conjunctionWithRestrictions(node) {
    const cls = iriAstToNode($rdf, node.class, prefixes);
    const rs = (node.restrictions || []).map(r => restrictionAsClassExpr(r));
    const parts = [cls].concat(rs);

    if (parts.length === 1) return parts[0];

    const b = BN($rdf);
    store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
    store.add(b, $rdf.sym(OWL + "intersectionOf"), makeList($rdf, store, parts, doc), doc);
    return b;
  }

  function primary(p) {
    let inner;
    if (p.primaryType === "atomic") inner = atomic(p.primary);
    else if (p.primaryType === "restriction") inner = restrictionAsClassExpr(p.primary);
    else throw new Error("Unknown primaryType: " + p.primaryType);

    if (p.negation === "true") {
      const b = BN($rdf);
      store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
      store.add(b, $rdf.sym(OWL + "complementOf"), inner, doc);
      return b;
    }
    return inner;
  }

  function atomic(a) {
    switch (a.atomType) {
      case "class":
        return iriAstToNode($rdf, a.class, prefixes);

      case "expression":
        return asClassExpr(a.expression);

      case "individualList": {
        const inds = (a.list || []).map(individualToNode);
        const b = BN($rdf);
        store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
        store.add(b, $rdf.sym(OWL + "oneOf"), makeList($rdf, store, inds, doc), doc);
        return b;
      }

      default:
        throw new Error("Unknown atomType: " + a.atomType);
    }
  }

  function individualToNode(ind) {
    if (ind.individualType === "IRI") return iriAstToNode($rdf, ind.individual, prefixes);
    if (ind.individualType === "blank") return individualTerm(ind.individual);
    throw new Error("Unknown individualType: " + ind.individualType);
  }

  function inversePropertyNode(propertyIriAst, inverseFlag, propIsObject) {
    const p = iriAstToNode($rdf, propertyIriAst, prefixes);
    if (inverseFlag !== "true") return p;

    if (!propIsObject) throw new Error("Inverse used with a data property: " + p.value);

    const ip = BN($rdf);
    store.add(ip, $rdf.sym(OWL + "inverseOf"), p, doc);
    return ip;
  }

  function hasValueNode(v, propIsObject) {
    if (propIsObject) {
      if (v && typeof v === "object" && v.individualType) return individualToNode(v);
      throw new Error("ObjectProperty hasValue expects an individual, got: " + JSON.stringify(v));
    } else {
      // The Manchester parser can read a bare number as a simple individual
      // name. Resolve it as a numeric literal only for a data property.
      const literalAst = v?.type ? v : numericHasValueLiteral(v);
      if (literalAst) return literalToNode($rdf, literalAst, prefixes);
      throw new Error("DataProperty hasValue expects a literal, got: " + JSON.stringify(v));
    }
  }

  function someOnlyFiller(sp, propIsObject) {
    if (!sp || typeof sp !== "object") throw new Error("Bad somePrimary: " + sp);

    if (propIsObject) {
      switch (sp.unknownPrimaryType) {
        case "IRI":
          return iriAstToNode($rdf, sp.IRI, prefixes);
        case "restriction":
          return restrictionAsClassExpr(sp.restriction);
        case "expression":
          return asClassExpr(sp.expression);
        case "individualList": {
          const inds = (sp.list || []).map(individualToNode);
          const b = BN($rdf);
          store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
          store.add(b, $rdf.sym(OWL + "oneOf"), makeList($rdf, store, inds, doc), doc);
          return b;
        }
        default:
          throw new Error("ObjectProperty filler cannot be " + sp.unknownPrimaryType);
      }
    } else {
      switch (sp.unknownPrimaryType) {
        case "datatypeRestriction":
          return datatypeRestrictionToDataRange($rdf, store, sp.restriction, prefixes, doc);
        case "literalList":
          return literalListToDataOneOf($rdf, store, sp.list, prefixes, doc);
        case "IRI":
          // For data properties: integer -> xsd:integer (datatype context!)
          return iriAsDatatypeNode($rdf, sp.IRI, prefixes);
        case "expression": {
          const { rangeTerm, statements } = dataRangeAstToRdflib(sp.expression, prefixes);
          for (const {subject, predicate, object} of statements) {
            store.add(subject, predicate, object, doc);
          }
          return rangeTerm;
        }
        case "restriction":
          throw new Error("DataProperty filler cannot be an object restriction.");
        case "individualList":
          throw new Error("DataProperty filler cannot be an individual list.");
        default:
          throw new Error("Unsupported DataProperty filler: " + sp.unknownPrimaryType);
      }
    }
  }

  function restrictionAsClassExpr(r) {
    const propNode = iriAstToNode($rdf, r.property, prefixes);
    const propIri = propNode.value;
    const propIsObject = !!isObjectProperty(propIri);

    const b = BN($rdf);
    store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Restriction"), doc);

    const onProp = inversePropertyNode(r.property, r.inverse, propIsObject);
    store.add(b, $rdf.sym(OWL + "onProperty"), onProp, doc);

    const kw = r.keyword;

    if (kw === "some") {
      const filler = someOnlyFiller(r.value, propIsObject);
      store.add(b, $rdf.sym(OWL + "someValuesFrom"), filler, doc);
      return b;
    }

    if (kw === "only") {
      const filler = someOnlyFiller(r.value, propIsObject);
      store.add(b, $rdf.sym(OWL + "allValuesFrom"), filler, doc);
      return b;
    }

    if (kw === "value") {
      const hv = hasValueNode(r.value, propIsObject);
      store.add(b, $rdf.sym(OWL + "hasValue"), hv, doc);
      return b;
    }

    if (kw === "Self") {
      if (!propIsObject) throw new Error("Self used with a data property: " + propIri);
      store.add(b, $rdf.sym(OWL + "hasSelf"), $rdf.literal(true), doc);
      return b;
    }

    if (kw === "min" || kw === "max" || kw === "exactly") {
      const n = String(r.count);

      if (r.value && r.value !== null) {
        const qPred =
          (kw === "min") ? OWL + "minQualifiedCardinality" :
          (kw === "max") ? OWL + "maxQualifiedCardinality" :
                           OWL + "qualifiedCardinality";

        store.add(b, $rdf.sym(qPred), $rdf.lit(n, undefined, $rdf.sym(XSD + "nonNegativeInteger")), doc);

        const filler = someOnlyFiller(r.value, propIsObject);
        store.add(b, $rdf.sym(propIsObject ? (OWL + "onClass") : (OWL + "onDataRange")), filler, doc);
        return b;
      }

      const unqPred =
        (kw === "min") ? OWL + "minCardinality" :
        (kw === "max") ? OWL + "maxCardinality" :
                         OWL + "cardinality";

      store.add(b, $rdf.sym(unqPred), $rdf.lit(n, undefined, $rdf.sym(XSD + "nonNegativeInteger")), doc);
      return b;
    }

    throw new Error("Unknown restriction keyword: " + kw);
  }

  function unknownDisjunction(node) {
    const parts = (node.items || []).map(unknownConjunction);
    if (parts.length === 1) return parts[0];

    const b = BN($rdf);
    store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
    store.add(b, $rdf.sym(OWL + "unionOf"), makeList($rdf, store, parts, doc), doc);
    return b;
  }

  function unknownConjunction(node) {
    if (node.grammarProduction === "conjunctionWithRestrictions") return conjunctionWithRestrictions(node);

    if (node.grammarProduction !== "unknownConjunction") {
      throw new Error("Unexpected unknownConjunction node");
    }

    const parts = (node.items || []).map(unknownPrimaryAsClassExpr);
    if (parts.length === 1) return parts[0];

    const b = BN($rdf);
    store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
    store.add(b, $rdf.sym(OWL + "intersectionOf"), makeList($rdf, store, parts, doc), doc);
    return b;
  }

  function unknownPrimaryAsClassExpr(p) {
    let inner;

    switch (p.unknownPrimaryType) {
      case "IRI":
        inner = iriAstToNode($rdf, p.IRI, prefixes);
        break;
      case "restriction":
        inner = restrictionAsClassExpr(p.restriction);
        break;
      case "expression":
        inner = asClassExpr(p.expression);
        break;
      case "individualList": {
        const inds = (p.list || []).map(individualToNode);
        const b = BN($rdf);
        store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
        store.add(b, $rdf.sym(OWL + "oneOf"), makeList($rdf, store, inds, doc), doc);
        inner = b;
        break;
      }
      default:
        throw new Error("Unknown unknownPrimaryType: " + p.unknownPrimaryType);
    }

    if (p.negation === "true") {
      const b = BN($rdf);
      store.add(b, $rdf.sym(RDF + "type"), $rdf.sym(OWL + "Class"), doc);
      store.add(b, $rdf.sym(OWL + "complementOf"), inner, doc);
      return b;
    }

    return inner;
  }

  const term = asClassExpr(ast);
  return { term };
}

/**
 * Builds the full DataPropertyRange triple + the datatype-expression triples.
 * DataPropertyRange(R DR) -> R rdfs:range DR. :contentReference[oaicite:10]{index=10}
 */
function buildDataPropertyRangeStatements(propertyIri, dataRangeAst, prefixes = {}) {
  const { rangeTerm, statements } = dataRangeAstToRdflib(dataRangeAst, prefixes);

  const prop = $rdf.namedNode(propertyIri);

  statements.push($rdf.st(prop, $rdf.namedNode(RDFS + "range"), rangeTerm));
  // statements.push($rdf.st(prop, $rdf.namedNode(RDF + "type"), $rdf.namedNode(OWL + "DatatypeProperty")));

  return statements;
}

function iriAstToNamedNode(iriAst, prefixes = {}, opts = {}) {
  const { preferXsdBuiltins = false } = opts;
  const t = iriAst.IRItype;
  const v = iriAst.value;

  // NOTE: rdflib namedNode expects a plain IRI string (no < >)
  if (t === "fullIRI") {
    const s = String(v);
    const iri = (s.startsWith("<") && s.endsWith(">")) ? s.slice(1, -1) : s;
    return $rdf.namedNode(iri);
  }

  if (t === "simpleIRI") {
    const name = String(v);

    // Only map builtin datatype names when we are in a datatype/data-range context
    const builtin = preferXsdBuiltins && shortDatatypeIri(name);
    if (builtin) return $rdf.namedNode(builtin);

    // If it already looks like a CURIE/prefixed form "ex:Foo" or even a full scheme "http:"
    if (/^[a-z][a-z0-9+.-]*:/.test(name)) return $rdf.namedNode(name);

    // Your original behavior: base or ":" prefix fallback
    if (prefixes.base) return $rdf.namedNode(prefixes.base + name);
    if (prefixes[":"]) return $rdf.namedNode(prefixes[":"] + name);

    // last resort: treat as-is
    return $rdf.namedNode(name);
  }

  if (t === "abbreviatedIRI" || t === "fullNamespaceIRI") {
    const name = v.name;
    const pref = v.prefix;

    // pref is like "ex" or "ex:" depending on your parser; you used prefixes[pref]
    const namespace = prefixes[pref] || (preferXsdBuiltins && datatypePrefixes[pref]);
    if (namespace) return $rdf.namedNode(namespace + name);

    // allow pref being a full namespace IRI already
    if (/^https?:\/\//.test(pref) || pref.includes("#") || pref.endsWith("/")) {
      return $rdf.namedNode(pref + name);
    }

    // fallback: keep as "pref:name"
    return $rdf.namedNode(pref + ":" + name);
  }

  throw new Error("Unsupported IRItype: " + t);
}

function iriAsDatatypeTerm(iriAst, prefixes) {
  return iriAstToNamedNode(iriAst, prefixes, { preferXsdBuiltins: true });
}

/** ----- datatype/literal helpers (for data ranges) ----- **/
function datatypeToTerm(dtAst, prefixes) {
  if (dtAst.type === "predefined") return $rdf.namedNode(XSD + String(dtAst.value));
  if (dtAst.type === "IRI") return iriAsDatatypeTerm(dtAst.value, prefixes);
  throw new Error("Unknown datatype.type: " + dtAst.type);
}

function literalToTerm(litAst, prefixes) {
  switch (litAst.type) {
    case "stringNoLang":
      return $rdf.literal(litAst.lexical ?? unquote(litAst.value));

    case "stringWithLang":
      // rdflib: literal(value, lang) where lang is string
      return $rdf.literal(unquote(litAst.value), String(litAst.language || ""));

    case "typed":
      // rdflib: literal(value, datatypeNamedNode)
      return $rdf.literal(unquote(litAst.value), datatypeToTerm(litAst.datatype, prefixes));

    case "integer":
      return $rdf.literal(String(litAst.value), $rdf.namedNode(XSD + "integer"));

    case "decimal":
      return $rdf.literal(String(litAst.value), $rdf.namedNode(XSD + "decimal"));

    case "float": {
      const s = String(litAst.value);
      const lex = /[fF]$/.test(s) ? s.slice(0, -1) : s;
      return $rdf.literal(lex, $rdf.namedNode(XSD + "float"));
    }

    default:
      throw new Error("Unsupported literal type: " + litAst.type);
  }
}

function dataRangeAstToRdflib(ast, prefixes = {}) {
  const store = $rdf.graph();
  const statements = store.statements || []; // store keeps statements internally; still return a handle

  const sym = (iri) => ($rdf.sym ? $rdf.sym(iri) : $rdf.namedNode(iri));
  const bnode = () => (typeof $rdf.blankNode === "function" ? $rdf.blankNode() : $rdf.bnode());

  const rdfType = sym(RDF + "type");
  const rdfsDatatype = sym(RDFS + "Datatype");

  const owlUnionOf = sym(OWL + "unionOf");
  const owlIntersectionOf = sym(OWL + "intersectionOf");
  const owlOneOf = sym(OWL + "oneOf");
  const owlDatatypeComplementOf = sym(OWL + "datatypeComplementOf");
  const owlOnDatatype = sym(OWL + "onDatatype");
  const owlWithRestrictions = sym(OWL + "withRestrictions");

  function add(s, p, o) {
    store.add(s, p, o);
  }

  function asDataRange(node) {
    if (!node) throw new Error("Empty data range node");

    if (["dataDisjunction", "unknownDisjunction"].includes(node.grammarProduction)) return disjunction(node);
    if (["dataConjunction", "unknownConjunction"].includes(node.grammarProduction)) return conjunction(node);

    // A parenthesized filler has an unknown AST until its property kind is known.
    if (node.dataPrimaryType || node.unknownPrimaryType) return primary(node);

    throw new Error("Unexpected node shape");
  }

  function disjunction(node) {
    const terms = node.items.map(asDataRange);
    if (terms.length === 1) return terms[0];

    const b = bnode();
    add(b, rdfType, rdfsDatatype);

    // IMPORTANT: use makeList (Collection if available)
    const listHead = makeList($rdf, store, terms);
    add(b, owlUnionOf, listHead);

    return b;
  }

  function conjunction(node) {
    // keep your original behavior: conjunction maps items via primary()
    const terms = node.items.map(primary);
    if (terms.length === 1) return terms[0];

    const b = bnode();
    add(b, rdfType, rdfsDatatype);

    const listHead = makeList($rdf, store, terms);
    add(b, owlIntersectionOf, listHead);

    return b;
  }

  function primary(node) {
    let inner;

    const kind = node.dataPrimaryType ?? node.unknownPrimaryType;
    switch (kind) {
      case "datatype":
        inner = datatypeToTerm(node.datatype, prefixes); // -> NamedNode (sym/namedNode)
        break;

      case "datatypeRestriction":
        inner = datatypeRestriction(node.restriction);
        break;

      case "literalList":
        inner = dataOneOf(node.literalList ?? node.list);
        break;

      case "IRI":
        inner = iriAsDatatypeTerm(node.IRI, prefixes);
        break;
      case "dataRange":
      case "expression":
        inner = asDataRange(node.dataRange ?? node.expression);
        break;

      default:
        throw new Error("Unsupported data range primary: " + kind);
    }

    if (node.negation === "true") {
      const b = bnode();
      add(b, rdfType, rdfsDatatype);
      add(b, owlDatatypeComplementOf, inner);
      return b;
    }

    return inner;
  }

  function dataOneOf(list) {
    const lits = list.map(l => literalToTerm(l, prefixes)); // -> Literal
    const b = bnode();

    add(b, rdfType, rdfsDatatype);

    const listHead = makeList($rdf, store, lits);
    add(b, owlOneOf, listHead);

    return b;
  }

  function datatypeRestriction(dr) {
    const dt = datatypeToTerm(dr.datatype, prefixes);
    const restrictionNodes = dr.restrictions.map(r => restrictionNode(r));

    const b = bnode();
    add(b, rdfType, rdfsDatatype);
    add(b, owlOnDatatype, dt);

    const listHead = makeList($rdf, store, restrictionNodes);
    add(b, owlWithRestrictions, listHead);

    return b;
  }

  function restrictionNode(r) {
    const facetIri = FACET_MAP[r.facet];
    if (!facetIri) throw new Error("Unknown facet token: " + r.facet + " (add to FACET_MAP)");

    const b = bnode();
    add(b, sym(facetIri), literalToTerm(r.value, prefixes));
    return b;
  }

  const rangeTerm = asDataRange(ast);

  // statements: depending on rdflib build, store.statements is the array you want
  return { rangeTerm, store, statements: store.statements || statements };
}


function termFromValueOrIRI(objNode, langNode, individualTerm) {
	const XSD = $rdf.Namespace('http://www.w3.org/2001/XMLSchema#');
  // objNode can be: { IRI }, { value }, { Number }
  if (!objNode) return null;

  if (typeof objNode.IRI !== "undefined") {
    return individualTerm(objNode.IRI);
  }

  if (typeof objNode.value !== "undefined") {
    const lang = langNode?.language;
    return lang ? $rdf.literal(objNode.value, lang) : $rdf.literal(objNode.value);
  }

  if (typeof objNode.Number !== "undefined") {
    // good default for cardinalities in OWL
    return $rdf.literal(String(objNode.Number), XSD("nonNegativeInteger"));
  }

  return null;
}

function predFromAxiomSymbol(axiomSymbol) {
	 const ns = {
		rdf: $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#'),
		rdfs: $rdf.Namespace('http://www.w3.org/2000/01/rdf-schema#'),
		owl: $rdf.Namespace('http://www.w3.org/2002/07/owl#'),
	  };
	const annotationPropertyTypes = {
		"rdfs:label": ns.rdfs('label'),
		"rdfs:comment": ns.rdfs('comment'),
		"rdfs:seeAlso": ns.rdfs('seeAlso'),
		"rdfs:isDefinedBy": ns.rdfs('isDefinedBy'),
		"owl:versionInfo": ns.owl('versionInfo'),
		"owl:deprecated": ns.owl('deprecated'),
		"owl:priorVersion": ns.owl('priorVersion'),
		"owl:backwardCompatibleWith": ns.owl('backwardCompatibleWith'),
		"owl:incompatibleWith": ns.owl('incompatibleWith'),
		"dc:title": $rdf.sym('http://purl.org/dc/elements/1.1/title'),
		"dc:creator": $rdf.sym('http://purl.org/dc/elements/1.1/creator'),
		"dc:description": $rdf.sym('http://purl.org/dc/elements/1.1/description'),
		"skos:definition": $rdf.sym('http://www.w3.org/2004/02/skos/core#definition'),
		"skos:altLabel": $rdf.sym('http://www.w3.org/2004/02/skos/core#altLabel'),
		"skos:prefLabel": $rdf.sym('http://www.w3.org/2004/02/skos/core#prefLabel'),
		"owl:annotatedSource": ns.owl('annotatedSource'),
		"owl:annotatedProperty": ns.owl('annotatedProperty'),
		"owl:annotatedTarget": ns.owl('annotatedTarget'),
		"rdf:reifies": ns.rdf('reifies')
	  };
  return annotationPropertyTypes[axiomSymbol] || $rdf.sym(axiomSymbol);
}

// ---- main: AnnotationAssertion with optional axiom annotations ----
function addAnnotationAssertionWithAxiomAnnotations(store, ax, individualTerm) {
    const OWL = $rdf.Namespace('http://www.w3.org/2002/07/owl#');
    const RDF = $rdf.Namespace('http://www.w3.org/1999/02/22-rdf-syntax-ns#');
    
  // ax.axiom: [ predSymbolNode, subjNode, objNode, langNode, optionalAnnotationsNode ]
  if (typeof ax?.axiom?.[1]?.IRI === "undefined") return;

  const subj = individualTerm(ax.axiom[1].IRI);
  const pred = predFromAxiomSymbol(ax.axiom[0]?.axiomSymbol);

  const objTerm = termFromValueOrIRI(ax.axiom[2], ax.axiom[3], individualTerm);
  if (!subj || !pred || !objTerm) return;

  // 1) add the base triple (AnnotationAssertion)
  store.add(subj, pred, objTerm);

  // 2) if axiom annotations exist, reify with owl:Axiom and add them
  const annList = ax.axiom?.[4]?.axiom;
  if (Array.isArray(annList) && annList.length > 0) {
    const axiomBNode = $rdf.blankNode();

    store.add(axiomBNode, RDF("type"), OWL("Axiom"));
    store.add(axiomBNode, OWL("annotatedSource"), subj);
    store.add(axiomBNode, OWL("annotatedProperty"), pred);
    store.add(axiomBNode, OWL("annotatedTarget"), objTerm);

    for (const ann of annList) {
      // ann example:
      // { type:"Annotation", axiomSymbol:"rdfs:range", axiom:{IRI:"..."} }
      // { type:"Annotation", axiomSymbol:"owl:maxCardinality", axiom:{Number:1} }
      const annPred = predFromAxiomSymbol(ann?.axiomSymbol);
      const annObj = termFromValueOrIRI(ann?.axiom, ann?.language ? { language: ann.language } : null, individualTerm);

      if (annPred && annObj) {
        store.add(axiomBNode, annPred, annObj);
      }
    }
  }
}


function makeLiteral_RDFlib($rdf, ax) {
  const val = ax.axiom[2]?.value ?? "";
  const type = ax.axiom[3]?.type;
  const language = ax.axiom[3]?.language;
  if (language) return $rdf.literal(val, language);

  if (type === "http://www.w3.org/2001/XMLSchema#boolean") {
    const lex = String(val).trim();

    if (lex === "true" || lex === "1")
      return $rdf.literal(true);

    if (lex === "false" || lex === "0")
      return $rdf.literal(false);

    throw new Error("Invalid xsd:boolean lexical form: " + lex);
  }

  if (type)
    return $rdf.literal(val, $rdf.sym(type));

  return $rdf.literal(val);
}

function makeQualifierLiteral_RDFlib($rdf, ann, individualTerm) {
  const value = ann.value ?? "";
  if (ann.IRI != null) return individualTerm(ann.IRI);
  if (ann.language) return $rdf.literal(value, ann.language);
  const type = ann.type === "Annotation" ? undefined : ann.type;

  if (type === "http://www.w3.org/2001/XMLSchema#boolean") {
    const lexical = String(value).trim();
    if (lexical === "true" || lexical === "1") {
      return $rdf.literal(true);
    }
    if (lexical === "false" || lexical === "0") {
      return $rdf.literal(false);
    }
    throw new Error("Invalid xsd:boolean qualifier lexical form: " + lexical);
  }

  return type
    ? $rdf.literal(value, $rdf.sym(type))
    : $rdf.literal(value);
}
