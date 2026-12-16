import { Meteor } from 'meteor/meteor';
import { EJSON } from 'meteor/ejson';
import { MongoInternals } from 'meteor/mongo';
import { Random } from 'meteor/random';
import { is_project_member, is_project_version_admin } from '../../../libs/platform/user_rights.js';
import { is_public_diagram, get_unknown_public_user_name } from '../../../platform/server/_helpers.js';
import {
  Compartments, CompartmentTypes, DiagramFiles, DiagramLogs, Diagrams, Elements, ElementsSections, ElementTypes
} from '../../../db/platform/collections';
import { DELETABLE_BOX_TYPES, boxDeletionTextMatcher } from './syncBoxDependencies.js';
import './syncConnectedAnnotation_OWLGrEd.js';

const propertyGraphicFields = ['location','points','style','styleId','data','targetId',
  'layoutSettings','startElement','endElement'];

function propertyGraphicInput(row) { return row?.input ?? row?.value; }

function propertyNameIri(input, prefixes, datatype = false) {
  if (typeof input!=='string' || !input.trim()) return null;
  const name = input.trim();
  if (/^<[^<>\s]+>$/.test(name)) return name.slice(1,-1);
  if (/^(?:https?:\/\/|urn:)/i.test(name)) return name;
  const builtins = {xsd:'http://www.w3.org/2001/XMLSchema#',rdf:'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
    rdfs:'http://www.w3.org/2000/01/rdf-schema#',owl:'http://www.w3.org/2002/07/owl#'};
  const colon = name.indexOf(':');
  if (colon>=0) {
    const prefix=name.slice(0,colon);
    const base=prefixes[prefix] ?? builtins[prefix];
    return base ? base+name.slice(colon+1) : null;
  }
  if (datatype && /^(string|boolean|decimal|integer|float|double|dateTime|date|time|long|int|short|byte|nonNegativeInteger|positiveInteger|nonPositiveInteger|negativeInteger|unsignedLong|unsignedInt|unsignedShort|unsignedByte|anyURI|language|normalizedString|token|duration)$/.test(name))
    return builtins.xsd+name;
  return prefixes[''] ? prefixes['']+name : null;
}

function simplePropertyCell(value) {
  if (value==null || value===false) return true;
  if (typeof value==='string') return ['', 'false', '[]', '{}'].includes(value.trim());
  if (typeof value!=='object') return false;
  return Object.entries(value).every(([key,cell])=>
    ['_id','style','styleId','index'].includes(key) || simplePropertyCell(cell));
}

const annotationRootsByOwner = {
  Generalization:['Annotation'], AssocToFork:['Annotation'], InstanceOf:['Annotation'],
  DisjointClasses:['Annotation'], DifferentIndivids:['Annotation'],
  GeneralizationProperty:['Annotation'], LinkObject:['Annotation','AnnotationInv'],
  SameAsIndivids:['Annotation']
};

function axiomAnnotationCells(row, root) {
  const subs = row.subCompartments;
  const container = subs?.[root];
  if (!container || Object.keys(subs).length!==1 ||
      (Object.hasOwn(container,root) && Object.keys(container).length!==1)) return null;
  const cells = container[root] ?? container;
  return cells && typeof cells==='object' && !Array.isArray(cells) &&
    Object.keys(cells).every(name=>['AnnotationType','Value','Language'].includes(name)) ? cells : null;
}

function plainAxiomAnnotationCells(row, root) {
  const cells = axiomAnnotationCells(row,root);
  return cells && Object.values(cells).every(cell=>cell && typeof cell==='object' && !Array.isArray(cell) &&
    Object.entries(cell).every(([key,value])=>['input','value'].includes(key) &&
      (value==null || typeof value==='string')));
}

function knownAxiomAnnotation(row, root) {
  const cells = axiomAnnotationCells(row,root);
  return cells && ['AnnotationType','Value'].every(field=>{
    const value = propertyGraphicInput(cells[field]);
    return typeof value==='string' && value.length>0;
  });
}

function emptyAxiomAnnotation(row, root) {
  const cells = axiomAnnotationCells(row,root);
  const blank = value=>value == null || value==='';
  return cells && blank(row.input) && blank(row.value) && Object.values(cells).every(cell=>
    cell && typeof cell==='object' && !Array.isArray(cell) &&
    Object.keys(cell).every(key=>['input','value'].includes(key)) && blank(cell.input) && blank(cell.value));
}

const reviewedEntityAnnotationBoxes = new Set(['Class','Object','ObjectProperty','DataProperty','AnnotationProperty','DataType']);
const reviewedAnnotationAnchors = new Set([
  'Name','NameInv','Property','InvProperty','IsNegativeAssertion','InvIsNegativeAssertion','EquivalentClasses'
]);
const reviewedAnnotationRoots = {
  ...annotationRootsByOwner, Association:['Annotation','AnnotationInv'],
  EquivalentClass:['Annotation'], Disjoint:['Annotation'], ComplementOf:['Annotation'],
  SameAsIndivid:['Annotation'], DifferentIndivid:['Annotation'], EquivalentClasses:['Annotation']
};

function annotationListForReview(cell) {
  if (!cell || typeof cell!=='object' || Object.keys(cell).some(key=>!['input','value'].includes(key))) return null;
  const lists = [cell.input,cell.value].flatMap(value=>{
    try {
      const parsed = Array.isArray(value)?value:JSON.parse(value);
      return Array.isArray(parsed)?[parsed]:[];
    } catch { return []; }
  });
  return lists[0] && (lists.length===1 || EJSON.equals(lists[0],lists[1])) ? lists[0] : null;
}

async function removeVerifiedAnnotation(scope,diagramTypeId,owner,type,row,review) {
  const defer = reason=>({status:'deferred',reason});
  const changed = 'The live annotation, its owner, or the axiom endpoints changed after Review';
  const {evidence,annotationRoots,expected,dependencies,attributeEdit} = review;
  const validRow = item=>typeof item?.compartmentId==='string' && typeof item.compartmentTypeId==='string';
  const entity = reviewedEntityAnnotationBoxes.has(type.name);
  const allowed = entity ? ['Annotation','Comment',...(type.name==='Class'?['Attributes']:[])] :
    reviewedAnnotationRoots[type.name] ?? [];
  if (!allowed.includes(row.name) || !Array.isArray(evidence) || !evidence.length ||
      !Array.isArray(annotationRoots) || !annotationRoots.includes(row.name) ||
      !annotationRoots.every(root=>allowed.includes(root)) || !Array.isArray(expected) || !expected.every(validRow))
    return defer('The annotation Review snapshot is incomplete or this owner has no reviewed annotation root');
  const definitions = await CompartmentTypes.find({diagramTypeId}).fetchAsync();
  const equalFields = (current,saved,fields)=>fields.every(field=>EJSON.equals(current[field]??null,saved[field]??null));
  const selector = (id,rootNames,elementTypeId)=>({elementId:id,compartmentTypeId:{$in:definitions
    .filter(definition=>definition.elementTypeId===elementTypeId && rootNames.includes(definition.name))
    .map(definition=>definition._id)}});
  const verifyRows = async (id,elementTypeId,roots,expected)=>{
    if (!Array.isArray(expected) || !expected.every(validRow)) return false;
    const index = new Map(expected.map(item=>[item.compartmentId,item]));
    const live = await Compartments.find(selector(id,roots,elementTypeId)).fetchAsync();
    return index.size===expected.length && live.length===expected.length && live.every(item=>{
      const saved = index.get(item._id);
      return saved && saved.compartmentTypeId===item.compartmentTypeId && equalFields(item,scope,Object.keys(scope)) &&
        equalFields(item,saved,axiomAnnotationRowFields) &&
        definitions.some(definition=>definition._id===item.compartmentTypeId && definition.name===saved.name);
    });
  };
  if (!expected.some(item=>item.compartmentId===row.compartmentId && item.name===row.name &&
      item.compartmentTypeId===row.compartmentTypeId && equalFields(item,row,axiomAnnotationRowFields)) ||
      !await verifyRows(owner._id,owner.elementTypeId,annotationRoots,expected)) return defer(changed);
  const witness = new Set();
  for (const item of evidence) {
    const {graphic,roots,rows} = item ?? {};
    if (!graphic?.elementId || witness.has(graphic.elementId) || !Array.isArray(roots) ||
        !roots.every(name=>reviewedAnnotationAnchors.has(name))) return defer(changed);
    const live = await Elements.findOneAsync({_id:graphic.elementId,...scope,elementTypeId:graphic.elementTypeId,type:graphic.type});
    if (!live || !equalFields(live,graphic,propertyGraphicFields) ||
        !await verifyRows(graphic.elementId,graphic.elementTypeId,roots,rows)) return defer(changed);
    witness.add(graphic.elementId);
  }
  if (!witness.has(owner._id) || (!entity && !Array.isArray(dependencies))) return defer(changed);
  if (dependencies) {
    const lines = await Elements.find({$or:['startElement','endElement','targetId'].map(key=>({[key]:owner._id}))}).fetchAsync();
    if (!Array.isArray(dependencies) || lines.length!==dependencies.length ||
        lines.some(line=>!dependencies.some(saved=>saved?.elementId===line._id && witness.has(line._id) &&
          line.elementTypeId===saved.elementTypeId && equalFields(line,saved,propertyGraphicFields)))) return defer(changed);
    if (owner.type==='Line' && (!witness.has(owner.startElement) || !witness.has(owner.endElement) || lines.length))
      return defer(changed);
  }

  const filter = {_id:row.compartmentId,elementId:owner._id,compartmentTypeId:row.compartmentTypeId,...scope,
    ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))};
  const success = {status:'removed',compartmentId:row.compartmentId};
  if (row.name==='Comment') {
    if (row.subCompartments!=null || typeof propertyGraphicInput(row)!=='string') return defer(changed);
    return await Compartments.updateAsync(filter,{$set:{input:'',value:'',valueLC:''}})===1 ? success : defer(changed);
  }
  if (row.name==='Attributes') {
    const old = row.subCompartments?.Attributes?.Attributes;
    const after = attributeEdit?.subCompartments?.Attributes?.Attributes;
    const beforeList = annotationListForReview(old?.Annotation);
    const afterList = annotationListForReview(after?.Annotation);
    const omit = cells=>Object.fromEntries(Object.entries(cells).filter(([name])=>name!=='Annotation'));
    if (!beforeList || !afterList || !EJSON.equals(omit(old),omit(after)) ||
        Object.keys(row.subCompartments).length!==1 || Object.keys(row.subCompartments.Attributes).length!==1 ||
        Object.keys(attributeEdit.subCompartments).length!==1 || Object.keys(attributeEdit.subCompartments.Attributes).length!==1 ||
        typeof attributeEdit.input!=='string' || typeof attributeEdit.value!=='string') return defer(changed);
    const matches = beforeList.flatMap((item,index)=>EJSON.equals(item,attributeEdit.item)?[index]:[]);
    if (matches.length!==1 || !EJSON.equals(beforeList.filter((_item,index)=>index!==matches[0]),afterList))
      return defer('The Attribute edit would affect other saved annotations');
    const {input,value,subCompartments} = attributeEdit;
    return await Compartments.updateAsync(filter,{$set:{input,value,valueLC:value.toLowerCase(),subCompartments}})===1 ?
      success : defer(changed);
  }
  if (!knownAxiomAnnotation(row,row.name) || !plainAxiomAnnotationCells(row,row.name)) return defer(changed);
  return await Compartments.removeAsync(filter)===1 ? success : defer(changed);
}

const axiomAnnotationRowFields = ['input','value','subCompartments','index','style','styleId'];

async function retirePropertyGraphic(userId, list, session) {
  const {diagramId,projectId,versionId,diagramTypeId,source,replacement,identity,checkOnly} = list;
  const deferred = reason => ({status:'deferred',reason});
  const reviewed = list.reviewed===true;
  const elementStore = reviewCollection(Elements,reviewed,session);
  const compartmentStore = reviewCollection(Compartments,reviewed,session);
  const diagramStore = reviewCollection(Diagrams,reviewed,session);
  const fieldStore = reviewCollection(CompartmentTypes,reviewed,session);
  const typeStore = reviewCollection(ElementTypes,reviewed,session);
  const fileStore = reviewCollection(DiagramFiles,reviewed,session);
  const sectionStore = reviewCollection(ElementsSections,reviewed,session);
  const logStore = reviewCollection(DiagramLogs,reviewed,session);
  const scope = {diagramId,projectId,versionId};
  const diagram = await diagramStore.findOneAsync({_id:diagramId,projectId,versionId});
  if (!diagram || diagram.diagramTypeId!==diagramTypeId) return deferred('The property diagram or version changed');
  const typeList = await typeStore.find({diagramTypeId}).fetchAsync();
  const compartmentList = await fieldStore.find({diagramTypeId}).fetchAsync();
  const types = new Map(typeList.map(t=>[t._id,t.name]));
  const names = new Map(compartmentList.map(t=>[t._id,t.name]));
  const neighbors = id => elementStore.find({$or:[{startElement:id},{endElement:id},{targetId:id}]}).fetchAsync();
  const attached = async id => !!(await fileStore.findOneAsync({elementId:id}) ||
    await sectionStore.findOneAsync({elementId:id}) || await typeStore.findOneAsync({elementId:id}));
  const read = async id => {
    if (typeof id!=='string' || !id) return null;
    const element = await elementStore.findOneAsync({_id:id,...scope});
    if (!element) return null;
    const rows = await compartmentStore.find({elementId:id}).fetchAsync();
    if (rows.some(row=>row.diagramId!==diagramId || row.projectId!==projectId || row.versionId!==versionId))
      return null;
    return {element,rows,type:types.get(element.elementTypeId)};
  };
  const exact = (snapshot, actual, rowOnly = false) => {
    if (!snapshot?.graphic || !actual || !Array.isArray(snapshot.rows)) return false;
    const {graphic,rows} = snapshot;
    const {element,type} = actual;
    if (element._id!==graphic.elementId || element.type!==graphic.type ||
        element.elementTypeId!==graphic.elementTypeId || type!==graphic.elementTypeName ||
        !propertyGraphicFields.every(field=>EJSON.equals(element[field]??null,graphic[field]??null))) return false;
    const relevant = rowOnly ? actual.rows.filter(row=>row._id===snapshot.compartmentId) : actual.rows;
    const indexed = new Map(relevant.map(row=>[row._id,row]));
    return relevant.length===rows.length && new Set(rows.map(row=>row.compartmentId)).size===rows.length &&
      rows.every(old=>{
        const live=indexed.get(old.compartmentId);
        return live && old.compartmentTypeId===live.compartmentTypeId && old.name===names.get(live.compartmentTypeId) &&
          ['input','value','subCompartments','index','style','styleId'].every(field=>
            EJSON.equals(old[field]??null,live[field]??null));
      });
  };
  const only = (record, field) => {
    const entries = (record?.rows ?? []).filter(row=>names.get(row.compartmentTypeId)===field);
    return entries.length===1 ? entries[0] : null;
  };
  const hasReferences = async (iri,kind,skipRowIds) => {
    const indexed = new Map((await elementStore.find(scope).fetchAsync())
      .map(item=>[item._id,{...item,elementTypeName:types.get(item.elementTypeId)}]));
    const allRows = await compartmentStore.find(scope).fetchAsync();
    const references = boxDeletionTextMatcher(iri,prefixes,kind);
    return allRows.some(row=>!skipRowIds.has(row._id) &&
      references(indexed.get(row.elementId),{...row,name:names.get(row.compartmentTypeId)}));
  };
  const prefixes = identity?.prefixes;
  const validIdentity = identity && ['object','data'].includes(identity.kind) &&
    [identity.iri,identity.domainId,identity.range].every(v=>typeof v==='string' && !!v) &&
    prefixes && typeof prefixes==='object' && !Array.isArray(prefixes);
  const expectedBox = identity?.kind==='data'?'DataProperty':'ObjectProperty';
  const isNamed = (record,type,iri) => record?.type===type && typeof iri==='string' &&
    propertyNameIri(propertyGraphicInput(only(record,'Name')),prefixes)===iri;
  const validRoute = (from,to,points) => validOrthogonalPoints(points) &&
    routeEndpointMatchesBox(from.element.location,from.element.location,points[0],points[1]) &&
    routeEndpointMatchesBox(to.element.location,to.element.location,points.at(-2),points.at(-1));
  const reroute = async (element,fromId,toId,points) => {
    const filter = {_id:element._id,...scope,elementTypeId:element.elementTypeId,type:'Line',
      ...Object.fromEntries(propertyGraphicFields.map(field=>[field,{$eq:element[field]??null}]))};
    return await elementStore.updateAsync(filter,{$set:{startElement:fromId,endElement:toId,points}})===1 ?
      {status:'updated',elementId:element._id} : deferred('The property line changed before writing');
  };
  const verifiedRepresentation = async (ref, record, links = []) => {
    if (!validIdentity || !record) return false;
    const {element,rows,type} = record;
    if (ref.compartmentId) {
      const row = rows.find(row=>row._id===ref.compartmentId);
      const cells = row?.subCompartments?.Attributes?.Attributes;
      const root = names.get(row?.compartmentTypeId);
      if (type!=='Class' || root!=='Attributes' || element._id!==identity.domainId || !cells ||
          Object.keys(row.subCompartments).length!==1 || Object.keys(row.subCompartments.Attributes).length!==1)
        return false;
      return propertyNameIri(propertyGraphicInput(cells.Name),prefixes)===identity.iri &&
        propertyNameIri(propertyGraphicInput(cells.Type),prefixes,identity.kind==='data')===identity.range &&
        Object.entries(cells).every(([key,cell])=>['Name','Type'].includes(key) || simplePropertyCell(cell));
    }
    if (element.targetId || !simplePropertyCell(element.data) || await attached(element._id)) return false;
    const name = propertyGraphicInput(only(record,'Name'));
    if (propertyNameIri(name,prefixes)!==identity.iri) return false;
    if (type==='Association') return identity.kind==='object' && element.type==='Line' &&
      element.startElement===identity.domainId && element.endElement===identity.rangeId &&
      !(await neighbors(element._id)).length &&
      rows.every(row=>names.get(row.compartmentTypeId)==='Name' ? simplePropertyCell(row.subCompartments) :
        [row.input,row.value,row.subCompartments].every(simplePropertyCell));
    if (type!==expectedBox || element.type!=='Box') return false;
    if (rows.some(row=>!['Name','Domain','Range'].includes(names.get(row.compartmentTypeId)) &&
        ![row.input,row.value,row.subCompartments].every(simplePropertyCell))) return false;
    const scalars = rows.filter(row=>['Name','Domain','Range'].includes(names.get(row.compartmentTypeId)));
    if (new Set(scalars.map(row=>names.get(row.compartmentTypeId))).size!==scalars.length ||
        scalars.some(row=>!simplePropertyCell(row.subCompartments))) return false;
    const domainText = propertyGraphicInput(only(record,'Domain'));
    const rangeText = propertyGraphicInput(only(record,'Range'));
    const domain = propertyNameIri(domainText,prefixes);
    const range = propertyNameIri(rangeText,prefixes,identity.kind==='data');
    if ((!simplePropertyCell(domainText) && !domain) || (!simplePropertyCell(rangeText) && !range))
      return false;
    const incident = await neighbors(element._id);
    if (!EJSON.equals(incident.map(line=>line._id).sort(),links.map(link=>link.graphic?.elementId).sort()))
      return false;
    let domainLine=false, rangeLine=false;
    for (const link of links) {
      const connection = await read(link.graphic?.elementId);
      const point = connection?.element;
      if (!exact(link,connection) || connection.type!=='linePropertyClass' || connection.rows.length ||
          point.type!=='Line' || (await neighbors(point._id)).length || await attached(point._id))
        return false;
      if (!domainLine && point.startElement===identity.domainId && point.endElement===element._id) domainLine=true;
      else if (!rangeLine && identity.kind==='object' &&
          point.startElement===element._id && point.endElement===identity.rangeId) rangeLine=true;
      else return false;
    }
    return (domainLine || domain===identity.domain) && (!domain || domain===identity.domain) &&
      (rangeLine || range===identity.range) && (!range || range===identity.range);
  };

  const id = source?.graphic?.elementId;
  if (typeof id!=='string' || !id) return deferred('The source property graphic is missing');
  const current = await read(id);
  if (!exact(source,current,!!source.compartmentId)) return deferred('The source property graphic or rows became stale');
  const connector = ['linePropertyClass','GeneralizationProperty'].includes(current.type);
  if (connector) {
    const {element,rows,type} = current;
    const ends = [await read(element.startElement),await read(element.endElement)];
    const [from,to] = ends.map(record=>record?.type);
    const property = value=>['ObjectProperty','DataProperty'].includes(value);
    const association = ends.find(record=>record?.type==='Association');
    const simpleRole = association && !!propertyGraphicInput(only(association,'Name')) &&
      association.rows.filter(row=>names.get(row.compartmentTypeId)==='NameInv').length<=1 &&
      simplePropertyCell(propertyGraphicInput(only(association,'NameInv')));
    const recognized = type==='GeneralizationProperty' ? property(from) && from===to ||
      [from,to].includes('ObjectProperty') && !!simpleRole :
      from==='Class' && property(to) || from==='ObjectProperty' && to==='Class' ||
      from==='DataProperty' && to==='DataType';
    const annotationOnly = list.allowAnnotationRemoval === true && type==='GeneralizationProperty' &&
      from==='ObjectProperty' && to==='ObjectProperty' &&
      rows.every(row=>names.get(row.compartmentTypeId)==='Annotation' &&
        (emptyAxiomAnnotation(row,'Annotation') || knownAxiomAnnotation(row,'Annotation') &&
          (!reviewed || plainAxiomAnnotationCells(row,'Annotation'))));
    if (!recognized || (rows.length && !annotationOnly) || element.type!=='Line' || element.targetId || !simplePropertyCell(element.data) ||
        (await neighbors(id)).length || await attached(id))
      return deferred('The connector has unsupported endpoints, data or dependencies');
    if (reviewed && list.edit==='rerouteEndpoint') {
      const domain = list.endpoint==='domain', range = list.endpoint==='range';
      const box = domain ? ends[1] : ends[0], old = domain ? ends[0] : ends[1];
      const next = await read(list.nextPeer?.id);
      if (type!=='linePropertyClass' || !['object','data'].includes(identity?.kind) || !prefixes || (!domain && !range) ||
          (range && identity.kind==='data') || !isNamed(box,expectedBox,identity.iri) ||
          !isNamed(old,'Class',list.oldPeer) || !isNamed(next,'Class',list.nextPeer.iri) || old.element._id===next.element._id)
        return deferred('The reviewed property connector endpoints changed');
      const [start,end] = domain ? [next,box] : [box,next];
      const points = list.points;
      if (!validRoute(start,end,points)) return deferred('The property connector replacement route changed');
      const peer = await elementStore.findOneAsync({...scope,elementTypeId:element.elementTypeId,
        startElement:start.element._id,endElement:end.element._id});
      if (peer) return deferred('A connector already represents these property endpoints');
      return reroute(element,start.element._id,end.element._id,points);
    }
    if (list.edit) return deferred('The requested edit does not apply to a property connector');
  } else {
    const domain = validIdentity && await read(identity.domainId);
    const range = validIdentity && identity.kind==='object' && await read(identity.rangeId);
    if (!domain || domain.type!=='Class' ||
        propertyNameIri(propertyGraphicInput(only(domain,'Name')),prefixes)!==identity.domain ||
        (identity.kind==='object' && (!range || range.type!=='Class' ||
          propertyNameIri(propertyGraphicInput(only(range,'Name')),prefixes)!==identity.range)))
      return deferred('The Class endpoints for migration changed');
    if (reviewed && list.edit==='inverse') {
      const {element,rows,type} = current;
      const inverse = only(current,'NameInv'), forward = only(current,'Name');
      const field = typeList.find(item=>item._id===element.elementTypeId);
      const arrow = field?.styles?.find(style=>style.name==='Association_direct')?.startShapeStyle?.shape;
      if (type!=='Association' || element.type!=='Line' || element.targetId ||
          element.startElement!==identity.domainId || element.endElement!==identity.rangeId ||
          propertyNameIri(propertyGraphicInput(forward),prefixes)!==identity.iri ||
          propertyNameIri(propertyGraphicInput(inverse),prefixes)!==list.obsolete || !arrow ||
          rows.some(row=>(names.get(row.compartmentTypeId)?.endsWith('Inv') || !names.get(row.compartmentTypeId)) &&
            (row._id===inverse?._id ? !simplePropertyCell(row.subCompartments) :
              ![row.input,row.value,row.subCompartments].every(simplePropertyCell))) ||
          await attached(id) || (await neighbors(id)).length)
        return deferred('The reviewed NameInv role or its dependencies changed');
      if (await hasReferences(list.obsolete,'ObjectProperty',new Set([inverse._id])))
        return deferred('A live diagram row still references the inverse property');
      if (!session) return commitReviewedChange(next=>retirePropertyGraphic(userId,list,next),deferred,'Clearing the reviewed inverse role');
      const changed = ()=>new Meteor.Error('sync-reviewed-property-changed','The reviewed inverse role changed before writing');
      const rowFilter = {_id:inverse._id,...scope,elementId:id,compartmentTypeId:inverse.compartmentTypeId,
        ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:inverse[field]??null}]))};
      const lineFilter = {_id:id,...scope,type:'Line',elementTypeId:element.elementTypeId,
        ...Object.fromEntries(propertyGraphicFields.map(field=>[field,{$eq:element[field]??null}]))};
      const style = {...element.style,startShapeStyle:{...element.style?.startShapeStyle,shape:arrow}};
      if (await compartmentStore.updateAsync(rowFilter,{$set:{input:'',value:'',valueLC:''}})!==1 ||
          await elementStore.updateAsync(lineFilter,{$set:{style}})!==1) throw changed();
      return {status:'updated',elementId:id};
    }
    if (reviewed && list.edit==='attributeRange' && source.compartmentId) {
      const row = current.rows.find(row=>row._id===source.compartmentId);
      const old = row?.subCompartments?.Attributes?.Attributes;
      const after = list.after;
      const next = after?.subCompartments?.Attributes?.Attributes;
      const withoutType = value=>Object.fromEntries(Object.entries(value).filter(([name])=>name!=='Type'));
      const {kind} = identity;
      const nextIri = propertyNameIri(propertyGraphicInput(next?.Type),prefixes,kind==='data');
      if (current.type!=='Class' || id!==identity.domainId || names.get(row?.compartmentTypeId)!=='Attributes' ||
          !old || !next || !EJSON.equals(withoutType(old),withoutType(next)) ||
          Object.keys(row.subCompartments).length!==1 || Object.keys(row.subCompartments.Attributes).length!==1 ||
          Object.keys(after.subCompartments).length!==1 || Object.keys(after.subCompartments.Attributes).length!==1 ||
          !Object.keys(next.Type ?? {}).every(name=>['input','value'].includes(name)) ||
          propertyNameIri(propertyGraphicInput(old.Name),prefixes)!==identity.iri ||
          propertyNameIri(propertyGraphicInput(old.Type),prefixes,kind==='data')!==identity.range ||
          nextIri!==(list.nextRange?.iri ?? null) || (kind==='object' && !nextIri) ||
          [after.input,after.value].some(value=>typeof value!=='string'))
        return deferred('The reviewed Attribute Type or its other fields changed');
      if (kind==='object') {
        const endpoint = await read(list.nextRange?.id);
        if (endpoint?.type!=='Class' ||
            propertyNameIri(propertyGraphicInput(only(endpoint,'Name')),prefixes)!==nextIri)
          return deferred('The new Attribute range Class changed');
      }
      const filter = {_id:row._id,...scope,elementId:id,compartmentTypeId:row.compartmentTypeId,
        ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))};
      const {input,value,subCompartments} = after;
      if (await compartmentStore.updateAsync(filter,{$set:{input,value,valueLC:value.toLowerCase(),subCompartments}})!==1)
        return deferred('The Attribute Type changed before writing');
      return {status:'updated',elementId:id,compartmentId:row._id};
    }
    if (!await verifiedRepresentation(source,current,source.links))
      return deferred('The old property representation has additional semantics or dependencies');
    if (reviewed && list.edit==='reroute' && current.type==='Association') {
      const {id:fromId,iri:fromIri} = list.nextDomain ?? {};
      const {id:toId,iri:toIri} = list.nextRange ?? {};
      const from = await read(fromId), to = await read(toId);
      const points = list.points;
      if (!isNamed(from,'Class',fromIri) || !isNamed(to,'Class',toIri) || !validRoute(from,to,points))
        return deferred('The Association replacement endpoints or route changed');
      const peers = await elementStore.find({...scope,elementTypeId:current.element.elementTypeId,
        $or:[{startElement:fromId,endElement:toId},{startElement:toId,endElement:fromId}]}).fetchAsync();
      for (const peer of peers) {
        if (peer._id===id) continue;
        const record = await read(peer._id);
        const roles = peer.startElement===fromId && peer.endElement===toId ? ['Name'] : ['NameInv'];
        if (fromId===toId) roles.push('NameInv');
        if (roles.some(role=>propertyNameIri(propertyGraphicInput(only(record,role)),prefixes)===identity.iri))
          return deferred('Another Association represents the replacement endpoints');
      }
      return reroute(current.element,fromId,toId,points);
    }
    if (reviewed && list.edit==='moveAttribute' && source.compartmentId) {
      const dest = await read(list.nextDomain?.id);
      const row = current.rows.find(row=>row._id===source.compartmentId);
      if (dest?.type!=='Class' || dest.element.elementTypeId!==current.element.elementTypeId || dest.element._id===id ||
          propertyNameIri(propertyGraphicInput(only(dest,'Name')),prefixes)!==list.nextDomain.iri)
        return deferred('The destination Class or its Attributes type changed');
      const rows = dest.rows.filter(candidate=>candidate.compartmentTypeId===row.compartmentTypeId);
      if (rows.some(candidate=>propertyNameIri(propertyGraphicInput(
        candidate.subCompartments?.Attributes?.Attributes?.Name),prefixes)===identity.iri))
        return deferred('The destination Class already has this Attribute');
      const filter = {_id:row._id,...scope,elementId:id,compartmentTypeId:row.compartmentTypeId,
        ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))};
      const index = Math.max(row.index??0,...rows.map(item=>(item.index??0)+1));
      if (await compartmentStore.updateAsync(filter,{$set:{elementId:dest.element._id,index}})!==1)
        return deferred('The source Attribute changed before writing');
      return {status:'updated',elementId:dest.element._id,compartmentId:row._id};
    }
    if (reviewed && list.edit==='rollbackMigration') {
      const original = replacement && await read(replacement.elementId);
      const oldRow = original?.rows.find(row=>row._id===replacement.compartmentId);
      const stillPresent = original && (replacement.compartmentId ?
        original.type==='Class' && names.get(oldRow?.compartmentTypeId)==='Attributes' &&
        original.element._id===identity.domainId &&
        propertyNameIri(propertyGraphicInput(oldRow.subCompartments?.Attributes?.Attributes?.Name),prefixes)===identity.iri :
        propertyNameIri(propertyGraphicInput(only(original,'Name')),prefixes)===identity.iri &&
          (original.type===expectedBox || original.type==='Association' &&
            original.element.startElement===identity.domainId && original.element.endElement===identity.rangeId));
      if (!stillPresent || (original.element._id===id && replacement.compartmentId===source.compartmentId))
        return deferred('The previous representation is no longer available for migration rollback');
    } else if (!checkOnly && !(reviewed && list.edit==='remove' && (source.compartmentId || current.type==='Association'))) {
      const target = replacement && await read(replacement.elementId);
      if (!target || (target.element._id===id && replacement.compartmentId===source.compartmentId) ||
          !await verifiedRepresentation(replacement,target,replacement.links))
        return deferred('The replacement property representation could not be verified');
    }
  }
  if (reviewed && !session && !source.compartmentId && ((source.links?.length ?? 0) || source.rows.length))
    return commitReviewedChange(next=>retirePropertyGraphic(userId,list,next),deferred,
      'Removing the reviewed property graphics');
  if (checkOnly) return {status:'verified'};
  if (reviewed && list.edit==='remove' && !connector &&
      await hasReferences(identity.iri,expectedBox,new Set(source.rows.map(row=>row.compartmentId))))
    return deferred('A live diagram row still references the property');
  if (source.compartmentId) {
    const row = current.rows.find(row=>row._id===source.compartmentId);
    const selector = {_id:row._id,...scope,elementId:id,compartmentTypeId:row.compartmentTypeId};
    for (const field of ['input','value','subCompartments','index','style','styleId'])
      selector[field] = {$eq:row[field]??null};
    if (await compartmentStore.removeAsync(selector)!==1) return deferred('The Attribute row became stale');
    return {status:'removed',compartmentIds:[row._id],elementIds:[]};
  }

  const removed = [];
  for (const item of [...(source.links || []),source]) {
    const graphic = item.graphic;
    if (!exact(item,await read(graphic.elementId)) || (await neighbors(graphic.elementId)).length) {
      if (reviewed && session)
        throw new Meteor.Error('sync-reviewed-property-changed','The property graphic gained a dependency or became stale');
      if (!removed.length) return deferred('The property graphic gained a dependency or became stale');
      throw new Meteor.Error('sync-property-stale','Property dependencies changed after connector removal');
    }
    const selector = {_id:graphic.elementId,...scope,elementTypeId:graphic.elementTypeId,type:graphic.type};
    for (const field of propertyGraphicFields) selector[field] = {$eq:graphic[field]??null};
    if (reviewed) for (const row of item.rows) {
      const filter = {_id:row.compartmentId,...scope,elementId:graphic.elementId,compartmentTypeId:row.compartmentTypeId,
        ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))};
      if (await compartmentStore.removeAsync(filter)!==1)
        throw new Meteor.Error('sync-reviewed-property-changed','A property compartment changed before removal');
    }
    if (await elementStore.removeAsync(selector)!==1) {
      if (reviewed && session)
        throw new Meteor.Error('sync-reviewed-property-changed','A property graphic changed before removal');
      if (!removed.length) return deferred('The property graphic became stale');
      throw new Meteor.Error('sync-property-stale','Property graphics changed after connector removal');
    }
    removed.push(graphic.elementId);
    await logStore.insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
      actionData:{elementNames:[graphic.elementTypeName]}});
  }
  return {status:'removed',elementIds:removed,compartmentIds:[]};
}

const pendingForkChanges = new Set();
const inactiveForkFlag = value => value == null || value===false || value===0 ||
  typeof value==='string' && /^(false|0)?$/i.test(value.trim());

function validOrthogonalPoints(points) {
  if (!Array.isArray(points) || points.length<4 || points.length%2 || !points.every(Number.isFinite)) return false;
  let vertical;
  for (let i=2;i<points.length;i+=2) {
    const sameX=points[i-2]===points[i], sameY=points[i-1]===points[i+1];
    if (sameX===sameY || vertical===sameX) return false;
    vertical=sameX;
  }
  return true;
}

function routeEndpointMatchesBox(bounds, stored, x, y) {
  if (!bounds || !stored || !['x','y','width','height'].every(key=>Number.isFinite(bounds[key])) ||
      bounds.width<=0 || bounds.height<=0 || Math.abs(bounds.x-stored.x)>1 || Math.abs(bounds.y-stored.y)>1)
    return false;
  const right=bounds.x+bounds.width, bottom=bounds.y+bounds.height;
  return x>=bounds.x-1 && x<=right+1 && y>=bounds.y-1 && y<=bottom+1 &&
    [x-bounds.x,x-right,y-bounds.y,y-bottom].some(distance=>Math.abs(distance)<=1);
}

async function changeHorizontalForkBranch(userId, list) {
  const {diagramId,projectId,versionId,diagramTypeId,action,fork,parentLineId,edges,classes,subclassId} = list;
  const deferred = reason=>({status:'deferred',reason});
  const scope = {diagramId,projectId,versionId};
  const matches = (live,snapshot,fields)=>fields.every(field=>EJSON.equals(live[field]??null,snapshot[field]??null));
  const diagram = await Diagrams.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
  if (!diagram) return deferred('The diagram or its project version changed');
  const readConnections = () => Elements.find({$or:[{startElement:fork.elementId},{endElement:fork.elementId}]}).fetchAsync();
  const [types,compartmentTypes,connected] = await Promise.all([
    ElementTypes.find({diagramTypeId}).fetchAsync(),CompartmentTypes.find({diagramTypeId}).fetchAsync(),readConnections()
  ]);
  const typeNames = new Map(types.map(type=>[type._id,type.name]));
  const rowTypes = new Map(compartmentTypes.map(type=>[type._id,type]));
  const exact = (live,graphic,kind,type)=>!!live && !!graphic && live._id===graphic.elementId &&
    live.type===type && live.elementTypeId===graphic.elementTypeId && typeNames.get(live.elementTypeId)===kind &&
    matches(live,scope,['diagramId','projectId','versionId']) && matches(live,graphic,propertyGraphicFields) && !live.targetId;
  const liveFork = await Elements.findOneAsync({_id:fork.elementId,...scope});
  const expected = new Map(edges.map(edge=>[edge?.elementId,edge]));
  const parent = connected.find(line=>line._id===parentLineId);
  if (!exact(liveFork,fork,'HorizontalFork','Box') || !exact(parent,expected.get(parentLineId),'GeneralizationToFork','Line') ||
      parent.startElement!==liveFork._id || expected.size!==edges.length || expected.size!==connected.length)
    return deferred('The HorizontalFork or its parent link changed');
  const children = new Map();
  for (const edge of connected) {
    if (edge._id===parentLineId) continue;
    const child = edge.startElement===liveFork._id ? edge.endElement : edge.startElement;
    if (!exact(edge,expected.get(edge._id),'AssocToFork','Line') || child===parent.endElement ||
        child===liveFork._id || children.has(child)) return deferred('The fork has an unexpected or duplicate connection');
    children.set(child,edge);
  }
  const activeFlag = async () => {
    const parentRows = await Compartments.find({elementId:parentLineId}).fetchAsync();
    return ['Disjoint','Complete'].find(flag=>{
      const rows = parentRows.filter(row=>rowTypes.get(row.compartmentTypeId)?.name===flag);
      return rows.length>1 || rows.some(row=>!inactiveForkFlag(row.input) || !inactiveForkFlag(row.value));
    });
  };
  const checkBeforeWrite = async () => {
    const flag = await activeFlag();
    if (flag) return `Fork ${flag} is enabled or ambiguous; branch edits require Review`;
    const current = await readConnections();
    if (current.length!==expected.size || current.some(edge=>!exact(edge,expected.get(edge._id),
      edge._id===parentLineId?'GeneralizationToFork':'AssocToFork','Line')))
      return 'The fork connections changed before writing';
    return null;
  };
  const peers = await Elements.find({...scope,$or:[{startElement:parent.endElement},{endElement:parent.endElement}]}).fetchAsync();
  if (peers.some(edge=>edge._id!==parentLineId && (typeNames.get(edge.elementTypeId)==='GeneralizationToFork' ||
      (typeNames.get(edge.elementTypeId)==='Generalization' && edge.endElement===parent.endElement))))
    return deferred('The superclass has multiple or mixed graphical owners');
  const endpoints = new Set([parent.endElement,...children.keys(),subclassId]);
  if (subclassId===parent.endElement || endpoints.size!==classes.length)
    return deferred('The fork does not have distinct named Class endpoints');
  for (const entry of classes) {
    const id = entry?.graphic?.elementId;
    if (!endpoints.delete(id)) return deferred('A fork Class endpoint could not be verified');
    const current = await Elements.findOneAsync({_id:id,...scope});
    const names = (await Compartments.find({elementId:id}).fetchAsync()).filter(row=>
      rowTypes.get(row.compartmentTypeId)?.name==='Name');
    const row = names[0], saved = entry.name;
    if (!exact(current,entry.graphic,'Class','Box') || !saved || names.length!==1 || row._id!==saved.compartmentId ||
        row.compartmentTypeId!==saved.compartmentTypeId || !matches(row,saved,axiomAnnotationRowFields) ||
        !matches(row,scope,['diagramId','projectId','versionId']))
      return deferred('A fork Class endpoint or its Name changed');
  }
  const edge = children.get(subclassId);
  if (action==='add') {
    if (edge) return deferred('This subclass already has a branch');
    const {source,target,points} = list.route ?? {};
    const subclass = classes.find(entry=>entry.graphic.elementId===subclassId).graphic;
    if (!validOrthogonalPoints(points) || !routeEndpointMatchesBox(source,subclass.location,points[0],points[1]) ||
        !routeEndpointMatchesBox(target,liveFork.location,points.at(-2),points.at(-1)))
      return deferred('The new branch has no valid orthogonal route');
    const choices = types.filter(type=>type.name==='AssocToFork');
    const type = choices[0], style = type?.styles?.find(item=>item.name==='Default') ?? type?.styles?.[0];
    if (choices.length!==1 || !style) return deferred('The default AssocToFork style is missing or ambiguous');
    const stored = {...scope,diagramTypeId,type:'Line',elementTypeId:type._id,startElement:subclassId,endElement:liveFork._id,
      points,styleId:style.id,layoutSettings:type.layoutSettings ?? {},style:{elementStyle:style.elementStyle,
        startShapeStyle:style.startShapeStyle,endShapeStyle:style.endShapeStyle,lineType:type.lineType ?? 'Orthogonal'}};
    const problem = await checkBeforeWrite();
    if (problem) return deferred(problem);
    const elementId = await Elements.insertAsync(stored);
    return {status:'added',graphic:{...stored,elementId,elementTypeName:'AssocToFork'}};
  }
  if (children.size<=2 || !edge || edge._id!==list.lineId || !simplePropertyCell(edge.data))
    return deferred('The exact branch cannot be removed while keeping at least two subclasses');
  const [rows,attachments,file,section,typeOwned] = await Promise.all([
    Compartments.find({elementId:edge._id}).fetchAsync(),
    Elements.find({$or:[{startElement:edge._id},{endElement:edge._id}]}).fetchAsync(),
    DiagramFiles.findOneAsync({elementId:edge._id}),ElementsSections.findOneAsync({elementId:edge._id}),
    ElementTypes.findOneAsync({elementId:edge._id})
  ]);
  const savedRows = new Map(list.rows.map(row=>[row?.compartmentId,row]));
  if (file || section || typeOwned || attachments.length || rows.length!==savedRows.size || rows.some(row=>{
    const before = savedRows.get(row._id);
    return !before || rowTypes.get(row.compartmentTypeId)?.name!=='Annotation' ||
      row.compartmentTypeId!==before.compartmentTypeId || !matches(row,before,axiomAnnotationRowFields) ||
      !matches(row,scope,['diagramId','projectId','versionId']) ||
      !(emptyAxiomAnnotation(row,'Annotation') || list.allowAnnotations===true && knownAxiomAnnotation(row,'Annotation'));
  })) return deferred('The branch has new or unrelated data, attachments, or annotations kept by sync settings');
  const problem = await checkBeforeWrite();
  if (problem) return deferred(problem);
  const unchanged = Object.fromEntries(propertyGraphicFields.map(field=>[field,{$eq:edge[field]??null}]));
  if (await Elements.removeAsync({_id:edge._id,...scope,elementTypeId:edge.elementTypeId,...unchanged})!==1)
    return deferred('The branch changed before removal');
  if (await Elements.findOneAsync({_id:edge._id}) || await Compartments.findOneAsync({elementId:edge._id}))
    throw new Meteor.Error('sync-fork-branch-delete','The branch and its annotation rows could not be verified as removed');
  await DiagramLogs.insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
    actionData:{elementNames:['AssocToFork']}});
  return {status:'removed'};
}

function reviewCollection(collection,reviewed,session) {
  if (!reviewed) return collection;
  const raw = collection.rawCollection();
  const options = session ? {session} : {};
  return {
    find: filter=>({fetchAsync:()=>raw.find(filter,options).toArray()}),
    findOneAsync: filter=>raw.findOne(filter,options),
    insertAsync: async doc=>(await raw.insertOne({_id:Random.id(),...doc},options)).insertedId,
    updateAsync: async (filter,change)=>(await raw.updateOne(filter,change,options)).matchedCount,
    removeAsync: async filter=>(await raw.deleteOne(filter,options)).deletedCount
  };
}

async function commitReviewedChange(run,defer,label) {
  const elements = Elements.rawCollection();
  const client = elements.client ?? MongoInternals.defaultRemoteCollectionDriver().mongo.client;
  if (typeof client?.withSession!=='function')
    return defer(`${label} requires MongoDB transaction support`);
  try {
    return await client.withSession(session=>session.withTransaction(()=>run(session),
      {readConcern:{level:'snapshot'},writeConcern:{w:'majority'}}
    ));
  } catch (error) {
    if (error.code===20 || error.codeName==='IllegalOperation')
      return defer(`${label} requires a MongoDB replica set`);
    if (['sync-reviewed-fork-changed','sync-reviewed-group-changed','sync-reviewed-property-changed','sync-reviewed-individual-fact-changed','sync-reviewed-box-changed','sync-reviewed-class-assertion-changed'].includes(error.error)) return defer(error.reason);
    throw error;
  }
}

const reviewedIndividualRoles = {
  direct:{property:'Property',flag:'IsNegativeAssertion',note:'Annotation',arrow:'endShapeStyle',otherStyle:'Link_inverse'},
  inverse:{property:'InvProperty',flag:'InvIsNegativeAssertion',note:'AnnotationInv',arrow:'startShapeStyle',otherStyle:'Link_direct'}
};
const reviewedIndividualTextRoots = {
  DataPropertyAssertion:['Property','Value','Type'],
  NegativeDataPropertyAssertion:['Property','Value','Type'],
  SameIndividuals:['Individual'],
  DifferentIndividuals:['Individual']
};

function plainIndividualReviewRow(row,root) {
  const sub = row.subCompartments, wrapper = sub?.[root], cells = wrapper?.[root];
  return cells && !Array.isArray(cells) && typeof cells==='object' &&
    Object.keys(sub).length===1 && Object.keys(wrapper).length===1 &&
    Object.entries(cells).every(([name,cell])=>reviewedIndividualTextRoots[root].includes(name) &&
      cell && typeof cell==='object' && !Array.isArray(cell) &&
      Object.entries(cell).every(([key,value])=>['input','value'].includes(key) && (value==null || typeof value==='string')));
}

async function removeReviewedIndividualFact(userId,list,session) {
  const {diagramId,projectId,versionId,diagramTypeId,owners,adjacent,links,text,roles,prefixes} = list;
  const scope = {diagramId,projectId,versionId};
  const defer = reason=>({status:'deferred',reason});
  const stale = 'The saved assertion or a related representation changed after Review';
  const elementStore = reviewCollection(Elements,true,session);
  const compartments = reviewCollection(Compartments,true,session);
  const types = await reviewCollection(ElementTypes,true,session).find({diagramTypeId}).fetchAsync();
  const fields = await reviewCollection(CompartmentTypes,true,session).find({diagramTypeId}).fetchAsync();
  const diagram = await reviewCollection(Diagrams,true,session).findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
  if (!diagram) return defer(stale);
  const typeNames = new Map(types.map(type=>[type._id,type.name]));
  const definitions = new Map(fields.map(type=>[type._id,type]));
  const equal = (old,live,keys)=>keys.every(key=>EJSON.equals(old[key]??null,live[key]??null));
  const unchanged = (row,keys)=>Object.fromEntries(keys.map(key=>[key,{$eq:row[key]??null}]));
  const elementFilter = graphic=>({_id:graphic.elementId,...scope,type:graphic.type,
    elementTypeId:graphic.elementTypeId,...unchanged(graphic,propertyGraphicFields)});
  const rowFilter = (id,row)=>({_id:row.compartmentId,...scope,elementId:id,
    compartmentTypeId:row.compartmentTypeId,...unchanged(row,axiomAnnotationRowFields)});
  const readRows = async (graphic,rows,roots) => {
    const query = roots ? {compartmentTypeId:{$in:fields.filter(type=>
      type.elementTypeId===graphic.elementTypeId && roots.includes(type.name)).map(type=>type._id)}} : {};
    const actual = await compartments.find({elementId:graphic.elementId,...query}).fetchAsync();
    const indexed = new Map(rows.map(row=>[row.compartmentId,row]));
    return indexed.size===rows.length && actual.length===rows.length && actual.every(row=>{
      const expected = indexed.get(row._id), definition = definitions.get(row.compartmentTypeId);
      return expected && definition?.elementTypeId===graphic.elementTypeId && expected.name===definition.name &&
        equal(row,scope,Object.keys(scope)) && row.compartmentTypeId===expected.compartmentTypeId &&
        equal(expected,row,axiomAnnotationRowFields);
    });
  };
  const names = new Map();
  for (const {graphic,rows,iri} of owners) {
    if (graphic.type!=='Box' || graphic.targetId || typeNames.get(graphic.elementTypeId)!=='Object' ||
        !await elementStore.findOneAsync(elementFilter(graphic)) ||
        !await readRows(graphic,rows,text?['Name',text.root]:['Name'])) return defer(stale);
    const entries = rows.filter(row=>row.name==='Name');
    if (entries.length!==1 || propertyNameIri(propertyGraphicInput(entries[0]),prefixes)!==iri) return defer(stale);
    names.set(graphic.elementId,iri);
  }
  const ownerIds = [...names.keys()];
  const touching = ids=>({$or:['startElement','endElement','targetId'].map(key=>({[key]:{$in:ids}}))});
  const incident = await elementStore.find({...scope,...touching(ownerIds)}).fetchAsync();
  if (adjacent.length!==incident.length || incident.some(line=>!adjacent.some(g=>g.elementId===line._id &&
      equal(g,line,['elementTypeId','type','startElement','endElement','targetId']))) ||
      await elementStore.findOneAsync({...scope,elementTypeId:{$in:types.filter(type=>type.name==='ObjectList').map(type=>type._id)}}))
    return defer(stale);
  for (const {graphic,rows} of links) {
    if (typeNames.get(graphic.elementTypeId)!=='LinkObject' || graphic.type!=='Line' ||
        !await elementStore.findOneAsync(elementFilter(graphic)) || !await readRows(graphic,rows)) return defer(stale);
  }

  const removals = [], updates = [];
  let lineRemoval, lineUpdate;
  if (text) {
    for (const selected of text.rows) {
      const owner = owners.find(item=>item.graphic.elementId===selected.id);
      const row = owner?.rows.find(row=>row.compartmentId===selected.compartmentId);
      if (row?.name!==text.root || !plainIndividualReviewRow(row,text.root))
        return defer('The reviewed individual row has unsupported contents');
      const cells = row.subCompartments[text.root][text.root];
      if (text.kind==='relation' ? propertyNameIri(propertyGraphicInput(cells.Individual),prefixes)!==
          owners.find(item=>item!==owner)?.iri : propertyNameIri(propertyGraphicInput(cells.Property),prefixes)!==
          text.value?.p || propertyGraphicInput(cells.Value)!==text.value?.value) return defer(stale);
      removals.push(rowFilter(selected.id,row));
    }
  } else {
    const item = links.find(link=>link.graphic.elementId===list.lineId);
    if (!item) return defer(stale);
    const {graphic,rows} = item, id = graphic.elementId;
    if (graphic.targetId || !simplePropertyCell(graphic.data) ||
        (await elementStore.find(touching([id])).fetchAsync()).length ||
        await reviewCollection(DiagramFiles,true,session).findOneAsync({elementId:id}) ||
        await reviewCollection(ElementsSections,true,session).findOneAsync({elementId:id}) ||
        await reviewCollection(ElementTypes,true,session).findOneAsync({elementId:id}))
      return defer('The LinkObject has dependent diagram records');
    const allowed = Object.values(reviewedIndividualRoles).flatMap(role=>[role.property,role.flag,role.note]);
    if (rows.some(row=>!allowed.includes(row.name))) return defer(stale);
    const selected = new Set(roles.map(role=>role.side));
    const remaining = [];
    for (const [direction,config] of Object.entries(reviewedIndividualRoles)) {
      const props = rows.filter(row=>row.name===config.property);
      const flags = rows.filter(row=>row.name===config.flag);
      const notes = rows.filter(row=>row.name===config.note);
      const property = propertyNameIri(propertyGraphicInput(props[0]),prefixes);
      const flag = String(propertyGraphicInput(flags[0]) ?? '').trim().toLowerCase();
      if (props.length>1 || flags.length>1 || !['','true','false'].includes(flag) ||
          [...props,...flags].some(row=>!simplePropertyCell(row.subCompartments)) ||
          notes.some(row=>!emptyAxiomAnnotation(row,config.note) && !plainAxiomAnnotationCells(row,config.note)))
        return defer(stale);
      if (!selected.has(direction)) {
        if (property) remaining.push(direction);
        else if (flag==='true' || notes.some(row=>!emptyAxiomAnnotation(row,config.note))) return defer(stale);
        continue;
      }
      const approval = roles.find(role=>role.side===direction);
      const [source,target] = direction==='direct'?[graphic.startElement,graphic.endElement]:[graphic.endElement,graphic.startElement];
      if (!property || property!==approval.value?.p || names.get(source)!==approval.iri ||
          names.get(target)!==approval.value.object || (flag==='true')!==(approval.value.negative===true) ||
          !approval.allowAnnotations && notes.some(row=>!emptyAxiomAnnotation(row,config.note)))
        return defer(stale);
      removals.push(...notes.map(row=>rowFilter(id,row)));
      updates.push({filter:rowFilter(id,props[0]),changes:{input:'',value:'',valueLC:''}});
      for (const row of flags) updates.push({filter:rowFilter(id,row),changes:{input:'false',value:'',valueLC:''}});
    }
    if (!remaining.length) {
      removals.splice(0,removals.length,...rows.map(row=>rowFilter(id,row)));
      updates.length=0;
      lineRemoval = elementFilter(graphic);
    } else {
      const config = reviewedIndividualRoles[roles[0].side];
      const style = types.find(type=>type._id===graphic.elementTypeId)?.styles?.find(style=>style.name===config.otherStyle);
      const shape = style?.[config.arrow]?.shape;
      if (typeof shape!=='string' || !shape) return defer('The remaining LinkObject arrow style could not be verified');
      lineUpdate = {filter:elementFilter(graphic),changes:{style:{...graphic.style,[config.arrow]:{...graphic.style?.[config.arrow],shape}}}};
    }
  }

  const writeCount = removals.length + updates.length + Number(!!lineRemoval || !!lineUpdate);
  if (!writeCount) return defer(stale);
  if (!session && writeCount>1)
    return commitReviewedChange(next=>removeReviewedIndividualFact(userId,list,next),defer,'Removing the reviewed individual assertion');
  const changed = ()=>new Meteor.Error('sync-reviewed-individual-fact-changed',stale);
  for (const filter of removals) {
    if (await compartments.removeAsync(filter)!==1) {
      if (session) throw changed();
      return defer(stale);
    }
  }
  for (const {filter,changes} of updates)
    if (await compartments.updateAsync(filter,{$set:changes})!==1) throw changed();
  if (lineUpdate && await elementStore.updateAsync(lineUpdate.filter,{$set:lineUpdate.changes})!==1) throw changed();
  if (lineRemoval) {
    if (await elementStore.removeAsync(lineRemoval)!==1) throw changed();
    await reviewCollection(DiagramLogs,true,session).insertAsync({authorId:userId,...scope,
      createdAt:new Date(),action:'deleted',actionData:{elementNames:['LinkObject']}});
  }
  return {status:'removed',compartmentIds:removals.map(row=>row._id),lineId:lineRemoval?._id};
}

async function changeHorizontalForkDefinition(userId,list,session) {
  const {diagramId,projectId,versionId,diagramTypeId,superclassId,classes,members,old,direct}=list;
  const reviewed = list.reviewed===true;
  const elementStore = reviewCollection(Elements,reviewed,session);
  const compartmentStore = reviewCollection(Compartments,reviewed,session);
  const diagramStore = reviewCollection(Diagrams,reviewed,session);
  const fieldStore = reviewCollection(CompartmentTypes,reviewed,session);
  const typeStore = reviewCollection(ElementTypes,reviewed,session);
  const fileStore = reviewCollection(DiagramFiles,reviewed,session);
  const sectionStore = reviewCollection(ElementsSections,reviewed,session);
  const logStore = reviewCollection(DiagramLogs,reviewed,session);
  const scope={diagramId,projectId,versionId};
  const defer=reason=>({status:'deferred',reason});
  const matches=(a,b,fields)=>fields.every(field=>EJSON.equals(a[field]??null,b[field]??null));
  const sameScope=item=>matches(item,scope,['diagramId','projectId','versionId']);
  if (!await diagramStore.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId}))
    return defer('The diagram or its project version changed');
  const types = await typeStore.find({diagramTypeId}).fetchAsync();
  const fields = await fieldStore.find({diagramTypeId}).fetchAsync();
  const typeNames=new Map(types.map(type=>[type._id,type.name]));
  const definitions=new Map(fields.map(type=>[type._id,type]));
  const findType=name=>{
    const choices=types.filter(type=>type.name===name);
    return choices.length===1 ? choices[0] : null;
  };
  const exact=(live,graphic,kind,type)=>!!live && !!graphic && live._id===graphic.elementId &&
    live.type===type && live.elementTypeId===graphic.elementTypeId && typeNames.get(live.elementTypeId)===kind &&
    !live.targetId && sameScope(live) && matches(live,graphic,propertyGraphicFields);
  const neighbors=id=>elementStore.find({$or:[{startElement:id},{endElement:id},{targetId:id}]}).fetchAsync();
  const attached=async id=>(await fileStore.findOneAsync({elementId:id})) ||
    (await sectionStore.findOneAsync({elementId:id})) || (await typeStore.findOneAsync({elementId:id}));
  const rowsFor=id=>compartmentStore.find({elementId:id}).fetchAsync();
  const fieldsMatch=(current,expected)=>{
    if (!Array.isArray(expected) || current.length!==expected.length) return false;
    const saved=new Map(expected.map(row=>[row.compartmentId,row]));
    return current.every(row=>{
      const before=saved.get(row._id);
      return before && sameScope(row) && row.compartmentTypeId===before.compartmentTypeId &&
        definitions.get(row.compartmentTypeId)?.name===before.name && matches(row,before,axiomAnnotationRowFields);
    });
  };
  const endpoints=new Map();
  for (const {graphic,name} of classes) {
    const id=graphic?.elementId;
    if (!id || endpoints.has(id)) return defer('Fork Classes are missing or duplicated');
    const live=await elementStore.findOneAsync({_id:id,...scope});
    const names=(await rowsFor(id)).filter(row=>definitions.get(row.compartmentTypeId)?.name==='Name');
    if (!exact(live,graphic,'Class','Box') || names.length!==1 || !name || !fieldsMatch(names,[name]))
      return defer('A Class fork endpoint or its Name changed');
    endpoints.set(id,live);
  }
  if (!endpoints.has(superclassId) || members.includes(superclassId) || new Set(members).size!==members.length ||
      members.some(id=>!endpoints.has(id)) || (members.length<2 && (list.disjoint || list.complete)))
    return defer('The fork has invalid Class endpoints or flags');
  const sup=endpoints.get(superclassId);
  const parentCandidates=async()=> (await neighbors(superclassId)).filter(line=>
    typeNames.get(line.elementTypeId)==='GeneralizationToFork' ||
    typeNames.get(line.elementTypeId)==='Generalization' && line.endElement===superclassId);
  const retiredRow=list.retireEquivalent;
  if (retiredRow) {
    const stored=await compartmentStore.findOneAsync({_id:retiredRow.compartmentId,elementId:superclassId,...scope});
    const cell=stored?.subCompartments?.EquivalentClasses?.EquivalentClasses?.EquivalentClass;
    if (list.allowClearingFlags!==true || !list.complete || !stored || !fieldsMatch([stored],[retiredRow]) ||
        definitions.get(stored.compartmentTypeId)?.name!=='EquivalentClasses' ||
        Object.keys(stored.subCompartments??{}).length!==1 ||
        Object.keys(stored.subCompartments.EquivalentClasses??{}).length!==1 ||
        Object.keys(stored.subCompartments.EquivalentClasses.EquivalentClasses??{}).length!==1 ||
        !cell || Object.keys(cell).some(key=>!['input','value','style','styleId'].includes(key)))
      return defer('The textual equivalent-union row cannot be converted without losing data');
  }
  const pendingParents=await parentCandidates();
  const children=new Map();
  let fork,parent;
  if (old) {
    if (pendingParents.length!==1 || !old.parent?.graphic || !old.fork?.graphic ||
        !Array.isArray(old.branches) || direct.length) return defer('The superclass has multiple or mixed graphical owners');
    fork=await elementStore.findOneAsync({_id:old.fork.graphic.elementId,...scope});
    parent=pendingParents[0];
    if (!exact(fork,old.fork.graphic,'HorizontalFork','Box') || !exact(parent,old.parent.graphic,'GeneralizationToFork','Line') ||
        parent.startElement!==fork._id || parent.endElement!==superclassId) return defer('The fork or its parent line changed');
    const links=await neighbors(fork._id);
    if (links.length!==old.branches.length+1) return defer('The fork acquired new attachments');
    for (const saved of old.branches) {
      const link=links.find(item=>item._id===saved.graphic?.elementId);
      if (!exact(link,saved.graphic,'AssocToFork','Line')) return defer('A fork branch changed');
      const child=link.startElement===fork._id ? link.endElement : link.endElement===fork._id ? link.startElement : null;
      if (!endpoints.has(child) || child===superclassId || children.has(child)) return defer('Fork branch membership is ambiguous');
      children.set(child,{live:link,saved});
    }
  } else {
    if (members.length<2 || pendingParents.length!==direct.length) return defer('Another fork or direct line appeared');
    if (direct.length && list.allowRemovingRelationships!==true)
      return defer('Converting direct lines to a fork was not approved');
    for (const saved of direct) {
      const line=pendingParents.find(item=>item._id===saved.graphic?.elementId);
      if (!exact(line,saved.graphic,'Generalization','Line') || line.endElement!==superclassId || !members.includes(line.startElement))
        return defer('A retained direct Generalization changed');
    }
  }
  const parentType=members.length>=2 || parent ? findType('GeneralizationToFork') : null;
  const oldRows=parent ? await rowsFor(parent._id) : [];
  if (parent && !fieldsMatch(oldRows,old.parent.rows)) return defer('Fork parent compartments changed');
  const flagNames=['Disjoint','Complete'];
  const flags=flagNames.map(name=>{
    const rows=oldRows.filter(row=>definitions.get(row.compartmentTypeId)?.name===name);
    const key=name.toLowerCase(), checked=rows[0];
    const value=checked?.input ?? checked?.value;
    const on=value===true || value===1 || typeof value==='string' && /^(true|1|\{(?:complete|disjoint)\})$/i.test(value.trim());
    const types=fields.filter(item=>item.elementTypeId===parentType?._id && item.name===name);
    return {name,key,checked,on,type:types.length===1?types[0]:null,
      valid:rows.length<=1 && (!checked || checked.subCompartments==null && (on || inactiveForkFlag(value)))};
  });
  if (flags.some(flag=>!flag.valid || (old && flag.on!==old[flag.key]) ||
      members.length>=2 && flag.on!==list[flag.key] && !flag.type?.styles?.[0]))
    return defer('The fork flag rows or their definitions are ambiguous');
  const clearing=flags.some(flag=>flag.on && (!list[flag.key] || children.size!==members.length || members.some(id=>!children.has(id))));
  const removeChildren=[...children].filter(([id])=>members.length<2 || !members.includes(id));
  if (reviewed) {
    if (!old || list.retireDisjoint || list.retireEquivalent || list.replacementDisjoint ||
        list.reviewedBranchRemoval && (clearing || list.complete || list.disjoint || members.length<2 ||
          members.some(id=>!children.has(id))) ||
        !Array.isArray(list.subclassRows) || list.subclassRows.length!==removeChildren.length)
      return defer('The reviewed fork change has an unverified representation');
    const previousRows = new Map(list.subclassRows.map(item=>[item.id,item.rows]));
    for (const [id] of removeChildren) {
      const current = (await rowsFor(id)).filter(row=>definitions.get(row.compartmentTypeId)?.name==='SuperClasses');
      if (!fieldsMatch(current,previousRows.get(id)))
        return defer('A Class gained or changed a textual superclass row after Review');
    }
  }
  if ((clearing || removeChildren.length) && list.allowRemovingRelationships!==true || clearing && list.allowClearingFlags!==true)
    return defer('Removing a branch or active flag requires the applicable Delete settings');
  const obsolete=[], obsoleteRows=new Map();
  const allowedEmpty = row=>emptyAxiomAnnotation(row,'Annotation');
  const safeToRemove = async (item,saved,allowAnnotations,expectedLinks=[],allowDisjointLabel=false)=>{
    if (!simplePropertyCell(item.data) || await attached(item._id)) return false;
    const links = await neighbors(item._id);
    const rows = await rowsFor(item._id);
    if (!EJSON.equals(links.map(line=>line._id).sort(),[...expectedLinks].sort()) || !fieldsMatch(rows,saved.rows)) return false;
    const safe=rows.every(row=>{
      const name=definitions.get(row.compartmentTypeId)?.name;
      if (item===parent) return flagNames.includes(name) && row.subCompartments==null;
      if (allowDisjointLabel && name==='Label') return row.subCompartments==null &&
        [row.input,row.value].every(value=>value==null || value==='' || value==='<<disjoint>>');
      return name==='Annotation' && (allowedEmpty(row) || allowAnnotations && knownAxiomAnnotation(row,'Annotation') &&
        (!reviewed || plainAxiomAnnotationCells(row,'Annotation')));
    });
    if (safe) obsoleteRows.set(item._id,saved.rows);
    return safe;
  };
  for (const [id,{live,saved}] of removeChildren) {
    if (!await safeToRemove(live,saved,!members.includes(id) && list.allowRemovingAnnotations===true))
      return defer('A changed fork branch has annotations, attachments or unrelated data to preserve');
    obsolete.push(live);
  }
  if (fork && members.length<2) {
    if (!await safeToRemove(parent,old.parent,false) || !await safeToRemove(fork,old.fork,false,
        [parent._id,...obsolete.map(line=>line._id)])) return defer('The fork or parent line carries unrelated data');
    obsolete.push(parent,fork);
  }
  for (const saved of direct) {
    const line=pendingParents.find(item=>item._id===saved.graphic.elementId);
    if (!await safeToRemove(line,saved,false)) return defer('A direct Generalization has annotations or unrelated data to preserve');
    obsolete.push(line);
  }
  if (list.retireDisjoint) {
    const {owner,connectors}=list.retireDisjoint;
    if (!list.disjoint || members.length<2 || list.allowRemovingRelationships!==true ||
        !owner?.graphic || !Array.isArray(connectors)) return defer('The standalone disjointness conversion was not approved');
    const item=await elementStore.findOneAsync({_id:owner.graphic.elementId,...scope});
    if (members.length===2) {
      if (!exact(item,owner.graphic,'Disjoint','Line') || ![item.startElement,item.endElement].every(id=>members.includes(id)) ||
          item.startElement===item.endElement || connectors.length || !await safeToRemove(item,owner,false,[],true))
        return defer('A Disjoint line or its annotations cannot be transferred safely');
    } else {
      if (!exact(item,owner.graphic,'DisjointClasses','Box') || connectors.length!==members.length)
        return defer('The standalone disjoint group changed');
      const links=await neighbors(item._id), required=new Set(members);
      if (links.length!==connectors.length) return defer('The standalone group connections changed');
      for (const saved of connectors) {
        const line=links.find(item=>item._id===saved.graphic?.elementId);
        if (!exact(line,saved.graphic,'Line','Line') || !required.delete(line.startElement===item._id ? line.endElement : line.startElement) ||
            !await safeToRemove(line,saved,false)) return defer('A disjoint group connector has unresolved data');
        obsolete.push(line);
      }
      if (!await safeToRemove(item,owner,false,links.map(line=>line._id),true))
        return defer('The standalone disjoint group has annotations or attachments to preserve');
    }
    obsolete.push(item);
  }
  const typeStyle=type=>type?.styles?.find(style=>style.name==='Default') ?? type?.styles?.[0];
  const lineDocument=(kind,from,to,points,source,target)=>{
    const type=findType(kind), style=typeStyle(type);
    if (!style || !validOrthogonalPoints(points) || !routeEndpointMatchesBox(source,source,points[0],points[1]) ||
        !routeEndpointMatchesBox(target,target,points.at(-2),points.at(-1))) return null;
    return {...scope,diagramTypeId,type:'Line',elementTypeId:type._id,startElement:from,endElement:to,points,
      styleId:style.id,layoutSettings:type.layoutSettings??{},style:{elementStyle:style.elementStyle,
        startShapeStyle:style.startShapeStyle,endShapeStyle:style.endShapeStyle,lineType:type.lineType??'Orthogonal'}};
  };
  let newBox,newParent;
  const newBranches=[];
  if (members.length>=2) {
    if (!fork) {
      const boxType=findType('HorizontalFork'), style=typeStyle(boxType);
      newParent=lineDocument('GeneralizationToFork',null,superclassId,list.parentPoints,list.location,sup.location);
      if (!style || !newParent) return defer('The new fork or parent route could not be verified');
      newBox={...scope,diagramTypeId,type:'Box',elementTypeId:boxType._id,location:list.location,
        styleId:style.id,style:{elementStyle:style.elementStyle}};
    }
    const needed=new Set(members.filter(id=>!children.has(id)));
    if (!Array.isArray(list.routes) || list.routes.length!==needed.size) return defer('New fork routes are incomplete');
    for (const {id,points} of list.routes) {
      if (!needed.delete(id)) return defer('A new branch does not match the reviewed membership');
      const line=lineDocument('AssocToFork',id,fork?._id,points,endpoints.get(id).location,fork?.location??list.location);
      if (!line) return defer('A new AssocToFork route could not be verified');
      newBranches.push(line);
    }
  } else if (members.length===1) {
    const id=members[0], doc=lineDocument('Generalization',id,superclassId,list.replacementPoints,endpoints.get(id).location,sup.location);
    if (!doc) return defer('The replacement Generalization route could not be verified');
    newBranches.push(doc);
  }
  const replacement=list.replacementDisjoint;
  const disjointLines=[];
  if (replacement) {
    if (!old?.disjoint || list.disjoint || children.size!==members.length || members.some(id=>!children.has(id)) ||
        !['lines','group'].includes(replacement.kind) || !Array.isArray(replacement.routes))
      return defer('The replacement disjoint graphics do not have the same Class membership');
    if (replacement.kind==='lines') {
      const pair=(a,b)=>JSON.stringify([a,b].sort());
      const desired=new Set(members.flatMap((id,index)=>members.slice(index+1).map(other=>pair(id,other))));
      if (replacement.routes.length!==desired.size) return defer('Some disjoint pairs have no replacement line');
      const existing=(await elementStore.find(scope).fetchAsync()).filter(line=>typeNames.get(line.elementTypeId)==='Disjoint');
      for (const {startElement,endElement,points} of replacement.routes) {
        if (!desired.delete(pair(startElement,endElement)) || existing.some(line=>
            pair(line.startElement,line.endElement)===pair(startElement,endElement)))
          return defer('A disjoint pair changed or is already drawn');
        const doc=lineDocument('Disjoint',startElement,endElement,points,endpoints.get(startElement)?.location,
          endpoints.get(endElement)?.location);
        if (!doc) return defer('A disjoint replacement line cannot be routed');
        disjointLines.push(doc);
      }
    }
  }
  const currentParents=await parentCandidates();
  if (!EJSON.equals(currentParents.map(line=>line._id).sort(),pendingParents.map(line=>line._id).sort()) ||
      fork && !EJSON.equals((await neighbors(fork._id)).map(line=>line._id).sort(),
        [parent._id,...[...children.values()].map(item=>item.live._id)].sort())) return defer('Fork topology changed before writing');
  if (reviewed && !session) {
    const changedFlags = members.length>=2 ? flags.filter(flag=>flag.on!==list[flag.key]).length : 0;
    const mutations = newBranches.length + obsolete.length + changedFlags +
      obsolete.reduce((count,item)=>count+obsoleteRows.get(item._id).length,0);
    if (mutations>1) return commitReviewedChange(next=>changeHorizontalForkDefinition(userId,list,next),defer,
      'Applying this fork change together');
  }
  const added=[],branches=[],removed=[],undo=[];
  let forkId=fork?._id, parentId=parent?._id;
  const insert=async doc=>{const id=await elementStore.insertAsync(doc); added.push(id); return id;};
  try {
    if (replacement?.kind==='group') {
      if (pendingNamedGroupChanges.has(diagramId)) return defer('Another sync is editing a class group');
      pendingNamedGroupChanges.add(diagramId);
      let group;
      try {
        group=await changeNamedGroup(userId,{...scope,diagramTypeId,action:'add',
          classes:classes.filter(entry=>members.includes(entry.graphic.elementId)),
          location:replacement.location,routes:replacement.routes},'DisjointClasses');
      } finally {pendingNamedGroupChanges.delete(diagramId);}
      if (group.status!=='added') return defer(group.reason);
      added.push(...group.elementIds);
    }
    for (const doc of disjointLines) await insert(doc);
    if (newBox) {
      forkId=await insert(newBox);
      parentId=await insert({...newParent,startElement:forkId});
    }
    for (const doc of newBranches) {
      const elementId=await insert({...doc,endElement:doc.endElement??forkId});
      branches.push({classId:doc.startElement,elementId});
    }
    if (members.length>=2) for (const {name,key,checked,on,type} of flags) {
      const active=list[key];
      if (active===on) continue;
      const input=String(active), value=active ? `{${name.toLowerCase()}}` : '';
      if (checked) {
        const before = reviewed ? axiomAnnotationRowFields : ['input','value'];
        const selector={_id:checked._id,...scope,elementId:parentId,compartmentTypeId:checked.compartmentTypeId,
          ...Object.fromEntries(before.map(field=>[field,{$eq:checked[field]??null}]))};
        if (await compartmentStore.updateAsync(selector,{$set:{input,value,valueLC:value}})!==1)
          throw new Error('A fork flag changed before writing');
        undo.push(async()=>compartmentStore.updateAsync({...selector,input,value},{$set:{input:checked.input??'',
          value:checked.value??'',valueLC:checked.valueLC??''}}));
      } else {
        const style=type.styles[0];
        const rowId=await compartmentStore.insertAsync({...scope,diagramTypeId,elementId:parentId,
          elementTypeId:parentType._id,compartmentTypeId:type._id,input,value,valueLC:value,index:type.index,
          type:type.type||'text',style:style.style,styleId:style.id});
        undo.push(async()=>compartmentStore.removeAsync({_id:rowId,...scope,input,value}));
      }
    }
    if (retiredRow) {
      const previous=await compartmentStore.findOneAsync({_id:retiredRow.compartmentId,elementId:superclassId,...scope});
      if (!previous || !fieldsMatch([previous],[retiredRow])) throw new Error('The equivalent-union row changed before conversion');
      const unchanged=Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:retiredRow[field]??null}]));
      const selector={_id:retiredRow.compartmentId,...scope,elementId:superclassId,
        compartmentTypeId:retiredRow.compartmentTypeId,...unchanged};
      if (await compartmentStore.removeAsync(selector)!==1) throw new Error('The equivalent-union row changed before conversion');
      undo.push(async()=>compartmentStore.insertAsync(previous));
    }
    // Remove connectors before their fork so that a late, unverified link
    // cannot be consumed by the ordinary element cascade.
    for (const item of obsolete) {
      if ((await neighbors(item._id)).length || await attached(item._id) ||
          !fieldsMatch(await rowsFor(item._id),obsoleteRows.get(item._id)))
        throw new Error('A fork graphic acquired an attachment or changed compartments');
      if (reviewed) for (const row of obsoleteRows.get(item._id)) {
        const unchanged = Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]));
        const selector = {_id:row.compartmentId,...scope,elementId:item._id,
          compartmentTypeId:row.compartmentTypeId,...unchanged};
        if (await compartmentStore.removeAsync(selector)!==1)
          throw new Error('A fork compartment changed before removal');
      }
      const unchanged=Object.fromEntries(propertyGraphicFields.map(field=>[field,{$eq:item[field]??null}]));
      if (await elementStore.removeAsync({_id:item._id,...scope,elementTypeId:item.elementTypeId,...unchanged})!==1)
        throw new Error('A fork graphic changed before removal');
      removed.push(item._id);
    }
  } catch (error) {
    if (reviewed) {
      if (session) {
        if (error.hasErrorLabel?.('TransientTransactionError')) throw error;
        throw new Meteor.Error('sync-reviewed-fork-changed',error.message);
      }
      return defer(error.message);
    }
    if (!removed.length) {
      for (const restore of undo.reverse()) await restore();
      for (const id of added.reverse()) if (!(await neighbors(id)).length && !await attached(id))
        await elementStore.removeAsync({_id:id,...scope});
    }
    throw new Meteor.Error('sync-fork-definition',removed.length ?
      `${error.message}. Read the current diagram again after partial removal.` : error.message);
  }
  if (removed.length) await logStore.insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
    actionData:{elementNames:obsolete.map(item=>typeNames.get(item.elementTypeId))}});
  return {status:'updated',added,removed,branches,elementId:members.length>=2 ? forkId : branches[0]?.elementId??null};
}

const pendingNamedGroupChanges = new Set();

async function changeNamedGroup(userId, list, groupName, session) {
  const {diagramId,projectId,versionId,diagramTypeId,action} = list;
  const endpoints = list.endpoints ?? list.classes;
  const elementStore = reviewCollection(Elements,!!session,session);
  const compartmentStore = reviewCollection(Compartments,!!session,session);
  const diagramStore = reviewCollection(Diagrams,!!session,session);
  const fieldStore = reviewCollection(CompartmentTypes,!!session,session);
  const typeStore = reviewCollection(ElementTypes,!!session,session);
  const fileStore = reviewCollection(DiagramFiles,!!session,session);
  const sectionStore = reviewCollection(ElementsSections,!!session,session);
  const logStore = reviewCollection(DiagramLogs,!!session,session);
  const equivalent = groupName==='EquivalentClasses';
  const same = groupName==='SameAsIndivids';
  const individuals = same || groupName==='DifferentIndivids';
  const endpointType = individuals ? 'Object' : 'Class';
  const relationshipField = same ? 'SameIndividuals' : individuals ? 'DifferentIndividuals' :
    equivalent ? 'EquivalentClasses' : session ? 'DisjointClasses' : null;
  const defaultLabel = same ? '<<sameAs>>' : individuals ? '<<different>>' : equivalent ? '<<equivalent>>' : '<<disjoint>>';
  const errorPrefix = same ? 'sync-same-group' : individuals ? 'sync-different-group' : 'sync-class-group';
  const scope = {diagramId,projectId,versionId};
  const defer = reason=>({status:'deferred',reason});
  const matches = (live,saved,fields)=>fields.every(field=>EJSON.equals(live[field]??null,saved[field]??null));
  const sameScope = live=>matches(live,scope,['diagramId','projectId','versionId']);
  if (!await diagramStore.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId}))
    return defer('The diagram or its project version changed');
  const types = await typeStore.find({diagramTypeId}).fetchAsync();
  const fields = await fieldStore.find({diagramTypeId}).fetchAsync();
  const typeNames = new Map(types.map(type=>[type._id,type.name]));
  const fieldTypes = new Map(fields.map(field=>[field._id,field]));
  const snapshotMatches = (live,saved,kind,type)=>!!live && !!saved && !live.targetId && sameScope(live) &&
    live.type===type && live._id===saved.elementId && live.elementTypeId===saved.elementTypeId &&
    typeNames.get(live.elementTypeId)===kind && matches(live,saved,propertyGraphicFields);
  const memberIds = new Set(endpoints.map(entry=>entry?.graphic?.elementId));
  if (memberIds.size!==endpoints.length || [...memberIds].some(id=>typeof id!=='string' || !id))
    return defer(`${groupName} needs distinct named ${endpointType} endpoints`);
  for (const {graphic,name,relationshipRows,equivalences} of endpoints) {
    const current = await elementStore.findOneAsync({_id:graphic.elementId,...scope});
    const rows = await compartmentStore.find({elementId:graphic.elementId}).fetchAsync();
    const names = rows.filter(row=>fieldTypes.get(row.compartmentTypeId)?.name==='Name');
    const root = names[0];
    if (!snapshotMatches(current,graphic,endpointType,'Box') || names.length!==1 || !name ||
        root._id!==name.compartmentId || root.compartmentTypeId!==name.compartmentTypeId ||
        fieldTypes.get(root.compartmentTypeId)?.elementTypeId!==current.elementTypeId ||
        !sameScope(root) || !matches(root,name,axiomAnnotationRowFields))
      return defer('A group member or its Name changed');
    if (relationshipField) {
      const current = rows.filter(row=>fieldTypes.get(row.compartmentTypeId)?.name===relationshipField);
      const savedRows = relationshipRows ?? equivalences ?? [];
      if (!Array.isArray(savedRows)) return defer('The group member compartment snapshot is incomplete');
      const previous = new Map(savedRows.map(row=>[row.compartmentId,row]));
      if (current.length!==previous.size || current.some(row=>{
        const saved = previous.get(row._id);
        return !saved || !sameScope(row) || row.compartmentTypeId!==saved.compartmentTypeId ||
          !matches(row,saved,axiomAnnotationRowFields);
      })) return defer(`A ${relationshipField} compartment changed`);
    }
  }
  const neighbors = id=>elementStore.find({$or:[{startElement:id},{endElement:id},{targetId:id}]}).fetchAsync();
  const attached = async id => (await fileStore.findOneAsync({elementId:id})) ||
    (await sectionStore.findOneAsync({elementId:id})) || (await typeStore.findOneAsync({elementId:id}));
  const other = (line,id)=>line.startElement===id ? line.endElement : line.startElement;
  const exactMembers = (id,links)=>links.length===memberIds.size &&
    new Set(links.map(line=>other(line,id))).size===memberIds.size && links.every(line=>memberIds.has(other(line,id)));
  const liveElements = await elementStore.find(scope).fetchAsync();
  const liveById = new Map(liveElements.map(item=>[item._id,item]));
  for (const group of liveElements.filter(item=>typeNames.get(item.elementTypeId)===groupName)) {
    if (group._id===list.group?.elementId) continue;
    const links = liveElements.filter(line=>line.startElement===group._id || line.endElement===group._id);
    const endpoints = new Set(links.map(line=>other(line,group._id)));
    const overlap = [...endpoints].filter(id=>memberIds.has(id)).length;
    if (equivalent && overlap)
      return defer('Another equivalent class group overlaps these Class members');
    if (same && overlap)
      return defer('Another SameAsIndivids group overlaps these Individuals');
    if (individuals && !same && overlap>=2)
      return defer('Another group shares a distinctness pair with these Individuals');
    if (session && groupName==='DisjointClasses' && overlap>=2)
      return defer('Another group shares a disjoint pair with these Classes');
    if (exactMembers(group._id,links) || (overlap>=2 && (links.length!==endpoints.size ||
        links.length<3 || links.some(line=>typeNames.get(line.elementTypeId)!=='Line' ||
          typeNames.get(liveById.get(other(line,group._id))?.elementTypeId)!==endpointType))))
      return defer('Another group has the same members or unresolved connections to them');
  }
  if (equivalent && liveElements.some(item=>typeNames.get(item.elementTypeId)==='EquivalentClass' &&
      (memberIds.has(item.startElement) || memberIds.has(item.endElement))))
    return defer('An EquivalentClass line overlaps these Class members');
  if (same && liveElements.some(item=>typeNames.get(item.elementTypeId)==='SameAsIndivid' &&
      (memberIds.has(item.startElement) || memberIds.has(item.endElement))))
    return defer('A SameAsIndivid line overlaps these Individuals');
  if (individuals && !same && liveElements.some(item=>typeNames.get(item.elementTypeId)==='DifferentIndivid' &&
      memberIds.has(item.startElement) && memberIds.has(item.endElement)))
    return defer('A DifferentIndivid line represents a pair within this group');
  if (session && groupName==='DisjointClasses') {
    if (liveElements.some(item=>typeNames.get(item.elementTypeId)==='Disjoint' &&
        memberIds.has(item.startElement) && memberIds.has(item.endElement)))
      return defer('A Disjoint line represents a pair within the group');
    for (const fork of liveElements.filter(item=>typeNames.get(item.elementTypeId)==='HorizontalFork')) {
      const connected = liveElements.filter(line=>typeNames.get(line.elementTypeId)==='AssocToFork' &&
        (line.startElement===fork._id || line.endElement===fork._id));
      if (new Set(connected.map(line=>other(line,fork._id)).filter(id=>memberIds.has(id))).size<2) continue;
      const parents = liveElements.filter(line=>typeNames.get(line.elementTypeId)==='GeneralizationToFork' &&
        (line.startElement===fork._id || line.endElement===fork._id));
      for (const parent of parents) {
        const flags = await compartmentStore.find({elementId:parent._id}).fetchAsync();
        if (flags.some(row=>fieldTypes.get(row.compartmentTypeId)?.name==='Disjoint' &&
            (!inactiveForkFlag(row.input) || !inactiveForkFlag(row.value))))
          return defer('A HorizontalFork owns a disjoint pair within the group');
      }
    }
  }
  const storedBoxes = new Map(endpoints.map(({graphic})=>[graphic.elementId,graphic.location]));
  if (action==='add') {
    if (groupName==='DisjointClasses' && liveElements.some(item=>typeNames.get(item.elementTypeId)==='Disjoint' &&
        memberIds.has(item.startElement) && memberIds.has(item.endElement)))
      return defer('Disjoint lines already connect these Classes; conversion requires Review');
    const {location,routes} = list;
    const required = new Set(memberIds);
    if (!Array.isArray(routes) || routes.length!==required.size || !routes.every(route=>
        required.delete(route?.endElement) && validOrthogonalPoints(route.points) &&
        routeEndpointMatchesBox(location,location,route.points[0],route.points[1]) &&
        routeEndpointMatchesBox(storedBoxes.get(route.endElement),storedBoxes.get(route.endElement),
          route.points.at(-2),route.points.at(-1))))
      return defer('The group placement or connector routes could not be verified');
    const groupTypes=types.filter(type=>type.name===groupName && type.type==='Box');
    const [groupType] = groupTypes;
    const definitions = new Map(types.map(type=>[type._id,type]));
    const accepts = (actual, configured) => {
      const visited = new Set();
      const pending = [actual];
      while (pending.length) {
        const id = pending.pop();
        if (id===configured) return true;
        if (visited.has(id)) continue;
        visited.add(id);
        pending.push(...(definitions.get(id)?.superTypeIds ?? []));
      }
      return false;
    };
    const allLineTypes=types.filter(type=>type.name==='Line' && type.type==='Line');
    const compatible = allLineTypes.filter(type=>type.startElementTypeId && type.endElementTypeId &&
      endpoints.every(({graphic})=>
        accepts(groupType?._id,type.startElementTypeId) && accepts(graphic.elementTypeId,type.endElementTypeId) ||
        type.direction==='BiDirectional' && accepts(graphic.elementTypeId,type.startElementTypeId) &&
          accepts(groupType?._id,type.endElementTypeId)));
    // Older configurations can have a single unrestricted Line definition.
    const legacyLine = allLineTypes.length===1 && !allLineTypes[0].startElementTypeId && !allLineTypes[0].endElementTypeId;
    const lineType = compatible.length===1 ? compatible[0] : legacyLine ? allLineTypes[0] : null;
    const getStyle = type=>type?.styles?.find(style=>style.name==='Default') ?? type?.styles?.[0];
    const groupStyle=getStyle(groupType), lineStyle=getStyle(lineType);
    const labels=fields.filter(field=>field.elementTypeId===groupType?._id && field.name==='Label');
    const label=labels[0], labelStyle=label?.styles?.[0];
    if (groupTypes.length!==1 || labels.length!==1 || !groupStyle || !lineStyle || !labelStyle)
      return defer('The diagram configuration has no unique group, connector or Label style');
    const box = {...scope,diagramTypeId,type:'Box',elementTypeId:groupType._id,location,
      styleId:groupStyle.id,style:{elementStyle:groupStyle.elementStyle}};
    const elementIds = [];
    let labelId;
    try {
      elementIds.push(await elementStore.insertAsync(box));
      labelId = await compartmentStore.insertAsync({...scope,diagramTypeId,elementId:elementIds[0],elementTypeId:groupType._id,
        compartmentTypeId:label._id,type:label.type || 'text',index:label.index,styleId:labelStyle.id,style:labelStyle.style,
        input:defaultLabel,value:defaultLabel,valueLC:defaultLabel});
      for (const {endElement,points} of routes) {
        elementIds.push(await elementStore.insertAsync({...scope,diagramTypeId,type:'Line',elementTypeId:lineType._id,
          startElement:elementIds[0],endElement,points,layoutSettings:lineType.layoutSettings ?? {},styleId:lineStyle.id,
          style:{elementStyle:lineStyle.elementStyle,startShapeStyle:lineStyle.startShapeStyle,
            endShapeStyle:lineStyle.endShapeStyle,lineType:lineType.lineType ?? 'Orthogonal'}}));
      }
      return {status:'added',elementIds};
    } catch (error) {
      if (elementIds.length) {
        const [id,...lines] = elementIds;
        const addedLinks = await neighbors(id);
        const rows = await compartmentStore.find({elementId:id}).fetchAsync();
        let safe = addedLinks.every(line=>lines.includes(line._id)) && rows.every(row=>
          row._id===labelId && row.input===defaultLabel && row.value===defaultLabel);
        for (const line of lines) if (await attached(line) || (await neighbors(line)).length ||
            await compartmentStore.findOneAsync({elementId:line})) safe = false;
        if (!safe || await attached(id) || await elementStore.removeAsync({_id:id,...scope,
          elementTypeId:groupType._id,location:{$eq:location}})!==1)
          throw new Meteor.Error(errorPrefix+'-add','A concurrent edit prevented rolling back a partially created group');
      }
      throw new Meteor.Error(errorPrefix+'-add',error.message || 'The group could not be created');
    }
  }
  const {group,connectors,rows} = list;
  const id = group.elementId;
  const stored = await elementStore.findOneAsync({_id:id,...scope});
  const links = await neighbors(id);
  if (!snapshotMatches(stored,group,groupName,'Box') || !simplePropertyCell(stored.data) || !exactMembers(id,links))
    return defer('The group or its exact member connections changed');
  const expected = new Map(connectors.map(line=>[line?.elementId,line]));
  if (connectors.length!==links.length || links.some(line=>!snapshotMatches(line,expected.get(line._id),'Line','Line') || !simplePropertyCell(line.data)))
    return defer('A group connector changed or carries unrelated data');
  const storedRows = await compartmentStore.find({elementId:id}).fetchAsync();
  const savedRows = new Map(rows.map(row=>[row?.compartmentId,row]));
  const legacyFields = ['AnnotationType','ValueLanguage'];
  const legacyRows = same ? storedRows.filter(row=>legacyFields.includes(fieldTypes.get(row.compartmentTypeId)?.name)) : [];
  const legacyType = legacyRows.filter(row=>fieldTypes.get(row.compartmentTypeId)?.name==='AnnotationType');
  const legacyValue = legacyRows.filter(row=>fieldTypes.get(row.compartmentTypeId)?.name==='ValueLanguage');
  const raw = legacyValue[0]?.input ?? '';
  const shown = legacyValue[0]?.value ?? '';
  const hasLegacyNote = raw!=='' || !['','()'].includes(shown);
  const legacyVerified = legacyType.length<=1 && legacyValue.length<=1 &&
    legacyRows.every(row=>!row.subCompartments || !Object.keys(row.subCompartments).length) &&
    (!hasLegacyNote || list.allowLegacyAnnotation===true && !!legacyType[0]?.input &&
      typeof raw==='string' && raw!=='' && [raw,`(${raw})`].includes(shown) &&
      !storedRows.some(row=>fieldTypes.get(row.compartmentTypeId)?.name==='Annotation' &&
        !emptyAxiomAnnotation(row,'Annotation')));
  let labels = 0;
  const allowedRow = row=>{
    const saved=savedRows.get(row._id), field=fieldTypes.get(row.compartmentTypeId);
    if (!saved || !sameScope(row) || field?.elementTypeId!==stored.elementTypeId ||
        row.compartmentTypeId!==saved.compartmentTypeId || !matches(row,saved,axiomAnnotationRowFields)) return false;
    if (field.name==='Label') return ++labels===1 && row.subCompartments==null &&
      [row.input,row.value].every(value=>value==null || value==='' || value===defaultLabel);
    if (same && legacyFields.includes(field.name)) return legacyVerified;
    return field.name==='Annotation' && (emptyAxiomAnnotation(row,'Annotation') ||
      list.allowAnnotations===true && knownAxiomAnnotation(row,'Annotation') &&
        (!session || plainAxiomAnnotationCells(row,'Annotation')));
  };
  if (storedRows.length!==savedRows.size || !storedRows.every(allowedRow))
    return defer('The group has custom or changed compartments or Annotation rows to keep');
  const ids = [id,...links.map(line=>line._id)];
  for (const elementId of ids) {
    if (await attached(elementId) || (elementId!==id && ((await neighbors(elementId)).length ||
        await compartmentStore.findOneAsync({elementId})))) return defer('The group or a connector has unrelated attachments');
  }
  const latest = await neighbors(id);
  if (latest.length!==expected.size || latest.some(line=>!snapshotMatches(line,expected.get(line._id),'Line','Line')))
    return defer('A group connector changed before removal');
  const finalRows = await compartmentStore.find({elementId:id}).fetchAsync();
  labels = 0;
  if (finalRows.length!==savedRows.size || !finalRows.every(allowedRow))
    return defer('Group compartments changed before removal');
  const exactFilter = item=>({_id:item._id,...scope,elementTypeId:item.elementTypeId,
    ...Object.fromEntries(propertyGraphicFields.map(field=>[field,{$eq:item[field]??null}]))});
  if (session) {
    const changed = ()=>new Meteor.Error('sync-reviewed-group-changed','A reviewed group document changed before removal');
    for (const row of finalRows) {
      const filter = {_id:row._id,...scope,elementId:id,compartmentTypeId:row.compartmentTypeId,
        ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))};
      if (await compartmentStore.removeAsync(filter)!==1) throw changed();
    }
    // Remove only the reviewed connector IDs. The collection hook would
    // also remove attachments that appeared after the snapshot.
    for (const element of [...latest,stored]) {
      if (await elementStore.removeAsync(exactFilter(element))!==1) throw changed();
    }
  } else if (await elementStore.removeAsync(exactFilter(stored))!==1) {
    return defer('The group changed before removal');
  }
  if (await elementStore.findOneAsync({_id:{$in:ids}}) || await compartmentStore.findOneAsync({elementId:{$in:ids}}))
    throw new Meteor.Error(errorPrefix+'-delete','The complete group removal could not be verified');
  await logStore.insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
    actionData:{elementNames:[groupName,...links.map(()=> 'Line')]}});
  return {status:'removed',elementIds:ids};
}

async function runNamedGroupChange(accountId,list,groupName) {
  const {diagramId,projectId,versionId,diagramTypeId,action,group,connectors,rows} = list ?? {};
  const endpoints = list?.endpoints ?? list?.classes;
  const validId = id=>typeof id==='string' && id.length>0;
  const minimum = groupName!=='DisjointClasses' && action==='remove' ? 2 : 3;
  if (![diagramId,projectId,versionId,diagramTypeId].every(validId) || !['add','remove'].includes(action) ||
      !Array.isArray(endpoints) || endpoints.length<minimum || (action==='remove' &&
        (!validId(group?.elementId) || !Array.isArray(connectors) || !Array.isArray(rows))))
    return {status:'deferred',reason:'The group has no complete diagram snapshot'};
  const userId = accountId || get_unknown_public_user_name();
  if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
    return {status:'deferred',reason:'The project version does not permit group edits'};
  if (pendingNamedGroupChanges.has(diagramId)) return {status:'deferred',reason:'Another sync is editing a standalone group'};
  pendingNamedGroupChanges.add(diagramId);
  try {
    if (list.reviewed===true && action==='remove') return await commitReviewedChange(
      session=>changeNamedGroup(userId,list,groupName,session),reason=>({status:'deferred',reason}),
      'Removing the reviewed group and its connectors');
    return await changeNamedGroup(userId,list,groupName);
  }
  finally { pendingNamedGroupChanges.delete(diagramId); }
}

async function removeReviewedPropertyGroup(list,session) {
  const {diagramId,projectId,versionId,diagramTypeId,field,edits,evidence,prefixes} = list;
  const scope = {diagramId,projectId,versionId};
  const defer = reason=>({status:'deferred',reason});
  const [base,cell] = field==='superProperties' ? ['SuperProperties','SuperProperty'] :
    field==='equivalentProperties' ? ['EquivalentProperties','EquivalentProperty'] : ['DisjointProperties','DisjointProperty'];
  const fields = ['Name','NameInv','Attributes',base,base+'Inv'];
  const elements = reviewCollection(Elements,true,session), compartments = reviewCollection(Compartments,true,session);
  const diagram = await reviewCollection(Diagrams,true,session).findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
  if (!diagram) return defer('The diagram or its project version changed');
  const elementTypes = await reviewCollection(ElementTypes,true,session).find({diagramTypeId,
    name:{$in:['Class','Association','ObjectProperty','DataProperty']}}).fetchAsync();
  const names = new Map(elementTypes.map(type=>[type._id,type.name]));
  const definitions = await reviewCollection(CompartmentTypes,true,session).find({diagramTypeId,
    elementTypeId:{$in:[...names.keys()]},name:{$in:fields}}).fetchAsync();
  const types = new Map(definitions.map(type=>[type._id,type]));
  const same = (a,b,fields)=>fields.every(field=>EJSON.equals(a[field]??null,b[field]??null));
  const witness = new Map(evidence.map(({row,elementId})=>[row.compartmentId,{row,elementId}]));
  const stored = await compartments.find({...scope,compartmentTypeId:{$in:[...types.keys()]}}).fetchAsync();
  if (witness.size!==evidence.length || stored.length!==witness.size || stored.some(row=>{
    const saved = witness.get(row._id);
    return !saved || saved.elementId!==row.elementId || saved.row.compartmentTypeId!==row.compartmentTypeId ||
      saved.row.name!==types.get(row.compartmentTypeId).name || !same(row,saved.row,axiomAnnotationRowFields);
  })) return defer('Property group rows or property names changed after Review');
  const operations = [];
  const storedRows = new Map(stored.map(row=>[row._id,row]));
  const relationCell = node=>propertyGraphicInput(node);
  const parseList = node=>{
    for (const value of [node?.input,node?.value]) {
      try {
        const list = Array.isArray(value)?value:JSON.parse(value);
        if (Array.isArray(list)) return list;
      } catch { /* The other field may contain the stored list. */ }
    }
    return null;
  };
  for (const {graphic,row,after,peers} of edits) {
    const current = storedRows.get(row.compartmentId), definition = current && types.get(current.compartmentTypeId);
    const owner = await elements.findOneAsync({_id:graphic.elementId,...scope});
    if (!owner || !current || current.elementId!==owner._id || definition?.elementTypeId!==owner.elementTypeId ||
        definition.name!==row.name || current.compartmentTypeId!==row.compartmentTypeId ||
        names.get(owner.elementTypeId)!==graphic.elementTypeName || graphic.elementTypeId!==owner.elementTypeId ||
        owner.type!==graphic.type || owner.targetId || !same(owner,graphic,propertyGraphicFields) ||
        !same(current,row,axiomAnnotationRowFields))
      return defer('A property group row or its owner changed before removal');
    const filter = {_id:current._id,...scope,elementId:owner._id,compartmentTypeId:current.compartmentTypeId,
      ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:current[field]??null}]))};
    if (definition.name===base || definition.name===base+'Inv') {
      const outer = current.subCompartments;
      const wrapper = outer?.[definition.name], fields = wrapper?.[definition.name];
      const input = relationCell(fields?.[cell]);
      if (after || peers.length!==1 || typeof input!=='string' || propertyNameIri(input,prefixes)!==peers[0] ||
          Object.keys(outer).length!==1 || Object.keys(wrapper).length!==1 ||
          Object.keys(fields).length!==1 || Object.keys(fields[cell]).some(key=>!['input','value'].includes(key)))
        return defer('A property relation row contains unrelated data');
      operations.push({filter});
    } else {
      const oldFields = current.subCompartments?.Attributes?.Attributes;
      const nextFields = after?.subCompartments?.Attributes?.Attributes;
      const oldItems = parseList(oldFields?.[base]), nextItems = parseList(nextFields?.[base]);
      const without = fields=>Object.fromEntries(Object.entries(fields).filter(([name])=>name!==base));
      if (definition.name!=='Attributes' || names.get(owner.elementTypeId)!=='Class' ||
          !oldItems || !nextItems || !EJSON.equals(without(oldFields),without(nextFields)) ||
          Object.keys(current.subCompartments).length!==1 || Object.keys(current.subCompartments.Attributes).length!==1 ||
          Object.keys(after.subCompartments).length!==1 || Object.keys(after.subCompartments.Attributes).length!==1 ||
          Object.keys(nextFields[base]).some(key=>!['input','value'].includes(key)) ||
          [after.input,after.value,nextFields[base].input,nextFields[base].value].some(value=>typeof value!=='string'))
        return defer('The reviewed Attribute edit would change unrelated fields');
      const remaining = oldItems.slice();
      for (const peer of peers) {
        const selected = remaining.map((item,index)=>({item,index})).filter(({item})=>
          propertyNameIri(typeof item==='string'?item:item?.value ?? item?.input,prefixes)===peer);
        if (selected.length!==1 || typeof selected[0].item==='object' &&
            Object.keys(selected[0].item).some(key=>!['name','input','value'].includes(key)))
          return defer('An Attribute relation item cannot be removed without risking other data');
        remaining.splice(selected[0].index,1);
      }
      if (!EJSON.equals(remaining,nextItems)) return defer('The Attribute edit does not match the reviewed relation items');
      const {input,value,subCompartments} = after;
      operations.push({filter,changes:{input,value,valueLC:value.toLowerCase(),subCompartments}});
    }
  }
  for (const {filter,changes} of operations) {
    const count = changes ? await compartments.updateAsync(filter,{$set:changes}) : await compartments.removeAsync(filter);
    if (count!==1) {
      const reason = 'A property group row changed before removal';
      if (session) throw new Meteor.Error('sync-reviewed-group-changed',reason);
      return defer(reason);
    }
  }
  return {status:'removed',compartmentIds:edits.map(edit=>edit.row.compartmentId)};
}

async function readDirectLineEndpoints(scope, diagramTypeId, expected, relationship = null, retainedAnonymousIds = [],
    {session,mixed,checkTargetMembership} = {}) {
  const elements = reviewCollection(Elements,!!session,session);
  const elementTypes = reviewCollection(ElementTypes,!!session,session);
  const compartmentTypes = reviewCollection(CompartmentTypes,!!session,session);
  const compartments = reviewCollection(Compartments,!!session,session);
  const boxes = [];
  for (const [index,endpoint] of expected.entries()) {
    const box = await elements.findOneAsync({_id:endpoint.id,...scope,type:'Box',elementTypeId:endpoint.elementTypeId});
    const className = relationship==='className';
    const anonymousInstance = relationship==='anonymousInstance';
    const individual = (relationship==='instance' || anonymousInstance || className) && index===0;
    const retainedClass = anonymousInstance && index>=2;
    const unnamedTarget = anonymousInstance && (index===1 || retainedAnonymousIds.includes(endpoint.id));
    const type = box && await elementTypes.findOneAsync({_id:box.elementTypeId,diagramTypeId,
      name:individual?'Object':'Class'});
    if (!type || box.targetId || !Array.isArray(endpoint.rows) ||
        (relationship && !retainedClass && !EJSON.equals(box.location,endpoint.location))) return null;
    const names = retainedClass && !unnamedTarget ? ['Name'] : individual ? ['Name','ClassName'] : className ? ['Name','Individuals'] :
      ['Name','EquivalentClasses',...(relationship && index===0 ? ['SuperClasses'] :
        anonymousInstance || mixed || checkTargetMembership ? ['Individuals'] : [])];
    const roots = await compartmentTypes.find({elementTypeId:type._id,diagramTypeId,
      name:{$in:names}}).fetchAsync();
    const rows = await compartments.find({...scope,elementId:endpoint.id,
      compartmentTypeId:{$in:roots.map(root=>root._id)}}).fetchAsync();
    if (rows.length!==endpoint.rows.length || rows.some(row=>{
      const saved = endpoint.rows.find(candidate=>candidate?.compartmentId===row._id);
      const fullSnapshot = className || anonymousInstance || mixed;
      const fields = fullSnapshot ? axiomAnnotationRowFields : ['input','value','subCompartments'];
      return !saved || row.compartmentTypeId!==saved.compartmentTypeId ||
        fullSnapshot && !roots.some(root=>root._id===row.compartmentTypeId && root.name===saved.name) ||
        !fields.every(field=>EJSON.equals(row[field]??null,saved[field]??null));
    })) return null;
    if (relationship) {
      const byName = name=>rows.filter(row=>roots.find(root=>root.name===name)?._id===row.compartmentTypeId);
      const names = byName('Name');
      if (checkTargetMembership && index===1 && byName('Individuals').some(populatedClassMembership)) return null;
      const named = names.some(row=>String(row.input ?? row.value ?? '').trim());
      const unnamed = index===0 && relationship==='anonymous' || unnamedTarget;
      if (unnamed ? named || names.length>1 || byName('EquivalentClasses').length!==1
        : !named || names.length!==1) return null;
      if (anonymousInstance && (individual || unnamedTarget)) {
        const blankRoots = individual ? byName('ClassName') : names;
        if (blankRoots.length>1 || blankRoots.some(row=>[row.input,row.value].some(value=>
          value!=null && (typeof value!=='string' || value.trim())) || !simplePropertyCell(row.subCompartments))) return null;
      }
    }
    boxes.push(box);
  }
  return boxes;
}

async function matchesAnonymousSubclassEndpoints(scope, diagramTypeId, owner, expected) {
  const ids = [owner.startElement,owner.endElement];
  if (owner.type!=='Line' || !Array.isArray(expected) || expected.length!==2 ||
      ids[0]===ids[1] || !ids.every((id,index)=>id && id===expected[index]?.id)) return false;
  const [lines,attached] = await Promise.all([
    Elements.find({...scope,type:'Line',elementTypeId:owner.elementTypeId,
      startElement:ids[0],endElement:ids[1]}).fetchAsync(),
    Elements.find({$or:[{startElement:owner._id},{endElement:owner._id}]}).fetchAsync()
  ]);
  if (lines.length!==1 || lines[0]._id!==owner._id || attached.length) return false;
  return !!await readDirectLineEndpoints(scope,diagramTypeId,expected);
}

const pendingDirectLineChanges = new Set();

const populatedClassMembership = row=>![row.input,row.value,row.subCompartments].every(simplePropertyCell);

async function hasClassMembershipRows(scope, diagramTypeId, types) {
  const classTypes = types.filter(type=>type.name==='Class').map(type=>type._id);
  const memberships = await CompartmentTypes.find({diagramTypeId,name:'Individuals',
    elementTypeId:{$in:classTypes}}).fetchAsync();
  const rows = await Compartments.find({...scope,compartmentTypeId:{$in:memberships.map(type=>type._id)}}).fetchAsync();
  return rows.some(populatedClassMembership);
}

async function matchesInstanceOfClassDefinitions(scope, diagramTypeId, types, expected) {
  const classIds = types.filter(type=>type.name==='Class').map(type=>type._id);
  const selector = {elementTypeId:{$in:classIds}};
  const [boxes,definitions] = await Promise.all([
    Elements.find({...scope,...selector,type:'Box'}).fetchAsync(),
    CompartmentTypes.find({diagramTypeId,...selector,name:{$in:['Name','EquivalentClasses']}}).fetchAsync()
  ]);
  const byId = new Map(expected.map(box=>[box.id,new Map(box.rows.map(row=>[row.compartmentId,row]))]));
  if (byId.size!==expected.length || boxes.length!==byId.size || !boxes.every(box=>byId.has(box._id))) return false;
  const rows = await Compartments.find({...scope,elementId:{$in:boxes.map(box=>box._id)},
    compartmentTypeId:{$in:definitions.map(root=>root._id)}}).fetchAsync();
  if (!rows.every(row=>{
    const saved = byId.get(row.elementId).get(row._id);
    return saved && row.compartmentTypeId===saved.compartmentTypeId &&
      ['input','value','subCompartments'].every(field=>EJSON.equals(row[field]??null,saved[field]??null));
  })) return false;
  return rows.length===expected.reduce((count,box)=>count+box.rows.length,0);
}

async function changeVerifiedDirectLine(userId, list, sourceKind, session) {
  const {diagramId,projectId,versionId,diagramTypeId,action,endpoints,oldLine,points,allowAnnotations,
    retainedLineIds=[],retainedAnonymousTargetIds=[],classDefinitions,classNameCompartmentId,ordinal,
    checkTargetMembership} = list;
  const scope = {diagramId,projectId,versionId};
  const deferred = reason=>({status:'deferred',reason});
  const [source,target] = endpoints;
  const anonymousInstance = sourceKind==='anonymousInstance';
  const mixed = sourceKind==='mixedInstance';
  const instance = sourceKind==='instance' || anonymousInstance || mixed;
  const representation = instance ? 'InstanceOf' : 'Generalization';
  const typeNames = instance ? ['InstanceOf','ObjectList','Class'] : ['Generalization','AssocToFork','GeneralizationToFork'];
  const collection = model=>reviewCollection(model,mixed,session);
  const elements = collection(Elements), compartments = collection(Compartments);
  const elementTypes = collection(ElementTypes), compartmentTypes = collection(CompartmentTypes);
  const diagram = await collection(Diagrams).findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
  const types = await elementTypes.find({diagramTypeId,name:{$in:typeNames}}).fetchAsync();
  const lineTypes = types.filter(type=>type.name===representation && type.type==='Line');
  if (!diagram || lineTypes.length!==1) return deferred(`The diagram has no unique ${representation} type`);
  const [type] = lineTypes;
  const sourceFork = types.filter(type=>type.name==='AssocToFork').map(type=>type._id);
  const targetFork = types.filter(type=>type.name==='GeneralizationToFork').map(type=>type._id);
  const pair = {...scope,type:'Line',elementTypeId:type._id,startElement:source.id,endElement:target.id};
  const {startElement,endElement,...lineScope} = pair;
  const matchingLines = sourceKind==='anonymous' ? pair : anonymousInstance ? {...scope,elementTypeId:type._id,
    $or:['startElement','endElement','targetId'].map(field=>({[field]:source.id}))} :
    {...lineScope,$or:[{startElement,endElement},{startElement:endElement,endElement:startElement}]};
  const competingElements = instance
    ? {...scope,elementTypeId:{$in:types.filter(type=>type.name==='ObjectList').map(type=>type._id)}}
    : {...scope,$or:[
      {startElement:source.id,elementTypeId:{$in:sourceFork}},
      {endElement:source.id,elementTypeId:{$in:sourceFork}},
      {startElement:target.id,elementTypeId:{$in:targetFork}},
      {endElement:target.id,elementTypeId:{$in:targetFork}}
    ]};
  const boxes = await readDirectLineEndpoints(scope,diagramTypeId,endpoints,mixed?'instance':sourceKind,retainedAnonymousTargetIds,
    {session,mixed,checkTargetMembership});
  const lines = await elements.find(matchingLines).fetchAsync();
  const competing = await elements.find(competingElements).fetchAsync();
  if (!boxes || competing.length || anonymousInstance && await hasClassMembershipRows(scope,diagramTypeId,types)) return deferred(instance ?
    'An InstanceOf endpoint, ClassName, or ObjectList changed before writing' :
    'A Class endpoint, definition, or fork changed before writing');
  const linesById = new Map(lines.map(line=>[line._id,line]));
  if (anonymousInstance && (lines.length!==retainedLineIds.length+(action==='remove'?1:0) || retainedLineIds.some((id,index)=>{
    const retained = linesById.get(id);
    return retained?.type!=='Line' || retained.targetId || retained.startElement!==source.id ||
      retained.endElement!==endpoints[index+2].id;
  }))) return deferred('The other InstanceOf lines changed or are ambiguous');
  if (action==='add') {
    if (!anonymousInstance && lines.length) return deferred('The Generalization already exists or is ambiguous');
    const style = type.styles?.find(style=>style.name==='Default') ?? type.styles?.[0];
    const [from,to] = boxes.map(box=>box.location);
    if (!style || !validOrthogonalPoints(points) ||
        !routeEndpointMatchesBox(from,from,points[0],points[1]) ||
        !routeEndpointMatchesBox(to,to,points.at(-2),points.at(-1)))
      return deferred(`The new ${representation} route or style could not be verified`);
    const labelTypes = anonymousInstance ? await CompartmentTypes.find({diagramTypeId,elementTypeId:type._id,name:'Label'}).fetchAsync() : [];
    const label = labelTypes[0], labelStyle = label?.styles?.[0];
    if (anonymousInstance && (labelTypes.length!==1 || !labelStyle ||
        !await matchesInstanceOfClassDefinitions(scope,diagramTypeId,types,classDefinitions)))
      return deferred('The InstanceOf Label style or unnamed Class definitions could not be verified');
    const doc = {...pair,diagramTypeId,points,styleId:style.id,
      layoutSettings:(anonymousInstance?style.layoutSettings:undefined) ?? type.layoutSettings ?? {},
      style:{elementStyle:style.elementStyle,startShapeStyle:style.startShapeStyle,
        endShapeStyle:style.endShapeStyle,lineType:type.lineType??'Orthogonal'}};
    const elementId = await Elements.insertAsync(doc);
    let labelId;
    try {
      if (anonymousInstance) {
        const labelDoc = {...scope,diagramTypeId,elementId,elementTypeId:type._id,compartmentTypeId:label._id,
          type:label.type||'text',index:label.index,styleId:labelStyle.id,style:labelStyle.style,
          isObjectRepresentation:false,input:'<<instanceOf>>',value:'<<instanceOf>>',valueLC:'<<instanceof>>'};
        labelId = await Compartments.insertAsync(labelDoc);
        if (!await Compartments.findOneAsync({_id:labelId,elementId,value:labelDoc.value}))
          throw new Meteor.Error('sync-instanceof-unverified','The new InstanceOf Label could not be verified');
      }
      if (!await Elements.findOneAsync({_id:elementId,...pair}))
        throw new Meteor.Error('sync-direct-line-unverified',`The new ${representation} could not be verified`);
      return {status:'added',elementId};
    } catch (error) {
      if (anonymousInstance) {
        const [attached,rows,file,section,ownedType] = await Promise.all([
          Elements.findOneAsync({$or:[{startElement:elementId},{endElement:elementId},{targetId:elementId}]}),
          Compartments.find({elementId}).fetchAsync(),DiagramFiles.findOneAsync({elementId}),
          ElementsSections.findOneAsync({elementId}),ElementTypes.findOneAsync({elementId})
        ]);
        if (attached || file || section || ownedType || rows.some(row=>row._id!==labelId || row.value!=='<<instanceOf>>') ||
            await Elements.removeAsync({_id:elementId,...pair,points:{$eq:points},targetId:{$eq:null}})!==1 &&
            await Elements.findOneAsync({_id:elementId}))
          throw new Meteor.Error('sync-instanceof-add','A concurrent edit prevented restoring the original diagram');
      }
      throw error;
    }
  }

  const graphic = oldLine.graphic;
  const line = linesById.get(graphic.elementId);
  if ((!anonymousInstance && lines.length!==1) || !line || line.type!=='Line' || line.startElement!==source.id ||
      line.endElement!==target.id || line.targetId || !simplePropertyCell(line.data) ||
      !propertyGraphicFields.every(field=>EJSON.equals(line[field]??null,graphic[field]??null)))
    return deferred(`The ${representation} changed or is ambiguous`);
  const elementId = line._id;
  const rows = await compartments.find({elementId}).fetchAsync();
  const definitions = await compartmentTypes.find({diagramTypeId,elementTypeId:type._id,
    name:{$in:instance?['Annotation','Label']:['Annotation']}}).fetchAsync();
  if (await elements.findOneAsync({$or:[{startElement:elementId},{endElement:elementId},{targetId:elementId}]}) ||
      await collection(DiagramFiles).findOneAsync({elementId}) ||
      await collection(ElementsSections).findOneAsync({elementId}) || await elementTypes.findOneAsync({elementId}))
    return deferred(`The ${representation} has an attachment`);
  const expected = new Map(oldLine.rows.map(row=>[row.compartmentId,row]));
  const compartmentNames = new Map(definitions.map(type=>[type._id,type.name]));
  const labels = rows.filter(row=>compartmentNames.get(row.compartmentTypeId)==='Label');
  if (expected.size!==oldLine.rows.length || rows.length!==expected.size || labels.length>1 || rows.some(row=>{
    const saved = expected.get(row._id), name = compartmentNames.get(row.compartmentTypeId);
    if (!saved || !name || row.compartmentTypeId!==saved.compartmentTypeId ||
        !Object.keys(scope).every(field=>row[field]===scope[field]) ||
        !axiomAnnotationRowFields.every(field=>EJSON.equals(row[field]??null,saved[field]??null))) return true;
    if (name==='Label') return row.subCompartments!=null ||
      [row.input,row.value].some(value=>!['','<<instanceOf>>'].includes(value ?? ''));
    return !(emptyAxiomAnnotation(row,'Annotation') || allowAnnotations===true &&
      knownAxiomAnnotation(row,'Annotation') && plainAxiomAnnotationCells(row,'Annotation'));
  })) return deferred(`${representation} compartments changed or contain annotations or unrelated data to preserve`);
  const unchanged = Object.fromEntries(propertyGraphicFields.map(field=>[field,{$eq:line[field]??null}]));
  const lineFilter = {_id:elementId,...pair,...unchanged};
  let editedClassName;
  if (mixed) {
    const classNames = source.rows.filter(row=>row.name==='ClassName');
    const [row] = classNames;
    editedClassName = removeClassNameOperand(row,ordinal);
    if (classNames.length!==1 || row.compartmentId!==classNameCompartmentId || !editedClassName ||
        row.subCompartments!=null && !EJSON.equals(row.subCompartments,{}) ||
        target.rows.some(row=>row.name==='Individuals' && populatedClassMembership(row)))
      return deferred('The ClassName assertion changed or has another representation');
    // Raw writes remove only the verified line and its rows inside the same transaction as the ClassName edit.
    const exactRow = (id,owner,row)=>({_id:id,...scope,elementId:owner,compartmentTypeId:row.compartmentTypeId,
      ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))});
    const changed = ()=>new Meteor.Error('sync-reviewed-class-assertion-changed',
      'ClassName or InstanceOf changed before both representations could be removed');
    if (await compartments.updateAsync(exactRow(classNameCompartmentId,source.id,row),{$set:editedClassName})!==1)
      throw changed();
    for (const lineRow of rows) {
      if (await compartments.removeAsync(exactRow(lineRow._id,elementId,lineRow))!==1) throw changed();
    }
    if (await elements.removeAsync(lineFilter)!==1) throw changed();
  } else if (await elements.removeAsync(lineFilter)!==1 || await elements.findOneAsync({_id:elementId}) ||
      await compartments.findOneAsync({elementId}))
    throw new Meteor.Error('sync-direct-line-unverified',`The ${representation} removal could not be verified`);
  await collection(DiagramLogs).insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
    actionData:{elementNames:[representation]}});
  return {status:'removed',elementId,...(mixed ? {compartmentId:classNameCompartmentId,...editedClassName} : {})};
}

async function runVerifiedDirectLineChange(actorId, list, sourceKind, allowInstanceOfAdd = false) {
  const {diagramId,projectId,versionId,diagramTypeId,action,endpoints,oldLine,retainedLineIds=[],
    retainedAnonymousTargetIds=[],classDefinitions,classNameCompartmentId,ordinal,checkTargetMembership} = list ?? {};
  const valid = id=>typeof id==='string' && !!id;
  const anonymousInstance = sourceKind==='anonymousInstance';
  const mixed = sourceKind==='mixedInstance';
  if (![diagramId,projectId,versionId,diagramTypeId].every(valid) || !['add','remove'].includes(action) ||
      (mixed ? !valid(classNameCompartmentId) : classNameCompartmentId!==undefined) ||
      checkTargetMembership!==undefined && (sourceKind!=='instance' || checkTargetMembership!==true) ||
      ordinal!==undefined && (!mixed || !Number.isSafeInteger(ordinal) || ordinal<0) ||
      sourceKind!=='anonymous' && action!==(allowInstanceOfAdd?'add':'remove') ||
      allowInstanceOfAdd && (!Array.isArray(classDefinitions) || !classDefinitions.every(box=>valid(box?.id) &&
        Array.isArray(box?.rows) && box.rows.every(row=>valid(row?.compartmentId)))) ||
      !Array.isArray(retainedLineIds) || !retainedLineIds.every(valid) ||
      !Array.isArray(endpoints) || endpoints.length!==2+(anonymousInstance?retainedLineIds.length:0) ||
      (anonymousInstance && (new Set(retainedLineIds).size!==retainedLineIds.length ||
        retainedLineIds.includes(oldLine?.graphic?.elementId))) ||
      !endpoints.every(item=>valid(item?.id) && valid(item?.elementTypeId) && Array.isArray(item?.rows)) ||
      new Set(endpoints.map(endpoint=>endpoint.id)).size!==endpoints.length ||
      !Array.isArray(retainedAnonymousTargetIds) || retainedAnonymousTargetIds.some(id=>
        !anonymousInstance || !endpoints.slice(2).some(endpoint=>endpoint.id===id)) ||
      (action==='remove' && (!valid(oldLine?.graphic?.elementId) || !Array.isArray(oldLine?.rows))))
    return {status:'deferred',reason:'The relationship line snapshot is incomplete'};
  const userId = actorId || get_unknown_public_user_name();
  if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
    return {status:'deferred',reason:'The project version does not permit relationship line edits'};
  const instance = sourceKind==='instance' || anonymousInstance || mixed;
  // Two reviewed InstanceOf edits on the same Object would otherwise both see each other's line as retained.
  const key = JSON.stringify(instance?[diagramId,endpoints[0].id]:[diagramId,endpoints[0].id,endpoints[1].id]);
  if (pendingDirectLineChanges.has(key))
    return {status:'deferred',reason:'Another sync is editing this relationship line'};
  pendingDirectLineChanges.add(key);
  try {
    if (mixed) return await commitReviewedChange(
      session=>changeVerifiedDirectLine(userId,list,sourceKind,session),reason=>({status:'deferred',reason}),
      'Removing ClassName and InstanceOf together');
    return await changeVerifiedDirectLine(userId,list,sourceKind);
  }
  finally {pendingDirectLineChanges.delete(key);}
}

function classNameFields(input) {
  const value = input ? ': '+input : '';
  return {input,value,valueLC:value.toLowerCase()};
}

function removeClassNameOperand(row, ordinal) {
  const text = row?.input ?? row?.value?.replace?.(/^:\s+/u,'');
  if (typeof text!=='string' || !text.trim()) return null;
  const parts = text.trim().split(/\s+and\s+/u);
  if (ordinal===undefined && parts.length!==1 || ordinal!==undefined && ordinal>=parts.length) return null;
  return classNameFields(parts.filter((_,index)=>index!==(ordinal ?? 0)).join(' and '));
}

async function writeVerifiedClassName(actorId, list, action) {
  const {diagramId,projectId,versionId,diagramTypeId,endpoints,compartmentId,anonymous=false,replacement,ordinal,
    retainedLineIds=[]} = list ?? {};
  const defer = reason=>({status:'deferred',reason});
  const replacing = action==='replace';
  const removingType = action==='removeType';
  if (removingType ? anonymous || !Number.isSafeInteger(ordinal) || ordinal<0 : ordinal!==undefined)
    return defer('The named ClassName type position is incomplete');
  if (replacing ? (!anonymous || typeof replacement!=='string' || !replacement.trim()) :
      Object.hasOwn(list ?? {},'replacement'))
    return defer('Use Replace with a nonempty expression or Clear without replacement text');
  const valid = id=>typeof id==='string' && !!id;
  if (![diagramId,projectId,versionId,diagramTypeId,compartmentId].every(valid) ||
      !Array.isArray(retainedLineIds) || !retainedLineIds.every(valid) || new Set(retainedLineIds).size!==retainedLineIds.length ||
      retainedLineIds.length && !(anonymous && replacing) ||
      typeof anonymous!=='boolean' || !Array.isArray(endpoints) || endpoints.length!==(anonymous?1+retainedLineIds.length:2) ||
      !endpoints.every(item=>valid(item?.id) && valid(item?.elementTypeId) && Array.isArray(item?.rows)) ||
      new Set(endpoints.map(endpoint=>endpoint.id)).size!==endpoints.length) return defer('The ClassName snapshot is incomplete');
  const userId = actorId || get_unknown_public_user_name();
  if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
    return defer('The project version does not permit ClassName edits');
  const [source,target] = endpoints;
  const rows = source.rows.filter(row=>row?.name==='ClassName');
  const [row] = rows;
  if (rows.length!==1 || row.compartmentId!==compartmentId ||
      typeof (row.input ?? row.value)!=='string' || !(row.input ?? row.value).trim() ||
      row.subCompartments!=null && !EJSON.equals(row.subCompartments,{}) ||
      target?.rows.some(row=>row?.name==='Individuals' && populatedClassMembership(row)))
    return defer('The saved ClassName assertion has another owner or is not a scalar row');
  const scope = {diagramId,projectId,versionId};
  const [diagram,boxes,types] = await Promise.all([
    Diagrams.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId}),
    readDirectLineEndpoints(scope,diagramTypeId,endpoints,'className'),
    ElementTypes.find({diagramTypeId,name:{$in:['InstanceOf','ObjectList','Class']}}).fetchAsync()
  ]);
  if (!diagram || !boxes) return defer('The ClassName assertion or its endpoint compartments changed');
  const lineTypes = types.filter(type=>type.name==='InstanceOf').map(type=>type._id);
  const listTypes = types.filter(type=>type.name==='ObjectList').map(type=>type._id);
  const competingList = await Elements.findOneAsync({...scope,elementTypeId:{$in:listTypes}});
  const lines = await Elements.find({...scope,elementTypeId:{$in:lineTypes},
    $or:['startElement','endElement','targetId'].map(field=>({[field]:source.id}))}).fetchAsync();
  if (competingList || lines.length!==retainedLineIds.length || retainedLineIds.some((id,index)=>
    !lines.some(line=>line._id===id && line.type==='Line' && !line.targetId &&
      line.startElement===source.id && line.endElement===endpoints[index+1].id)))
    return defer('The graphical class assertions changed or include another representation');
  if (anonymous && await hasClassMembershipRows(scope,diagramTypeId,types))
    return defer('A Class Individuals compartment may also represent the assertion');
  const unchanged = Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]));
  const cell = {_id:compartmentId,...scope,elementId:source.id,compartmentTypeId:row.compartmentTypeId};
  const fields = replacing || anonymous ? classNameFields(replacing ? replacement : '') :
    removeClassNameOperand(row,ordinal);
  if (!fields) return defer('The saved ClassName does not have a verified type at this position');
  if (await Compartments.updateAsync({...cell,...unchanged},{$set:fields})!==1)
    return defer('The ClassName row changed before it could be edited');
  if (!await Compartments.findOneAsync({...cell,...fields}))
    throw new Meteor.Error('sync-class-name-unverified','The saved ClassName change could not be verified');
  return {status:replacing?'updated':'removed',compartmentId,...(removingType ? fields : {})};
}

const classReviewTextFields = {SuperClasses:'SuperClass',EquivalentClasses:'EquivalentClass',DisjointClasses:'DisjointClass'};
const classReviewLineTypes = ['Generalization','EquivalentClass','Disjoint','ComplementOf','Restriction'];
const classReviewAdjacentTypes = [...classReviewLineTypes,'AssocToFork','GeneralizationToFork','Line'];
const classReviewFlagFields = ['Role','IsInverse','Some','Only','Multiplicity'];

function permittedClassReviewAnnotation(row,allow) {
  return emptyAxiomAnnotation(row,'Annotation') ||
    allow===true && knownAxiomAnnotation(row,'Annotation') && plainAxiomAnnotationCells(row,'Annotation');
}

function permittedClassReviewText(row,root,allow) {
  const wrapper = row.subCompartments?.[root];
  const cells = wrapper?.[root];
  const field = classReviewTextFields[root];
  if (!field || !cells || Object.keys(row.subCompartments).length!==1 || Object.keys(wrapper).length!==1 ||
      typeof propertyGraphicInput(cells[field])!=='string' || !propertyGraphicInput(cells[field]).trim() ||
      Object.entries(cells[field]).some(([key,value])=>!['input','value'].includes(key) ||
        value!=null && typeof value!=='string')) return false;
  return Object.entries(cells).every(([name,cell])=>name===field ||
    (name==='Annotation' ? simplePropertyCell(cell) ||
      permittedClassReviewAnnotation({subCompartments:{Annotation:cell}},allow) : simplePropertyCell(cell)));
}

async function removeReviewedClassAxiom(actorId,list) {
  const {diagramId,projectId,versionId,diagramTypeId,endpoints,adjacent,selectedRows,lines,allowAnnotations} = list ?? {};
  const scope = {diagramId,projectId,versionId};
  const defer = reason=>({status:'deferred',reason});
  const valid = value=>typeof value==='string' && value.length>0;
  const snapshot = row=>valid(row?.compartmentId) && valid(row.compartmentTypeId);
  if (![diagramId,projectId,versionId,diagramTypeId].every(valid) ||
      !Array.isArray(endpoints) || !endpoints.length || !endpoints.every(box=>valid(box?.id) &&
        valid(box.elementTypeId) && Array.isArray(box.rows) && box.rows.every(snapshot)) ||
      !Array.isArray(selectedRows) || !selectedRows.every(item=>valid(item?.id) && snapshot(item.row)) ||
      !Array.isArray(lines) || lines.length>1 || !lines.every(line=>valid(line?.graphic?.elementId) &&
        Array.isArray(line.rows) && line.rows.every(snapshot)) ||
      !Array.isArray(adjacent) || !adjacent.every(line=>valid(line?.elementId)) || !selectedRows.length && !lines.length)
    return defer('The Class axiom review snapshot is incomplete');

  const userId = actorId || get_unknown_public_user_name();
  if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
    return defer('The project version does not permit Class axiom edits');

  const endpointIds = endpoints.map(box=>box.id);
  const lineIds = lines.map(line=>line.graphic.elementId);
  const compartmentIds = selectedRows.map(item=>item.row.compartmentId);
  if (new Set(endpointIds).size!==endpoints.length || new Set(compartmentIds).size!==selectedRows.length)
    return defer('The same Class endpoint or row occurs more than once in the review');

  const elements = Elements.rawCollection(), compartments = Compartments.rawCollection();
  const types = ElementTypes.rawCollection(), definitions = CompartmentTypes.rawCollection();
  const logs = DiagramLogs.rawCollection();
  const allRootNames = ['Name',...Object.keys(classReviewTextFields)];
  const multiDocument = lines.length + selectedRows.length + lines.reduce((n,line)=>n+line.rows.length,0)>1;
  const changed = 'The Class axiom or its dependencies changed after Review';
  const equalFields = (current,saved,fields)=>fields.every(field=>EJSON.equals(current[field]??null,saved[field]??null));
  const unchanged = (row,fields)=>Object.fromEntries(fields.map(field=>[field,{$eq:row[field]??null}]));
  const elementFilter = (saved,type)=>({_id:saved.elementId,...scope,type,elementTypeId:saved.elementTypeId,
    ...unchanged(saved,propertyGraphicFields)});
  const rowFilter = (row,id)=>({_id:row.compartmentId,...scope,elementId:id,compartmentTypeId:row.compartmentTypeId,
    ...unchanged(row,axiomAnnotationRowFields)});

  async function verifyAndRemove(session) {
    const options = session ? {session} : {};
    const getOne = (collection,filter)=>collection.findOne(filter,options);
    const getAll = (collection,filter)=>collection.find(filter,options).toArray();
    const diagram = await getOne(Diagrams.rawCollection(),{_id:diagramId,projectId,versionId,diagramTypeId});
    if (!diagram) return defer('The active project version or diagram type changed');
    const definitionsByElement = new Map((await getAll(types,{diagramTypeId})).map(doc=>[doc._id,doc]));
    const allDefinitions = await getAll(definitions,{diagramTypeId});
    const names = new Map(allDefinitions.map(doc=>[doc._id,doc]));
    const attachmentQuery = id=>({$or:['startElement','endElement','targetId'].map(field=>({[field]:id}))});
    const exactRows = (expected,current,owner)=>{
      const byId = new Map(expected.map(row=>[row.compartmentId,row]));
      return byId.size===expected.length && current.length===expected.length && current.every(row=>{
        const stored = byId.get(row._id);
        const definition = names.get(row.compartmentTypeId);
        return stored && definition?.elementTypeId===owner.elementTypeId && definition.name===stored.name &&
          row.elementId===owner.id && equalFields(row,scope,Object.keys(scope)) &&
          row.compartmentTypeId===stored.compartmentTypeId && equalFields(row,stored,axiomAnnotationRowFields);
      });
    };
    for (const box of endpoints) {
      const current = await getOne(elements,{_id:box.id,...scope,type:'Box',elementTypeId:box.elementTypeId,targetId:null});
      const type = definitionsByElement.get(box.elementTypeId);
      if (!current || type?.name!=='Class' || type.type!=='Box') return defer(changed);
      const rootIds = allDefinitions.filter(doc=>doc.elementTypeId===box.elementTypeId &&
        allRootNames.includes(doc.name)).map(doc=>doc._id);
      const currentRows = await getAll(compartments,{elementId:box.id,compartmentTypeId:{$in:rootIds}});
      if (!exactRows(box.rows,currentRows,box)) return defer(changed);
    }
    const adjacentIds = [...definitionsByElement.values()].filter(type=>classReviewAdjacentTypes.includes(type.name))
      .map(type=>type._id);
    const incident = await getAll(elements,{...scope,elementTypeId:{$in:adjacentIds},
      $or:['startElement','endElement','targetId'].map(field=>({[field]:{$in:endpointIds}}))});
    const incidentById = new Map(incident.map(line=>[line._id,line]));
    if (new Set(adjacent.map(line=>line.elementId)).size!==adjacent.length || incident.length!==adjacent.length ||
        adjacent.some(line=>{
          const current = incidentById.get(line.elementId);
          return !current || current.elementTypeId!==line.elementTypeId ||
            !equalFields(current,line,['startElement','endElement','targetId','type']);
        })) return defer(changed);

    const rowWrites = [];
    for (const {id,row} of selectedRows) {
      const owner = endpoints.find(box=>box.id===id);
      if (!owner?.rows.some(stored=>stored.compartmentId===row.compartmentId &&
         stored.compartmentTypeId===row.compartmentTypeId && equalFields(stored,row,axiomAnnotationRowFields)) ||
          names.get(row.compartmentTypeId)?.name!==row.name || !permittedClassReviewText(row,row.name,allowAnnotations))
        return defer('A Class axiom row has unverified content');
      rowWrites.push(rowFilter(row,id));
    }
    let lineWrite = null;
    for (const {graphic,rows} of lines) {
      const id = graphic.elementId, type = definitionsByElement.get(graphic.elementTypeId);
      if (type?.type!=='Line' || type.name!==graphic.elementTypeName || !classReviewLineTypes.includes(type.name) ||
          graphic.targetId || !endpointIds.includes(graphic.startElement) || !endpointIds.includes(graphic.endElement))
        return defer('A Class axiom line has unverified endpoints or type');
      const selector = elementFilter(graphic,'Line');
      const current = await getOne(elements,selector);
      if (!current || !simplePropertyCell(current.data)) return defer(changed);
      const currentRows = await getAll(compartments,{elementId:id});
      const fieldCounts = rows.filter(row=>row.name!=='Annotation').map(row=>row.name);
      const safeLineRow = row=>{
        if (row.name==='Annotation') return permittedClassReviewAnnotation(row,allowAnnotations);
        if (type.name==='ComplementOf' && row.name==='Label')
          return row.subCompartments==null && [row.input,row.value].every(value=>['','<<complementOf>>'].includes(value ?? ''));
        return type.name==='Restriction' && classReviewFlagFields.includes(row.name) &&
          simplePropertyCell(row.subCompartments) &&
          [row.input,row.value].every(value=>value==null || ['string','boolean','number'].includes(typeof value));
      };
      if (!exactRows(rows,currentRows,{id,elementTypeId:graphic.elementTypeId}) ||
          fieldCounts.length!==new Set(fieldCounts).size || rows.some(row=>!safeLineRow(row)))
        return defer('The Class relationship contains changed or unverified compartments');
      if (await getOne(elements,attachmentQuery(id)) ||
          await getOne(DiagramFiles.rawCollection(),{elementId:id}) ||
          await getOne(ElementsSections.rawCollection(),{elementId:id}) || await getOne(types,{elementId:id}))
        return defer('The Class relationship has a dependent element, file, or section');
      lineWrite = selector;
      rowWrites.push(...rows.map(row=>rowFilter(row,id)));
    }

    // Delete only the verified documents. The normal Elements remove hook
    // cascades to neighboring elements and is deliberately bypassed here.
    for (const filter of rowWrites) {
      if ((await compartments.deleteOne(filter,options)).deletedCount!==1)
        throw new Meteor.Error('sync-class-axiom-changed',changed);
    }
    if (lineWrite && (await elements.deleteOne(lineWrite,options)).deletedCount!==1)
      throw new Meteor.Error('sync-class-axiom-changed',changed);
    if (lineWrite) await logs.insertOne({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
      actionData:{elementNames:lines.map(line=>line.graphic.elementTypeName)}},options);
    return {status:'removed',compartmentIds,lineIds};
  }

  let outcome;
  try {
    if (!multiDocument) return await verifyAndRemove();
    const client = elements.client ?? MongoInternals.defaultRemoteCollectionDriver().mongo.client;
    if (typeof client?.withSession!=='function')
      return defer('Removing these representations together requires MongoDB transaction support');
    outcome = await client.withSession(session=>session.withTransaction(()=>verifyAndRemove(session),
      {readConcern:{level:'snapshot'},writeConcern:{w:'majority'}}));
  } catch (error) {
    if (error.code===20 || error.codeName==='IllegalOperation')
      return defer('Removing these representations together requires a MongoDB replica set');
    if (error.error==='sync-class-axiom-changed') return defer(changed);
    throw error;
  }
  return outcome;
}

Meteor.methods({
  async 'owlgred.sync.removeReviewedIndividualFact'(list) {
    const {diagramId,projectId,versionId,diagramTypeId,owners,adjacent,links,text,roles,prefixes,lineId} = list ?? {};
    const id = value=>typeof value==='string' && value.length>0;
    const validGraphic = value=>id(value?.elementId) && id(value.elementTypeId);
    const validRows = rows=>Array.isArray(rows) && rows.every(row=>id(row?.compartmentId) && id(row.compartmentTypeId));
    const defer = reason=>({status:'deferred',reason});
    if (![diagramId,projectId,versionId,diagramTypeId].every(id) || !prefixes || typeof prefixes!=='object' ||
        Array.isArray(prefixes) || !Array.isArray(owners) || !owners.every(owner=>validGraphic(owner?.graphic) &&
          validRows(owner.rows) && id(owner.iri)) || new Set(owners.map(owner=>owner.graphic.elementId)).size!==owners.length ||
        !Array.isArray(adjacent) || !adjacent.every(validGraphic) || !Array.isArray(links) ||
        !links.every(link=>validGraphic(link?.graphic) && validRows(link.rows)) ||
        (text ? !Object.hasOwn(reviewedIndividualTextRoots,text.root) || !['data','relation'].includes(text.kind) ||
          owners.length!==(text.kind==='data'?1:2) || !Array.isArray(text.rows) || !text.rows.length ||
          text.rows.length>owners.length || !text.rows.every(row=>id(row?.id) && id(row.compartmentId)) ||
          new Set(text.rows.map(row=>row.id)).size!==text.rows.length :
          owners.length!==2 || !id(lineId) || !Array.isArray(roles) || !roles.length ||
          !roles.every(role=>Object.hasOwn(reviewedIndividualRoles,role?.side)) ||
          new Set(roles.map(role=>role.side)).size!==roles.length))
      return defer('The individual assertion Review snapshot is incomplete');
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
      return defer('The project version does not permit individual assertion edits');
    return removeReviewedIndividualFact(userId,list);
  },

  async 'owlgred.sync.removeReviewedClassAxiom'(list) {
    return removeReviewedClassAxiom(this.userId,list);
  },

  async 'owlgred.sync.changeAnonymousSubclassLine'(list) {
    return runVerifiedDirectLineChange(this.userId,list,'anonymous');
  },

  async 'owlgred.sync.removeReviewedNamedGeneralization'(list) {
    return runVerifiedDirectLineChange(this.userId,list,'named');
  },

  async 'owlgred.sync.removeReviewedInstanceOf'(list) {
    return runVerifiedDirectLineChange(this.userId,list,'instance');
  },

  async 'owlgred.sync.removeReviewedMixedClassAssertion'(list) {
    if (list?.ordinal!==undefined) return {status:'deferred',reason:'Use the shared ClassName type removal method'};
    return runVerifiedDirectLineChange(this.userId,list,'mixedInstance');
  },

  async 'owlgred.sync.removeReviewedMixedClassAssertionType'(list) {
    if (list?.ordinal===undefined) return {status:'deferred',reason:'The named ClassName type position is incomplete'};
    return runVerifiedDirectLineChange(this.userId,list,'mixedInstance');
  },

  async 'owlgred.sync.removeReviewedAnonymousInstanceOf'(list) {
    return runVerifiedDirectLineChange(this.userId,list,'anonymousInstance');
  },

  async 'owlgred.sync.addAnonymousInstanceOf'(list) {
    return runVerifiedDirectLineChange(this.userId,list,'anonymousInstance',true);
  },

  async 'owlgred.sync.clearReviewedClassName'(list) {
    // Older clients sent Replace to this method. An explicit replacement
    // field always takes the guarded Replace path, even when malformed.
    const action = Object.hasOwn(list ?? {},'replacement') ? 'replace' : 'clear';
    return writeVerifiedClassName(this.userId,list,action);
  },

  async 'owlgred.sync.replaceReviewedClassName'(list) {
    return writeVerifiedClassName(this.userId,list,'replace');
  },

  async 'owlgred.sync.removeReviewedClassNameType'(list) {
    return writeVerifiedClassName(this.userId,list,'removeType');
  },

  async 'owlgred.sync.changeHorizontalForkDefinition'(list) {
    const {diagramId,projectId,versionId,diagramTypeId,superclassId,members,classes,direct,old,disjoint,complete}=list??{};
    const valid=id=>typeof id==='string' && !!id;
    if (![diagramId,projectId,versionId,diagramTypeId,superclassId].every(valid) || !Array.isArray(members) ||
        !members.every(valid) || !Array.isArray(classes) || !Array.isArray(direct) ||
        typeof disjoint!=='boolean' || typeof complete!=='boolean' || old && !valid(old.fork?.graphic?.elementId))
      return {status:'deferred',reason:'The fork definition request is incomplete'};
    const userId=this.userId||get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
      return {status:'deferred',reason:'The project version does not permit fork edits'};
    const key=old?.fork.graphic.elementId ?? `${diagramId}:${superclassId}`;
    if (pendingForkChanges.has(key)) return {status:'deferred',reason:'Another sync is editing this fork'};
    pendingForkChanges.add(key);
    try {return await changeHorizontalForkDefinition(userId,list);}
    finally {pendingForkChanges.delete(key);}
  },

  async 'owlgred.sync.removeReviewedPropertyGroup'(list) {
    const defer = reason=>({status:'deferred',reason});
    const {diagramId,projectId,versionId,diagramTypeId,field,edits,evidence,prefixes} = list ?? {};
    const valid = value=>typeof value==='string' && value.length>0;
    const validRow = row=>valid(row?.compartmentId) && valid(row.compartmentTypeId);
    if (![diagramId,projectId,versionId,diagramTypeId].every(valid) ||
        !['equivalentProperties','disjointProperties','superProperties'].includes(field) ||
        !prefixes || typeof prefixes!=='object' || !Array.isArray(edits) || !edits.length ||
        !edits.every(edit=>valid(edit?.graphic?.elementId) && validRow(edit.row) &&
          Array.isArray(edit.peers) && edit.peers.length && edit.peers.every(valid) &&
          new Set(edit.peers).size===edit.peers.length) ||
        new Set(edits.map(edit=>edit.row.compartmentId)).size!==edits.length ||
        !Array.isArray(evidence) || !evidence.every(item=>valid(item?.elementId) && validRow(item.row)))
      return defer('The property group snapshot is incomplete');
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
      return defer('The project version does not permit property group edits');
    if (pendingNamedGroupChanges.has(diagramId)) return defer('Another sync is editing a group');
    pendingNamedGroupChanges.add(diagramId);
    try {
      if (edits.length===1) return await removeReviewedPropertyGroup(list);
      return await commitReviewedChange(session=>removeReviewedPropertyGroup(list,session),defer,
        'Removing the reviewed property rows together');
    } finally { pendingNamedGroupChanges.delete(diagramId); }
  },

  async 'owlgred.sync.changeDisjointClassGroup'(list) {
    return runNamedGroupChange(this.userId,list,'DisjointClasses');
  },

  async 'owlgred.sync.changeEquivalentClassGroup'(list) {
    return runNamedGroupChange(this.userId,list,'EquivalentClasses');
  },

  async 'owlgred.sync.changeDifferentIndividualsGroup'(list) {
    return runNamedGroupChange(this.userId,list,'DifferentIndivids');
  },

  async 'owlgred.sync.changeSameIndividualsGroup'(list) {
    return runNamedGroupChange(this.userId,list,'SameAsIndivids');
  },

  async 'owlgred.sync.changeHorizontalForkBranch'(list) {
    const {diagramId,projectId,versionId,diagramTypeId,action,fork,parentLineId,edges,classes,subclassId,rows} = list ?? {};
    const validId = id=>typeof id==='string' && id.length>0;
    if (![diagramId,projectId,versionId,diagramTypeId,fork?.elementId,parentLineId,subclassId].every(validId) ||
        !['add','remove'].includes(action) || !Array.isArray(edges) || !Array.isArray(classes) || !Array.isArray(rows))
      return {status:'deferred',reason:'The fork branch has no complete diagram snapshot'};
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
      return {status:'deferred',reason:'The project version does not permit HorizontalFork edits'};
    if (pendingForkChanges.has(fork.elementId)) return {status:'deferred',reason:'Another sync is editing this HorizontalFork'};
    pendingForkChanges.add(fork.elementId);
    try { return await changeHorizontalForkBranch(userId,list); }
    finally { pendingForkChanges.delete(fork.elementId); }
  },

  async 'owlgred.sync.retirePropertyGraphic'(list) {
    if (![list?.diagramId,list?.projectId,list?.versionId,list?.diagramTypeId]
      .every(id=>typeof id==='string' && id))
      return {status:'deferred',reason:'Property edits require a diagram, project and version'};
    if (list.edit && (list.reviewed!==true ||
        !['reroute','rerouteEndpoint','moveAttribute','attributeRange','inverse','remove','rollbackMigration'].includes(list.edit)))
      return {status:'deferred',reason:'The requested property edit is unsupported'};
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(list.diagramId)))
      return {status:'deferred',reason:'The project version does not permit property edits'};
    return retirePropertyGraphic(userId,list);
  },

  async 'owlgred.sync.writeAxiomAnnotationRow'(list) {
    const {diagramId,projectId,versionId,diagramTypeId,graphic,root,draft,expected,replaceId,anonymousEndpoints} = list ?? {};
    const deferred = reason => ({status:'deferred',reason});
    if (![diagramId,projectId,versionId,diagramTypeId,graphic?.elementId,draft?.compartmentTypeId]
        .every(id=>typeof id==='string' && id) || !Array.isArray(expected) || typeof draft.input!=='string' ||
        typeof draft.value!=='string' || !draft.value || !knownAxiomAnnotation(draft,root))
      return deferred('The configured Annotation fields could not be serialized');
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_member(userId,list)) && !(await is_public_diagram(diagramId)))
      return deferred('The project does not permit Annotation edits');
    if (replaceId !== undefined && (typeof replaceId!=='string' || !replaceId || !anonymousEndpoints ||
        !(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId))))
      return deferred('The project version does not permit replacing the Annotation value');
    const scope = {diagramId,projectId,versionId};
    const diagram = await Diagrams.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
    const owner = await Elements.findOneAsync({_id:graphic.elementId,...scope});
    const matchingFields = ['location','points','targetId','startElement','endElement'];
    if (!diagram || !owner || owner.type!==graphic.type || owner.elementTypeId!==graphic.elementTypeId ||
        owner.targetId || !matchingFields.every(field=>EJSON.equals(owner[field]??null,graphic[field]??null)))
      return deferred('The live Annotation owner changed');
    const type = await ElementTypes.findOneAsync({_id:owner.elementTypeId,diagramTypeId});
    if (type?.name!==graphic.elementTypeName || !annotationRootsByOwner[type?.name]?.includes(root))
      return deferred('The element has no supported Annotation root');
    const definition = await CompartmentTypes.findOneAsync({_id:draft.compartmentTypeId,
      diagramTypeId,elementTypeId:owner.elementTypeId,name:root});
    if (!definition) return deferred('The Annotation compartment definition changed');
    const selector = {...scope,elementId:owner._id,compartmentTypeId:definition._id};
    const existing = await Compartments.find(selector).fetchAsync();
    const snapshot = new Map(expected.map(row=>[row.compartmentId,row]));
    if (snapshot.size!==expected.length || existing.length!==expected.length || existing.some(row=>
        !snapshot.has(row._id) || !axiomAnnotationRowFields.every(field=>
          EJSON.equals(row[field]??null,snapshot.get(row._id)[field]??null))))
      return deferred('Axiom Annotation rows changed on the server');
    if (anonymousEndpoints && (type.name!=='Generalization' ||
        !(await matchesAnonymousSubclassEndpoints(scope,diagramTypeId,owner,anonymousEndpoints))))
      return deferred('An anonymous Generalization endpoint changed on the server');
    const replacement = replaceId && existing.find(row=>row._id===replaceId &&
      knownAxiomAnnotation(row,root) && plainAxiomAnnotationCells(row,root));
    if (replaceId && !replacement) return deferred('The Annotation to update changed on the server');
    const values = {input:draft.input,value:draft.value,valueLC:draft.value.toLowerCase(),subCompartments:draft.subCompartments};
    const reusable = replacement || existing.find(row=>emptyAxiomAnnotation(row,root));
    let id;
    if (reusable) {
      id = reusable._id;
      const exact = {_id:id,...selector};
      for (const field of axiomAnnotationRowFields) exact[field] = {$eq:reusable[field]??null};
      if (await Compartments.updateAsync(exact,{$set:values})!==1)
        return deferred('The Annotation row changed');
    } else {
      const style = definition.styles?.[0];
      const index = Number.isFinite(draft.index) ? draft.index : definition.index;
      id = await Compartments.insertAsync({...selector,...values,diagramTypeId,
        elementTypeId:owner.elementTypeId,index,style:style?.style ?? null,styleId:style?.id ?? null,
        isObjectRepresentation:false});
    }
    const row = await Compartments.findOneAsync({_id:id,...selector});
    if (!row || !Object.keys(values).every(field=>EJSON.equals(row[field],values[field])))
      throw new Meteor.Error('sync-annotation-unverified','The server could not confirm the stored Annotation row');
    return {status:'written',row};
  },

  async 'owlgred.sync.removeAxiomAnnotationRow'(list) {
    const {diagramId,projectId,versionId,diagramTypeId,graphic,row,anonymousEndpoints,review} = list ?? {};
    const deferred = reason => ({status:'deferred',reason});
    if (![diagramId,projectId,versionId,diagramTypeId,graphic?.elementId,row?.compartmentId]
        .every(id=>typeof id==='string' && id))
      return deferred('Missing diagram or Annotation row identity');
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
      return deferred('The project version does not permit Annotation edits');
    const scope = {diagramId,projectId,versionId};
    const diagram = await Diagrams.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
    const owner = await Elements.findOneAsync({_id:graphic.elementId,...scope});
    if (!diagram || !owner || owner.type!==graphic.type || owner.elementTypeId!==graphic.elementTypeId ||
        owner.targetId || !propertyGraphicFields.every(field=>EJSON.equals(owner[field]??null,graphic[field]??null)))
      return deferred('The live Annotation owner changed');
    const type = await ElementTypes.findOneAsync({_id:owner.elementTypeId,diagramTypeId});
    if (!type || type.name!==graphic.elementTypeName)
      return deferred('The element has no supported Annotation owner type');
    if (review) return removeVerifiedAnnotation(scope,diagramTypeId,owner,type,row,review);
    if (!annotationRootsByOwner[type.name]?.includes(row.name))
      return deferred('The element has no supported Annotation root');
    const definition = await CompartmentTypes.findOneAsync({_id:row.compartmentTypeId,
      diagramTypeId,elementTypeId:owner.elementTypeId,name:row.name});
    if (!definition || !knownAxiomAnnotation(row,row.name) ||
        (await Elements.find({$or:[{startElement:owner._id},{endElement:owner._id}]}).fetchAsync())
          .length && owner.type==='Line')
      return deferred('The Annotation root or its dependencies changed');
    if (anonymousEndpoints && !plainAxiomAnnotationCells(row,row.name))
      return deferred('The Annotation has additional compartment data');
    if (anonymousEndpoints && (type.name!=='Generalization' ||
        !(await matchesAnonymousSubclassEndpoints(scope,diagramTypeId,owner,anonymousEndpoints))))
      return deferred('An anonymous Generalization endpoint changed on the server');
    const selector = {_id:row.compartmentId,...scope,elementId:owner._id,
      compartmentTypeId:definition._id};
    for (const field of ['input','value','subCompartments','index','style','styleId'])
      selector[field] = {$eq:row[field]??null};
    return await Compartments.removeAsync(selector)===1
      ? {status:'removed'} : deferred('The Annotation row changed');
  },

  async 'owlgred.sync.updateOntologyAnnotation'(list) {
    const {diagramId, projectId, versionId, graphic, rows, action, value} = list ?? {};
    const deferred = reason => ({status:'deferred',reason});
    const validId = id => typeof id==='string' && !!id;
    if (![diagramId,projectId,versionId,graphic?.elementId,graphic?.elementTypeId].every(validId) ||
        !['update','remove'].includes(action) || !Array.isArray(rows) ||
        rows.some(row=>!validId(row?.compartmentId) || !validId(row?.compartmentTypeId)) ||
        (action==='update' && (typeof value!=='string' || !value.trim())))
      return deferred('Incomplete ontology Annotation edit request');

    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,list)) && !(await is_public_diagram(diagramId)))
      return deferred('The project version does not permit Annotation edits');
    const scope = {diagramId,projectId,versionId};
    const id = graphic.elementId;
    const diagram = await Diagrams.findOneAsync({_id:diagramId,projectId,versionId});
    const type = diagram && await ElementTypes.findOneAsync({_id:graphic.elementTypeId,
      diagramTypeId:diagram.diagramTypeId,name:'Annotation'});
    if (!type) return deferred('The live element type is not an Annotation');

    const [live,current,neighbors,files,sections,ownedType,definitions] = await Promise.all([
      Elements.findOneAsync({_id:id,...scope,elementTypeId:type._id,type:'Box'}),
      Compartments.find({elementId:id}).fetchAsync(),
      Elements.find({$or:[{startElement:id},{endElement:id}]}).fetchAsync(),
      DiagramFiles.findOneAsync({elementId:id}), ElementsSections.findOneAsync({elementId:id}),
      ElementTypes.findOneAsync({elementId:id}),
      CompartmentTypes.find({elementTypeId:type._id}).fetchAsync()
    ]);
    if (!live || live.targetId || live.startElement || live.endElement || neighbors.length || files || sections || ownedType)
      return deferred('The ontology Annotation gained a dependency or disappeared');

    const fields = new Map(definitions.map(definition=>[definition._id,definition.name]));
    const byId = new Map(rows.map(row=>[row.compartmentId,row]));
    const allowed = ['AnnotationType','Value','Language','Property'];
    const expectedFields = ['input','value','subCompartments','index','style','styleId'];
    if (byId.size!==rows.length || current.length!==rows.length || current.some(row=>{
      const expected = byId.get(row._id);
      const name = fields.get(row.compartmentTypeId);
      return !expected || !allowed.includes(name) || row.subCompartments!=null ||
        (name==='Property' && (row.input || row.value)) ||
        row.diagramId!==diagramId || row.projectId!==projectId || row.versionId!==versionId ||
        expected.compartmentTypeId!==row.compartmentTypeId || expected.name!==name ||
        !expectedFields.every(field=>EJSON.equals(expected[field]??null,row[field]??null));
    })) return deferred('Ontology Annotation compartments changed or contain an explicit target');

    const names = current.map(row=>fields.get(row.compartmentTypeId));
    if (new Set(names).size!==names.length || !names.includes('AnnotationType') || !names.includes('Value'))
      return deferred('Ontology Annotation fields are missing or ambiguous');
    const valueRow = current.find(row=>fields.get(row.compartmentTypeId)==='Value');
    if (action==='update') {
      const typeInput = String(current.find(row=>fields.get(row.compartmentTypeId)==='AnnotationType').input ?? '').toLowerCase();
      if (!['versioniri','versioninfo','owl:versioniri','owl:versioninfo',
        'http://www.w3.org/2002/07/owl#versioniri','http://www.w3.org/2002/07/owl#versioninfo',
        '<http://www.w3.org/2002/07/owl#versioniri>','<http://www.w3.org/2002/07/owl#versioninfo>'].includes(typeInput))
        return deferred('This Annotation is not a version field');
      const selector = {_id:valueRow._id,...scope,elementId:id,compartmentTypeId:valueRow.compartmentTypeId,
        input:{$eq:valueRow.input??null},value:{$eq:valueRow.value??null}};
      const count = await Compartments.updateAsync(selector,{$set:{input:value,value:'Value: "'+value+'"'}});
      return count===1 ? {status:'updated'} : deferred('The version field changed before writing');
    }
    const exactFields = ['location','style','styleId','data','targetId','layoutSettings','startElement','endElement'];
    const selector = {_id:id,...scope,elementTypeId:type._id,type:'Box'};
    for (const field of exactFields) selector[field] = {$eq:graphic[field]??null};
    if (await Elements.removeAsync(selector)!==1) return deferred('The ontology Annotation changed before removal');
    await DiagramLogs.insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
      actionData:{elementNames:['Annotation']}});
    if (await Elements.findOneAsync({_id:id}) || await Compartments.findOneAsync({elementId:id}))
      throw new Meteor.Error('sync-annotation-delete-failed','Ontology Annotation removal could not be verified');
    return {status:'removed'};
  },

  async 'owlgred.sync.deleteReviewedBox'(list) {
    if (![list?.diagramId, list?.projectId, list?.versionId].every(id => typeof id === 'string' && id))
      return {status: 'deferred', reason: 'A diagram, project and version are required for sync deletion'};

    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId, list)) && !(await is_public_diagram(list.diagramId)))
      return {status: 'deferred', reason: 'The project version does not permit deletion'};

    if (list.syncBoxDeletion?.reviewedBox===true) {
      const unit = list.syncBoxDeletion;
      const defer = reason=>({status:'deferred',reason});
      if (!Array.isArray(unit.links) || unit.independentLineIds?.length || unit.classNameReplacements?.length)
        return defer('The reviewed box has unverified dependencies');
      return commitReviewedChange(session=>deleteReviewedSyncBox(userId,list,session),defer,
        'Removing the reviewed box and its dependencies');
    }
    if (list.syncBoxDeletion?.reviewedPropertyBox===true) {
      const unit = list.syncBoxDeletion;
      const defer = reason=>({status:'deferred',reason});
      if (!['objectProperties','dataProperties'].includes(unit.bucket) || !Array.isArray(unit.links) ||
          unit.links.some(link=>link?.graphic?.elementTypeName!=='linePropertyClass' || link.rows?.length!==0) ||
          unit.independentLineIds?.length || unit.classNameReplacements?.length)
        return defer('The reviewed property box has unverified dependencies');
      return commitReviewedChange(session=>deleteReviewedSyncBox(userId,list,session),defer,
        'Removing the reviewed property box and its compartments');
    }
    return deleteReviewedSyncBox(userId, list);
  }
});

// The normal Delete command can cascade to all attached elements. Sync has
// a reviewed closure of exact IDs and must refuse any additional dependency.
async function deleteReviewedSyncBox(userId, list, session) {
  const {diagramId, projectId, versionId, elements, elementNames, syncBoxDeletion: unit} = list;
  const deferred = reason => ({status: 'deferred', reason});
  const elementStore = reviewCollection(Elements,!!session,session);
  const compartmentStore = reviewCollection(Compartments,!!session,session);
  const diagramStore = reviewCollection(Diagrams,!!session,session);
  const fieldStore = reviewCollection(CompartmentTypes,!!session,session);
  const typeStore = reviewCollection(ElementTypes,!!session,session);
  const fileStore = reviewCollection(DiagramFiles,!!session,session);
  const sectionStore = reviewCollection(ElementsSections,!!session,session);
  const logStore = reviewCollection(DiagramLogs,!!session,session);
  const {box, links, namespaces, context, iri, prefixes,
    classNameReplacements = [], independentLineIds = []} = unit ?? {};
  const validId = id => typeof id === 'string' && Boolean(id);
  const validSnapshot = snapshot => validId(snapshot?.graphic?.elementId) &&
    validId(snapshot.graphic.elementTypeId) && Array.isArray(snapshot.rows) &&
    snapshot.rows.every(row => validId(row?.compartmentId) && validId(row.compartmentTypeId));
  if (![diagramId, projectId, versionId, context?.diagramTypeId, iri].every(validId) ||
      context.diagramId !== diagramId || context.projectId !== projectId || context.versionId !== versionId ||
      !validSnapshot(box) || DELETABLE_BOX_TYPES[unit.bucket] !== box.graphic.elementTypeName ||
      !Array.isArray(links) || !links.every(link => validSnapshot(link) && validSnapshot(link.peer) &&
        (['Generalization', 'InstanceOf'].includes(link.graphic.elementTypeName) ||
          unit.reviewedBox===true && box.graphic.elementTypeName==='Class' &&
            link.graphic.elementTypeName==='Association' ||
          ['ObjectProperty','DataProperty'].includes(box.graphic.elementTypeName) &&
          ['linePropertyClass','GeneralizationProperty'].includes(link.graphic.elementTypeName))) ||
      !Array.isArray(namespaces) || !namespaces.every(validSnapshot) ||
      !Array.isArray(independentLineIds) || !independentLineIds.every(validId) ||
      !Array.isArray(classNameReplacements) || !classNameReplacements.every(replacement =>
        [replacement?.elementId, replacement?.compartmentId, replacement?.compartmentTypeId,
          replacement?.input].every(validId)) ||
      !prefixes || typeof prefixes !== 'object' || Array.isArray(prefixes))
    return deferred('Incomplete sync box deletion evidence');

  const snapshots = [...links, box];
  const ids = snapshots.map(item => item.graphic.elementId);
  const names = snapshots.map(item => item.graphic.elementTypeName);
  if (!EJSON.equals(ids, elements) || !EJSON.equals(names, elementNames) ||
      ids.length !== new Set(ids).size) return deferred('The requested IDs differ from the reviewed deletion unit');

  const scope = {diagramId, projectId, versionId};
  const diagram = await diagramStore.findOneAsync({_id: diagramId, projectId, versionId});
  if (diagram?.diagramTypeId !== context.diagramTypeId)
    return deferred('The diagram version or type changed');
  const types = await typeStore.find({diagramTypeId:context.diagramTypeId}).fetchAsync();
  const compartmentTypes = await fieldStore.find({diagramTypeId:context.diagramTypeId}).fetchAsync();
  const typeNames = new Map(types.map(type => [type._id, type.name]));
  const rowNames = new Map(compartmentTypes.map(type => [type._id, type.name]));
  const rowOwners = new Map(compartmentTypes.map(type=>[type._id,type.elementTypeId]));
  const stale = message=>new Meteor.Error('sync-reviewed-box-changed',message);
  const elementId = box.graphic.elementId;
  const expectedLinks = links.map(link => link.graphic.elementId);
  const graphicFields = ['style', 'styleId', 'data', 'targetId', 'layoutSettings', 'startElement', 'endElement',
    'location', 'points'];
  const neighbors = id => elementStore.find({$or: [{startElement: id}, {endElement: id}, {targetId:id}]}).fetchAsync();
  const read = async snapshot => {
    const {graphic, rows} = snapshot;
    const id = graphic.elementId;
    const current = await elementStore.findOneAsync({_id:id,...scope});
    const currentRows = await compartmentStore.find({elementId:id}).fetchAsync();
    if (!current || current.targetId || current.type !== graphic.type || current.elementTypeId !== graphic.elementTypeId ||
        typeNames.get(current.elementTypeId) !== graphic.elementTypeName ||
        !graphicFields.every(field => EJSON.equals(current[field] ?? null, graphic[field] ?? null)) ||
        rows.length !== currentRows.length) return false;
    const indexed = new Map(currentRows.map(row => [row._id, row]));
    return rows.every(row => {
      const live = indexed.get(row.compartmentId);
      return live && live.diagramId === diagramId && live.projectId === projectId &&
        live.versionId === versionId && live.compartmentTypeId === row.compartmentTypeId &&
        rowNames.get(live.compartmentTypeId) === row.name &&
        (!session || rowOwners.get(live.compartmentTypeId) === graphic.elementTypeId) &&
        ['index', 'input', 'value', 'style', 'styleId', 'subCompartments'].every(field =>
          EJSON.equals(live[field] ?? null, row[field] ?? null));
    });
  };

  const readBoxClosure = async expected => {
    const touching = await neighbors(elementId);
    const files = await fileStore.findOneAsync({elementId});
    const sections = await sectionStore.findOneAsync({elementId});
    const typesOwned = await typeStore.findOneAsync({elementId});
    return !files && !sections && !typesOwned &&
      EJSON.equals(touching.map(line => line._id).sort(), [...expected].sort());
  };

  const protectedNames = [boxDeletionTextMatcher(iri,prefixes,box.graphic.elementTypeName)];
  for (const link of links) {
    if (link.graphic.elementTypeName!=='Association') continue;
    const names = link.rows.filter(row=>row.name==='Name');
    const property = names.length===1 && propertyNameIri(propertyGraphicInput(names[0]),prefixes);
    if (!property || property!==link.relationship?.iri || link.peer.graphic.elementTypeName!=='Class' ||
        names[0].subCompartments && !simplePropertyCell(names[0].subCompartments) ||
        link.rows.some(row=>row.name!=='Name' &&
          ![row.input,row.value,row.subCompartments].every(simplePropertyCell)))
      return deferred('The Association name or its other role could not be verified');
    protectedNames.push(boxDeletionTextMatcher(property,prefixes,'ObjectProperty'));
  }
  const verifyReferences = async () => {
    const diagramElements = await elementStore.find({diagramId}).fetchAsync();
    const rows = await compartmentStore.find({diagramId}).fetchAsync();
    const current = new Map(diagramElements.map(graphic => [graphic._id, {
      type: graphic.type, elementTypeName: typeNames.get(graphic.elementTypeId)
    }]));
    const namespaceIds = [...current].filter(([, graphic]) => graphic.elementTypeName === 'Namespaces')
      .map(([id]) => id).sort();
    if (!EJSON.equals(namespaceIds, namespaces.map(item => item.graphic.elementId).sort())) return false;
    if (independentLineIds.some(id => current.has(id))) return false;
    if (classNameReplacements.length) {
      const rowsById = new Map(rows.map(row => [row._id, row]));
      if (!classNameReplacements.every(replacement => {
        const live = rowsById.get(replacement.compartmentId);
        return live && live.elementId === replacement.elementId && live.projectId === projectId &&
          live.versionId === versionId && current.get(live.elementId)?.elementTypeName === 'Object' &&
          live.compartmentTypeId === replacement.compartmentTypeId &&
          rowNames.get(live.compartmentTypeId) === 'ClassName' &&
          live.input === replacement.input && live.value === ': ' + replacement.input;
      })) return false;
    }
    const deleted = new Set(ids);
    return !rows.some(row => !deleted.has(row.elementId) && protectedNames.some(matchesReference=>
      matchesReference(current.get(row.elementId), {...row, name: rowNames.get(row.compartmentTypeId)})));
  };

  if (!(await readBoxClosure(expectedLinks)) || !(await verifyReferences()))
    return deferred('A dependency is still present or unconfirmed, or the box or its namespaces changed');
  for (const snapshot of [...snapshots, ...namespaces, ...links.map(link => link.peer)]) {
    if (!(await read(snapshot))) return deferred('A box, endpoint, line or compartment changed since the diagram snapshot');
  }
  for (const line of links) {
    const endpoints = [line.graphic.startElement, line.graphic.endElement];
    const peerId = line.peer.graphic.elementId;
    const type = line.graphic.elementTypeName;
    if (unit.reviewedBox && ['Generalization','InstanceOf'].includes(type)) {
      const endpointTypes = endpoints.map(id=>id===elementId?box.graphic.elementTypeName:line.peer.graphic.elementTypeName);
      const expectedTypes = type==='InstanceOf'?['Object','Class']:['Class','Class'];
      const plain = line.rows.every(row=>
        row.name==='Annotation' && (emptyAxiomAnnotation(row,'Annotation') || line.allowAnnotationRemoval===true &&
          knownAxiomAnnotation(row,'Annotation') && plainAxiomAnnotationCells(row,'Annotation')) ||
        type==='InstanceOf' && row.name==='Label' && row.subCompartments==null &&
          [row.input,row.value].every(value=>['','<<instanceOf>>'].includes(value ?? '')) ||
        [row.input,row.value,row.subCompartments].every(simplePropertyCell));
      if (!EJSON.equals(endpointTypes,expectedTypes) || !plain)
        return deferred('A Class relationship has unsupported endpoints or content');
    }
    if (['linePropertyClass','GeneralizationProperty'].includes(type)) {
      const propertyType = box.graphic.elementTypeName;
      const ends = endpoints.map(id => id===elementId ? propertyType : line.peer.graphic.elementTypeName);
      const valid = line.graphic.elementTypeName==='GeneralizationProperty'
        ? ends.every(name=>name===propertyType) ||
          propertyType==='ObjectProperty' && ends.includes('Association') &&
          line.peer.rows.filter(row=>row.name==='Name').length===1 &&
          !line.peer.rows.some(row=>row.name==='NameInv' && !simplePropertyCell(row.input ?? row.value))
        : ends[0]==='Class' && ends[1]===propertyType ||
          ends[0]===propertyType && ends[1]===(propertyType==='ObjectProperty'?'Class':'DataType');
      const annotationOnly = line.allowAnnotationRemoval === true &&
        line.graphic.elementTypeName==='GeneralizationProperty' &&
        ends.every(name=>name==='ObjectProperty') &&
        line.rows.every(row=>row.name==='Annotation' && knownAxiomAnnotation(row,'Annotation'));
      if (!valid || (line.rows.length && !annotationOnly))
        return deferred('A property connector has unsupported endpoints or content');
    }
    if (!endpoints.includes(elementId) || !endpoints.includes(peerId) ||
        !endpoints.every(id => id === elementId || id === peerId) ||
        (await neighbors(line.graphic.elementId)).length ||
        await fileStore.findOneAsync({elementId: line.graphic.elementId}) ||
        await sectionStore.findOneAsync({elementId: line.graphic.elementId}) ||
        await typeStore.findOneAsync({elementId: line.graphic.elementId}))
      return deferred('An incident line has an unreviewed endpoint or dependent record');
  }

  const removed = [];
  for (const snapshot of snapshots) {
    const id = snapshot.graphic.elementId;
    // Recheck just before each exact removal. Only the approved records
    // reach the standard logging and elementStore.after.remove hooks.
    if (!(await read(snapshot)) || (id !== elementId && (await neighbors(id)).length)) {
      if (!removed.length) return deferred('An approved deletion record became stale');
      if (session) throw stale('A dependency changed during the reviewed deletion');
      throw new Meteor.Error('sync-box-stale', 'A dependency changed after line removal. Read the current diagram before retrying.');
    }
    let namespacesMatch = true;
    if (id===elementId) for (const snapshot of namespaces) namespacesMatch &&= await read(snapshot);
    if (id === elementId && (!(await readBoxClosure([])) || !(await verifyReferences()) || !namespacesMatch)) {
      if (!removed.length) return deferred('The box gained an unreviewed dependency');
      if (session) throw stale('The box gained a dependency during reviewed deletion');
      throw new Meteor.Error('sync-box-stale', 'The box gained a dependency after line removal. Read the current diagram before retrying.');
    }
    const graphic = snapshot.graphic;
    const expectedGraphic = Object.fromEntries(graphicFields.map(field => [field, {$eq: graphic[field] ?? null}]));
    if (session) for (const row of snapshot.rows) {
      const filter = {_id:row.compartmentId,...scope,elementId:id,compartmentTypeId:row.compartmentTypeId,
        ...Object.fromEntries(axiomAnnotationRowFields.map(field=>[field,{$eq:row[field]??null}]))};
      if (await compartmentStore.removeAsync(filter)!==1)
        throw stale('A row of the reviewed box or line changed');
    }
    const count = await elementStore.removeAsync({
      _id: id, ...scope, elementTypeId: graphic.elementTypeId, type: graphic.type, ...expectedGraphic
    });
    if (count === 1) {
      await logStore.insertAsync({
        authorId: userId, ...scope, createdAt: new Date(), action: 'deleted',
        actionData: {elementNames: [graphic.elementTypeName]}
      });
    }
    if (count !== 1 || await elementStore.findOneAsync({_id: id}) || await compartmentStore.findOneAsync({elementId: id})) {
      if (session) throw stale('The reviewed box or a connector changed');
      throw new Meteor.Error('sync-box-delete-failed', 'An exact sync deletion could not be verified. Read the current diagram before retrying.');
    }
    removed.push(id);
  }
  return {status: 'removed', elementIds: removed};
}
