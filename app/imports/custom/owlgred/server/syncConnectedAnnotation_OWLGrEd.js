import { createHash } from 'crypto';
import { Meteor } from 'meteor/meteor';
import { EJSON } from 'meteor/ejson';
import { MongoInternals } from 'meteor/mongo';
import { Random } from 'meteor/random';
import { is_project_version_admin } from '../../../libs/platform/user_rights.js';
import { is_public_diagram, get_unknown_public_user_name } from '../../../platform/server/_helpers.js';
import { Compartments, CompartmentTypes, DiagramFiles, DiagramLogs, Diagrams, Elements,
  ElementsSections, ElementTypes } from '../../../db/platform/collections';

const fields = ['AnnotationType','Value','Language','Property'];
const graphicFields = ['location','points','style','styleId','data','targetId','layoutSettings','startElement','endElement'];
const rowFields = ['input','value','subCompartments','index','style','styleId'];
const validId = value => typeof value==='string' && value.length>0;
const same = (left,right,keys) => keys.every(key=>EJSON.equals(left[key]??null,right[key]??null));
const equalFields = (value,keys) => Object.fromEntries(keys.map(key=>[key,{$eq:value[key]??null}]));
const incidentFilter = id => ({$or:[{startElement:id},{endElement:id},{targetId:id}]});
const one = (collection,filter,session) => session ? collection.rawCollection().findOne(filter,{session}) :
  collection.findOneAsync(filter);
const all = (collection,filter,session) => session ? collection.rawCollection().find(filter,{session}).toArray() :
  collection.find(filter).fetchAsync();
const neighbors = (id,session) => all(Elements,incidentFilter(id),session);
const deferred = reason => ({status:'deferred',reason});
const input = row => row?.input ?? row?.value;
const validBox = location => location && ['x','y','width','height'].every(key=>Number.isFinite(location[key])) &&
  location.width>0 && location.height>0;
const supportedTypes = new Set(['Class','Object']);

async function scopedAnnotationTarget(request, scope, session) {
  const {target,diagramTypeId} = request;
  if (!supportedTypes.has(target?.graphic?.elementTypeName)) return null;
  const {graphic,name} = target;
  if (!validId(graphic?.elementId) || !validId(name?.compartmentId) || name.name!=='Name') return null;
  const live = await one(Elements,{_id:graphic.elementId,...scope,type:'Box',
    elementTypeId:graphic.elementTypeId},session);
  if (!live || !same(live,graphic,['location'])) return null;
  const definition = await one(ElementTypes,{_id:live.elementTypeId,diagramTypeId,name:graphic.elementTypeName},session);
  const nameType = await one(CompartmentTypes,{_id:name.compartmentTypeId,
    elementTypeId:live.elementTypeId,diagramTypeId,name:'Name'},session);
  if (!definition || !nameType) return null;
  const names = await all(Compartments,{elementId:live._id,compartmentTypeId:nameType._id},session);
  if (names.length!==1 || names[0]._id!==name.compartmentId ||
      !same(names[0],scope,['diagramId','projectId','versionId']) || !same(names[0],name,rowFields)) return null;
  return live;
}

async function attached(id,session) {
  const selector = {elementId:id};
  return (await one(DiagramFiles,selector,session)) ||
    (await one(ElementsSections,selector,session)) ||
    (await one(ElementTypes,selector,session));
}

function makeRow(scope, diagramTypeId, element, type, raw, display) {
  const style = type.styles?.[0];
  return {...scope,diagramTypeId,elementId:element._id,elementTypeId:element.elementTypeId,
    compartmentTypeId:type._id,type:type.type || 'text',index:type.index ?? 0,
    style:style?.style ?? null,styleId:style?.id ?? null,
    isObjectRepresentation:false,input:raw,value:display,valueLC:display.toLowerCase()};
}

function styleOf(type) {
  return type.styles?.find(style=>style.name==='Default') ?? type.styles?.[0];
}
function previousLinePoints(from,to) {
  const ax=from.x+from.width/2, ay=from.y+from.height/2;
  const bx=to.x+to.width/2, by=to.y+to.height/2;
  if (Math.abs(bx-ax)>=Math.abs(by-ay))
    return [bx>=ax?from.x+from.width:from.x,ay,bx>=ax?to.x:to.x+to.width,by];
  return [ax,by>=ay?from.y+from.height:from.y,bx,by>=ay?to.y:to.y+to.height];
}

function matchesOrigin(bounds, saved) {
  return validBox(bounds) && validBox(saved) && Math.abs(bounds.x-saved.x)<=1 && Math.abs(bounds.y-saved.y)<=1;
}

function pointOnBox(x,y,box) {
  const right=box.x+box.width, bottom=box.y+box.height;
  const close=(a,b)=>Math.abs(a-b)<=1;
  return (close(x,box.x) || close(x,right)) && y>=box.y-1 && y<=bottom+1 ||
    (close(y,box.y) || close(y,bottom)) && x>=box.x-1 && x<=right+1;
}

function validPlacement(placement,target) {
  const {location,points}=placement ?? {};
  if (!validBox(location) || !Array.isArray(points) || points.length<4 || points.length%2 ||
      !points.every(Number.isFinite) || !pointOnBox(points[0],points[1],location) ||
      !pointOnBox(points.at(-2),points.at(-1),target)) return false;
  let direction;
  for (let i=2; i<points.length; i+=2) {
    const sameX=points[i-2]===points[i], sameY=points[i-1]===points[i+1];
    if (sameX===sameY || direction===sameX) return false;
    direction=sameX;
  }
  return true;
}

function originalNotePlacement(location,target) {
  return location.width===150 && location.height===150 &&
    [location.x-target.x-target.width-35,location.y-target.y].every(offset=>
      offset>=0 && Math.abs(offset/175-Math.round(offset/175))<0.00001);
}

function isLegacyRoute(box,edge) {
  const {points} = edge;
  return /^owlgred-annotation-[a-f0-9]{64}(?:-\d+)?$/.test(box._id) &&
    edge._id===box._id.replace('owlgred-annotation-','owlgred-connector-') &&
    edge.startElement===box._id && edge.style?.lineType==='Orthogonal' &&
    Array.isArray(points) && points.length===4 && points.every(Number.isFinite) && points[0]!==points[2] && points[1]!==points[3];
}

async function findAnnotationPair(scope, types, rootNames, target, request) {
  for (const edge of await neighbors(target._id)) {
    if (edge.elementTypeId!==types.Connector._id || !same(edge,scope,['diagramId','projectId','versionId']))
      continue;
    const id = edge.startElement===target._id ? edge.endElement : edge.startElement;
    const box = await Elements.findOneAsync({_id:id,...scope,elementTypeId:types.Annotation._id,type:'Box'});
    if (!box) continue;
    const rows = await Compartments.find({elementId:id}).fetchAsync();
    const read = name=>input(rows.find(row=>rootNames.get(row.compartmentTypeId)===name));
    if (!read('Property') && request.names.includes(read('AnnotationType')) &&
        read('Value')===request.annotation.input &&
        String(read('Language') ?? '').trim().toLowerCase().replace(/^@/,'')===request.annotation.language)
      return {box,edge};
  }
  return null;
}

async function addAnnotation(scope, request, types, definitions, target) {
  const {annotation,placement,targetBounds,diagramTypeId,propertyIri,identity} = request;
  if (!matchesOrigin(targetBounds,target.location) || !validPlacement(placement,targetBounds) ||
      !validId(propertyIri) || !validId(identity) || !Array.isArray(request.names) ||
      !request.names.every(validId) || !request.names.includes(annotation.name))
    return deferred('The graphical Annotation placement or property could not be verified');
  const boxStyle=styleOf(types.Annotation), lineStyle=styleOf(types.Connector);
  if (!boxStyle || !lineStyle) return deferred('The diagram has no default Annotation or Connector style');
  const rootNames = new Map([...definitions].map(([name,type])=>[type._id,name]));
  const existing = await findAnnotationPair(scope,types,rootNames,target,request);
  if (existing) return {status:'preserved',elementId:existing.box._id,connectorId:existing.edge._id};
  const key = createHash('sha256').update(JSON.stringify([scope.diagramId,target._id,propertyIri,
    identity])).digest('hex');
  // An existing sync-created box can later be edited to a different
  // value. Its original deterministic ID stays reserved by that box.
  let suffix = 0;
  let boxId;
  while (true) {
    boxId = 'owlgred-annotation-'+key+(suffix ? '-'+suffix : '');
    if (!await Elements.findOneAsync({_id:boxId})) break;
    const match = await findAnnotationPair(scope,types,rootNames,target,request);
    if (match) return {status:'preserved',elementId:match.box._id,connectorId:match.edge._id};
    const edges = await neighbors(boxId);
    if (edges.length!==1 || edges[0].endElement!==target._id || edges[0].elementTypeId!==types.Connector._id)
      return deferred('A connected Annotation with this identity has unresolved dependencies');
    suffix++;
  }
  const {location,points} = placement;
  const box = {_id:boxId,...scope,diagramTypeId,elementTypeId:types.Annotation._id,
    type:'Box',location,style:boxStyle,styleId:boxStyle.id};
  const line = {_id:boxId.replace('owlgred-annotation-','owlgred-connector-'),
    ...scope,diagramTypeId,elementTypeId:types.Connector._id,
    type:'Line',startElement:box._id,endElement:target._id,points,
    style:{startShapeStyle:lineStyle.startShapeStyle,endShapeStyle:lineStyle.endShapeStyle,
      elementStyle:lineStyle.elementStyle,lineType:types.Connector.lineType ?? 'Orthogonal'},
    styleId:lineStyle.id,layoutSettings:lineStyle.layoutSettings ?? {}};
  let inserted = false;
  try {
    await Elements.insertAsync(box);
    inserted = true;
    const rows = [
      ['AnnotationType',annotation.name,'<<'+annotation.name+'>>'],
      ['Value',annotation.input,annotation.display],
      ...(annotation.language ? [['Language',annotation.language,'Language: '+annotation.language]] : [])
    ];
    for (const [name,raw,display] of rows)
      await Compartments.insertAsync(makeRow(scope,diagramTypeId,box,definitions.get(name),raw,display));
    await Elements.insertAsync(line);
    return {status:'added',elementId:box._id,connectorId:line._id,location};
  } catch (error) {
    if (!inserted && await Elements.findOneAsync({_id:box._id,...scope})) {
      const match = await findAnnotationPair(scope,types,rootNames,target,request);
      return match ? {status:'preserved',elementId:match.box._id,connectorId:match.edge._id} :
        deferred('The same Annotation is being added by another sync');
    }
    if (inserted) {
      const edges = await neighbors(box._id);
      if (edges.every(edge=>edge._id===line._id) && !await attached(box._id) && !await attached(line._id))
        await Elements.removeAsync({_id:box._id,...scope,elementTypeId:box.elementTypeId});
    }
    throw new Meteor.Error('sync-connected-annotation-add',error.message || 'The connected Annotation could not be created');
  }
}

async function readAnnotationPair(scope, types, definitions, request, target, session) {
  const {box,connector,rows} = request.existing ?? {};
  if (!validId(box?.elementId) || !validId(connector?.elementId) || !Array.isArray(rows)) return null;
  const reads = [
    ()=>one(Elements,{_id:box.elementId,...scope,type:'Box',elementTypeId:types.Annotation._id},session),
    ()=>one(Elements,{_id:connector.elementId,...scope,type:'Line',elementTypeId:types.Connector._id},session),
    ()=>all(Compartments,{elementId:box.elementId},session), ()=>neighbors(box.elementId,session),
    ()=>neighbors(connector.elementId,session), ()=>all(Compartments,{elementId:connector.elementId},session)
  ];
  // The driver does not support parallel commands in a transaction.
  const results = [];
  if (session) for (const read of reads) results.push(await read());
  const [live,edge,stored,edges,extra,edgeRows] = session ? results : await Promise.all(reads.map(read=>read()));
  if (!live || !edge || live.targetId || edge.targetId || !same(live,box,graphicFields) ||
      !same(edge,connector,graphicFields) || edges.length!==1 || edges[0]._id!==edge._id ||
      extra.length || edgeRows.length ||
      ![edge.startElement,edge.endElement].includes(target._id) ||
      ![edge.startElement,edge.endElement].includes(live._id)) return null;
  const names = new Map([...definitions].map(([name,type])=>[type._id,name]));
  const snapshots = new Map(rows.map(row=>[row.compartmentId,row]));
  const values = new Map();
  if (stored.length!==rows.length || snapshots.size!==rows.length) return null;
  for (const row of stored) {
    const name=names.get(row.compartmentTypeId), old=snapshots.get(row._id);
    if (!name || values.has(name) || !old || old.name!==name || old.compartmentTypeId!==row.compartmentTypeId ||
        row.subCompartments!=null || !same(row,scope,['diagramId','projectId','versionId']) ||
        !same(row,old,rowFields) || (name==='Property' && input(row))) return null;
    values.set(name,row);
  }
  if (!values.has('AnnotationType') || !values.has('Value')) return null;
  return {live,edge,values};
}

async function updateAnnotation(scope, diagramTypeId, pair, definitions, annotation) {
  const {live,edge,values} = pair;
  const edits = [
    ['Value',annotation.input,annotation.display],
    ['Language',annotation.language,annotation.language?'Language: '+annotation.language:'']
  ];
  const changed = [];
  try {
    for (const [name,raw,display] of edits) {
      const before = values.get(name);
      if (!before) {
        if (raw) {
          const row = makeRow(scope,diagramTypeId,live,definitions.get(name),raw,display);
          const id = await Compartments.insertAsync(row);
          changed.push({selector:{_id:id,...scope,...equalFields(row,['input','value'])}});
        }
        continue;
      }
      if (before.input===raw && before.value===display) continue;
      const after = {input:raw,value:display,valueLC:display.toLowerCase()};
      const selector = {_id:before._id,...scope,elementId:live._id,compartmentTypeId:before.compartmentTypeId};
      if (await Compartments.updateAsync({...selector,...equalFields(before,rowFields)},{$set:after})!==1)
        throw new Error('The Annotation Value or Language changed during the write');
      changed.push({before,selector:{...selector,...equalFields(after,['input','value'])}});
    }
  } catch (error) {
    for (const {before,selector} of changed.reverse()) {
      if (before) {
        const {input,value,valueLC} = before;
        const update = {$set:{input,value},...(valueLC==null ? {$unset:{valueLC:''}} : {})};
        if (valueLC!=null) update.$set.valueLC=valueLC;
        if (await Compartments.updateAsync(selector,update)!==1)
          throw new Meteor.Error('sync-connected-annotation-stale','A concurrent edit prevented restoring this Annotation');
      } else if (await Compartments.removeAsync(selector)!==1) {
        throw new Meteor.Error('sync-connected-annotation-stale','A concurrent edit prevented restoring this Annotation');
      }
    }
    return deferred(error.message);
  }
  return {status:'updated',elementId:live._id,connectorId:edge._id};
}

async function repairAnnotationRoute(scope,pair,request,target) {
  const {live,edge}=pair;
  if (!isLegacyRoute(live,edge) || !matchesOrigin(request.targetBounds,target.location))
    return deferred('The synced Annotation Connector no longer has the malformed route');
  const canRelocate = validBox(live.location) && originalNotePlacement(live.location,target.location) &&
    EJSON.equals(edge.points,previousLinePoints(live.location,target.location)) &&
    validPlacement(request.placement,request.targetBounds) && !await attached(live._id) && !await attached(edge._id);
  const placement = canRelocate ? request.placement : request.currentRoute;
  if ((!canRelocate && !matchesOrigin(placement?.location,live.location)) ||
      !validPlacement(placement,request.targetBounds))
    return deferred('No valid replacement route for the Annotation Connector');
  const lineSelector = {_id:edge._id,...scope,elementTypeId:edge.elementTypeId,
    ...equalFields(edge,graphicFields)};
  const boxSelector = {_id:live._id,...scope,elementTypeId:live.elementTypeId,
    ...equalFields(live,graphicFields)};
  if (canRelocate && await Elements.updateAsync(boxSelector,{$set:{location:placement.location}})!==1)
    return deferred('The Annotation box changed before the repair');
  try {
    if (await Elements.updateAsync(lineSelector,{$set:{points:placement.points}})!==1)
      throw new Error('The Annotation Connector changed before the repair');
  } catch (error) {
    if (canRelocate && await Elements.updateAsync({...boxSelector,location:{$eq:placement.location}},
      {$set:{location:live.location}})!==1) {
      throw new Meteor.Error('sync-connected-annotation-repair',
        'A concurrent move prevented restoring the original Annotation position');
    }
    return deferred(error.message);
  }
  return {status:'repaired',elementId:live._id,connectorId:edge._id,
    ...(canRelocate ? {location:placement.location} : {})};
}

async function removeAnnotation(scope, pair, userId, verifyPair) {
  const {live,edge} = pair;
  const current = await neighbors(live._id);
  if (await attached(live._id) || await attached(edge._id) ||
      (await neighbors(edge._id)).length || current.length!==1 || current[0]._id!==edge._id ||
      !same(current[0],edge,graphicFields))
    return deferred('The Annotation or its Connector has other diagram dependencies');
  if (!await verifyPair()) return deferred('The Annotation or its Connector changed before deletion');
  // The standard element removal hook removes the one verified Connector and
  // its owner's compartments. The target box is not an endpoint of deletion.
  if (await Elements.removeAsync({_id:live._id,...scope,elementTypeId:live.elementTypeId,
    ...equalFields(live,graphicFields)})!==1)
    return deferred('The Annotation box changed before deletion');
  if (await Elements.findOneAsync({_id:edge._id}) || await Compartments.findOneAsync({elementId:live._id}))
    throw new Meteor.Error('sync-connected-annotation-delete','The Annotation and its Connector could not be verified as removed');
  await DiagramLogs.insertAsync({authorId:userId,...scope,createdAt:new Date(),action:'deleted',
    actionData:{elementNames:['Annotation','Connector']}});
  return {status:'removed',elementId:live._id,connectorId:edge._id};
}

async function removeReviewedConnectedAnnotation(scope, request, types, definitions, userId) {
  const elements = Elements.rawCollection(), compartments = Compartments.rawCollection();
  const client = elements.client ?? MongoInternals.defaultRemoteCollectionDriver().mongo.client;
  const changed = 'The Annotation box, Connector, or target changed after Review';
  const unavailable = 'Removing a reviewed Annotation box and Connector requires a MongoDB replica set';
  if (!client?.withSession) return deferred(unavailable);
  try {
    return await client.withSession(session=>session.withTransaction(async ()=>{
      const options = {session};
      const diagram = await one(Diagrams,{_id:scope.diagramId,projectId:scope.projectId,versionId:scope.versionId,
        diagramTypeId:request.diagramTypeId},session);
      const target = diagram && await scopedAnnotationTarget(request,scope,session);
      const pair = target && await readAnnotationPair(scope,types,definitions,request,target,session);
      if (!pair || await attached(pair.live._id,session) || await attached(pair.edge._id,session))
        return deferred(changed);
      const stale = ()=>new Meteor.Error('sync-reviewed-connected-annotation-changed',changed);
      for (const row of pair.values.values()) {
        const filter = {_id:row._id,...scope,elementId:pair.live._id,compartmentTypeId:row.compartmentTypeId,
          ...equalFields(row,rowFields)};
        if ((await compartments.deleteOne(filter,options)).deletedCount!==1) throw stale();
      }
      for (const element of [pair.edge,pair.live]) {
        const filter = {_id:element._id,...scope,type:element.type,elementTypeId:element.elementTypeId,
          ...equalFields(element,graphicFields)};
        if ((await elements.deleteOne(filter,options)).deletedCount!==1) throw stale();
      }
      await DiagramLogs.rawCollection().insertOne({_id:Random.id(),authorId:userId,...scope,
        createdAt:new Date(),action:'deleted',actionData:{elementNames:['Annotation','Connector']}},options);
      return {status:'removed',elementId:pair.live._id,connectorId:pair.edge._id};
    },{readConcern:{level:'snapshot'},writeConcern:{w:'majority'}}));
  } catch (error) {
    if (error.code===20 || error.codeName==='IllegalOperation') return deferred(unavailable);
    if (error.error==='sync-reviewed-connected-annotation-changed') return deferred(changed);
    throw error;
  }
}

Meteor.methods({
  async 'owlgred.sync.connectedAnnotation'(request) {
    const {diagramId,projectId,versionId,diagramTypeId,action,annotation} = request ?? {};
    if (![diagramId,projectId,versionId,diagramTypeId].every(validId) ||
        !['add','update','remove','repair'].includes(action) ||
        (action!=='remove' && (!validId(annotation?.name) || !validId(annotation?.input) ||
          !validId(annotation?.display) || typeof annotation?.language!=='string')))
      return deferred('Incomplete connected Annotation request');
    const userId = this.userId || get_unknown_public_user_name();
    if (!(await is_project_version_admin(userId,request)) && !(await is_public_diagram(diagramId)))
      return deferred('The project version does not permit Annotation edits');
    const scope = {diagramId,projectId,versionId};
    const diagram = await Diagrams.findOneAsync({_id:diagramId,projectId,versionId,diagramTypeId});
    const target = diagram && await scopedAnnotationTarget(request,scope);
    if (!target) return deferred('The named Class or Individual target changed');
    const [box,line] = await Promise.all(['Annotation','Connector'].map(name=>
      ElementTypes.find({name,diagramTypeId}).fetchAsync()));
    if (box.length!==1 || line.length!==1)
      return deferred('The Annotation or Connector definition is missing or ambiguous');
    const types = {Annotation:box[0],Connector:line[0]};
    const rootTypes = (await CompartmentTypes.find({diagramTypeId,elementTypeId:box[0]._id}).fetchAsync())
      .filter(type=>fields.includes(type.name));
    const definitions = new Map(rootTypes.map(type=>[type.name,type]));
    if (definitions.size!==rootTypes.length || fields.slice(0,3).some(field=>!definitions.has(field)))
      return deferred('The Annotation fields are missing or ambiguous');

    if (action==='add') return addAnnotation(scope,request,types,definitions,target);
    if (action==='remove' && request.reviewed===true)
      return removeReviewedConnectedAnnotation(scope,request,types,definitions,userId);
    const verifyPair = () => readAnnotationPair(scope,types,definitions,request,target);
    const pair = await verifyPair();
    if (!pair) return deferred('The Annotation box, Connector or compartments changed since the diagram was read');
    if (action==='remove') return removeAnnotation(scope,pair,userId,verifyPair);
    if (action==='repair') return repairAnnotationRoute(scope,pair,request,target);
    if (input(pair.values.get('AnnotationType'))!==annotation.name || !Array.isArray(request.names))
      return deferred('The Annotation property changed');
    const rootNames = new Map([...definitions].map(([name,type])=>[type._id,name]));
    const other = await findAnnotationPair(scope,types,rootNames,target,request);
    if (other && other.box._id!==pair.live._id)
      return deferred('Another connected Annotation already has this value');
    return updateAnnotation(scope,diagramTypeId,pair,definitions,annotation);
  }
});
