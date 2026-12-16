import { Blaze } from 'meteor/blaze';
import { Template } from 'meteor/templating';
import { annotationPropertyEndpointIri, annotationPropertyEndpointName } from '../js/shared/annotationPropertyEndpoints_OWLGrEd.js';
import './sync_review_OWLGrEd.html';

function reviewNotation(text, prefixes) {
  return text?.replace(/"(?:[^"\\]|\\.)*"|<[^<>\s]+>|(?:[a-z][a-z0-9+.-]*:\/\/|urn:)[^\s<>"{},;()]+/gi, token => {
    if (token.startsWith('"')) return token;
    const iri = token.startsWith('<') ? token.slice(1,-1) : token;
    const name = annotationPropertyEndpointName(iri,'',prefixes);
    return name && !name.startsWith('<') ? name : token;
  });
}

function reviewAnnotation(entry,prefixes) {
  const language = entry.lang ? '@'+entry.lang : '';
  const value = !entry.lang && /^(?:<[^<>]+>$|".*"\^\^<[^<>]+>$)/s.test(entry.v)
    ? reviewNotation(entry.v,prefixes) : entry.v;
  return `${reviewNotation(entry.p,prefixes)} · ${value}${language}`;
}

const REVIEW_ACTION_LABELS = {delete:'Delete',replace:'Replace',add:'Add',keep:'Keep only'};

function availableReviewAction(row) {
  return row.reviewAdd ? 'add' : row.reviewReplace ? 'replace' : row.reviewDelete ? 'delete' : 'keep';
}

function reviewSearchIndex(names,title,prefixes) {
  return (names ?? [title]).flatMap(name=>
    [name,reviewNotation(name,prefixes),annotationPropertyEndpointIri(name,'',prefixes)])
    .filter(Boolean).map(name=>name.toLowerCase()).join('\n');
}

function reviewCount(map,key) {
  map.set(key,(map.get(key) ?? 0)+1);
}

function reviewDetails(row, name, note, hasAction) {
  const details = [];
  const paragraph = text => details.push({paragraph:text});
  const list = (values, format) => {
    if (values?.length) details.push({items:values.map(format)});
  };
  const entry = text => ({text});
  const annotationEntries = values => list(values,value=>entry(note(value)));
  const join = values => values.filter(Boolean).join(' · ');
  const {identityReview:identity, namespaceReview:namespace, annotationReview:annotation,
    factReview:fact, boxReview:box, propertyReview:property, groupReview:group, forkReview:fork} = row;

  if (identity) {
    const label = identity.savedFromDefault ? 'Saved default namespace used to infer identity' : 'Saved ontology IRI';
    paragraph(label+' - '+(identity.saved ?? 'None recorded'));
    paragraph('Uploaded ontology IRI - '+(identity.uploaded ?? 'None declared'));
  }
  if (namespace) {
    paragraph('Saved namespace IRI - '+namespace.saved);
    paragraph('Uploaded namespace IRI - '+(namespace.uploaded ?? 'Prefix omitted'));
    paragraph(namespace.uses.length ? 'Saved names using this binding' :
      'No uses found in the saved name and expression fields.');
    list(namespace.uses,use=>entry(join([use.name,use.type,use.owner,use.field])));
  }
  if (annotation) {
    const term = value=>value.iriValue ? name(value.value) :
      JSON.stringify(value.value ?? '') + (value.language ? '@'+value.language :
        value.datatype && value.datatype!=='http://www.w3.org/2001/XMLSchema#string' ? '^^'+name(value.datatype) : '');
    const members = annotation.members.map(member=>typeof member==='boolean' ? (member?'negative assertion':'') : name(member));
    paragraph(join([annotation.owner,...members,annotation.carrier,annotation.representation]));
    paragraph(join([name(annotation.property),term(annotation)]));
    if (annotation.after) paragraph('After - '+term(annotation.after));
    if (row.reviewDelete?.annotation) paragraph(annotation.representation==='Annotation box and Connector' ?
      'Delete removes the Annotation box and its Connector. The target stays.' :
      annotation.representation==='Ontology Annotation box' ? 'Delete removes this Ontology Annotation box.' :
        'Delete removes only the annotation. Its owner stays.');
  }
  if (fact) {
    const value = fact.object ? name(fact.object) : JSON.stringify(fact.literal)+'^^'+name(fact.datatype);
    paragraph(join([name(fact.subject),name(fact.property),value]));
    paragraph(fact.representation+(fact.negative?' (negative assertion)':''));
    if (fact.remainingRole) paragraph('Other role on this line - '+name(fact.remainingRole));
    if (row.reviewDelete?.individualFact?.rows?.length>1)
      paragraph('Delete removes both saved rows for this assertion.');
    if (!row.reviewDelete) annotationEntries(fact.annotations);
  }
  if (box) {
    const savedRow = saved=>join([saved.field,saved.annotation ? note(saved.annotation) : name(saved.value)]);
    paragraph(join([name(box.iri),box.type+' box']));
    paragraph(box.candidateReason);
    if (box.lines.length) {
      paragraph('Attached lines');
      list(box.lines,line=>({
        text:join([line.type,name(line.label),[name(line.from),name(line.to)].filter(Boolean).join(' → ')]),
        children:line.rows.map(savedRow)
      }));
    }
    if (box.rows.length) {
      paragraph('Rows on this box');
      list(box.rows,saved=>entry(savedRow(saved)));
    }
    if (box.dependency) paragraph('Possible textual dependency - '+name(box.dependency));
    if (row.reviewDelete?.box) paragraph('Delete removes the box and its listed dependencies together.');
  }
  if (property && !box) {
    const format = values=>join(values.map(name)) || 'none';
    paragraph(join([name(property.iri),property.representation,name(property.owner)]));
    paragraph(property.field+' before - '+format(property.before));
    paragraph('After - '+format(property.after));
    if (!row.reviewDelete) annotationEntries(property.annotations);
  }
  if (group) {
    paragraph('Saved members - '+group.members.map(name).join(', '));
    paragraph(group.representation);
    if (!row.reviewDelete) annotationEntries(group.annotations);
  }
  if (fork) {
    const flags = value=>'Disjoint '+(value.disjoint?'on':'off')+', Complete '+(value.complete?'on':'off');
    const members = values=>values.map(name).join(', ') || 'none';
    const removed = fork.before.members.filter(iri=>!fork.after.members.includes(iri));
    const added = fork.after.members.filter(iri=>!fork.before.members.includes(iri));
    paragraph('Saved fork members - '+members(fork.before.members)+' ('+flags(fork.before)+')');
    paragraph(fork.branch ? 'Delete removes this branch. Other branches have their own decisions.' :
      fork.after.members.length===0 ? 'After - no fork' :
        fork.after.members.length===1 ? 'After - direct Generalization from '+members(fork.after.members)+'. Fork markers removed.' :
          'After - '+members(fork.after.members)+' ('+flags(fork.after)+')');
    if (removed.length) paragraph('Remove subclass branches - '+members(removed));
    if (added.length) paragraph('Add subclass branches - '+members(added));
    list(fork.annotations,value=>entry(join([name(value.member),note(value)])));
  }

  if (!hasAction) {
    paragraph(identity ? 'Keep only. The saved ontology identity stays in place.' :
      namespace ? 'Keep only. The saved namespace binding stays in place.' :
        row.reviewBlocker ? 'Keep only' : 'Keep only. This change has no verified action.');
    if (row.reviewBlocker?.check) paragraph(name(row.reviewBlocker.check));
    return details;
  }

  const annotations = row.reviewDelete?.annotations ?? [];
  if (!fork && !property && !fact && !annotation && !box)
    paragraph(reviewActionDescription(row,annotations.length));
  annotationEntries(annotations);
  return details;
}

function reviewActionDescription(row,annotationCount) {
  if (row.groupReview) return 'Delete removes the verified group and its listed representations.';
  if (row.reviewDelete?.relationship?.sharedClassName)
    return 'Delete removes this type from ClassName and removes its InstanceOf line'+
      (annotationCount?' and listed annotations.':'.');
  if (row.reviewDelete?.className?.sharedClassName)
    return 'Delete removes this type from ClassName and keeps the other types.';
  const representations = row.reviewDelete?.representations;
  if (representations) return 'Delete removes all listed representations ('+representations.join(', ')+')'+
    (annotationCount?' and their annotations.':'.');
  if (row.reviewAdd) return 'Add connects this individual to the matched unnamed Class.';
  if (row.reviewReplace) return 'Replace updates this individual’s ClassName compartment.';
  const representation = row.reviewDelete?.representation ?? 'Generalization';
  if (representation==='ClassName') return 'Delete clears this individual’s ClassName compartment.';
  return 'Delete removes the '+representation+' line'+(annotationCount?' and its Annotation rows.':'.');
}

function reviewViewData(ontologyName, rows, {refreshed,plannedCount,prefixes} = {}) {
  const name = value=>reviewNotation(value,prefixes);
  const note = value=>reviewAnnotation(value,prefixes);
  const items = rows.map((row,index)=>{
    const action = availableReviewAction(row);
    const headingId = 'owlgred-sync-review-item-'+index;
    const hasAction = action!=='keep';
    return {
      id:row.id, headingId, descriptionId:row.description ? headingId+'-description' : null,
      title:name(row.title), description:name(row.description),
      reason:name((!hasAction && row.reviewBlocker?.detail) || row.reason),
      names:reviewSearchIndex(row.entities,row.title,prefixes), type:row.axiomType ?? 'Diagram change',
      action, hasAction, actionLabel:REVIEW_ACTION_LABELS[action],
      details:reviewDetails(row,name,note,hasAction)
    };
  });
  return {
    refreshed,prefixes,
    title:ontologyName ? 'Review synchronization - '+ontologyName : 'Review synchronization',
    summary:rows.length ? 'Keep is selected by default. Choose an available action for each change you want to apply.' :
      'The refreshed plan has no items requiring a decision.',
    planned:plannedCount ? plannedCount+(plannedCount===1?' other change is':' other changes are')+' ready to apply.' : null,
    noRows:!rows.length, rows:items,
    types:[...new Set(items.map(item=>item.type))].sort((a,b)=>a.localeCompare(b)),
    actions:Object.entries(REVIEW_ACTION_LABELS).map(([value,label])=>({value,label}))
  };
}

function updateCounts(state) {
  let visible = 0, selected = 0, hiddenSelected = 0;
  for (const {element,select} of state.cards) {
    if (!element.hidden) visible++;
    if (select && select.value!=='keep') {
      selected++;
      if (element.hidden) hiddenSelected++;
    }
  }
  state.counts.textContent = 'Showing '+visible+' of '+state.cards.length+' · '+selected+' selected to apply'+
    (hiddenSelected ? ' ('+hiddenSelected+' outside filters)' : '');
  state.empty.hidden = !state.cards.length || visible>0;
}

function applyFilters(state,prefixes) {
  const entered = state.entity.value.trim();
  const query = entered.toLowerCase().replace(/^<|>$/g,'').replace(/^:/,'');
  const exactIri = entered.includes(':') && annotationPropertyEndpointIri(entered,'',prefixes)?.toLowerCase();
  const typeCounts = new Map(), actionCounts = new Map();
  const selectedType = state.axiom.value, selectedAction = state.action.value;
  for (const {row,element} of state.cards) {
    const matchingEntity = row.names.includes(query) || !!exactIri && row.names.includes(exactIri);
    const matchingType = !selectedType || selectedType===row.type;
    const matchingAction = !selectedAction || selectedAction===row.action;
    if (matchingEntity && matchingAction) reviewCount(typeCounts,row.type);
    if (matchingEntity && matchingType) reviewCount(actionCounts,row.action);
    element.hidden = !(matchingEntity && matchingType && matchingAction);
  }
  for (const option of state.axiom.options) {
    if (option.value) option.textContent = option.value+' ('+(typeCounts.get(option.value) ?? 0)+')';
  }
  for (const option of state.action.options) {
    if (option.value) option.textContent = REVIEW_ACTION_LABELS[option.value]+' ('+(actionCounts.get(option.value) ?? 0)+')';
  }
  state.body.scrollTop = 0;
  updateCounts(state);
}

Template.syncReviewOWLGrEd.onCreated(function () {
  this.resolveReview = this.data.resolve;
});

Template.syncReviewOWLGrEd.onRendered(function () {
  const dialog = this.find('dialog');
  this.review = {
    dialog, entity:this.find('#owlgred-review-entity'), axiom:this.find('#owlgred-review-type'),
    action:this.find('#owlgred-review-action'), counts:this.find('.owlgred-review-counts'),
    empty:this.find('.owlgred-review-empty'), body:this.find('.modal-body'), response:null,
    cards:this.findAll('.owlgred-review-rows > section').map((element,index)=>({
      element,row:this.data.rows[index],select:element.querySelector('.owlgred-review-choice')
    }))
  };
  dialog.addEventListener('close',()=>{
    this.data.resolve(this.review.response);
    Blaze.remove(this.view);
  },{once:true});
  try {
    this.find('.owlgred-review-filters').hidden = this.data.noRows;
    this.review.counts.hidden = this.data.noRows;
    applyFilters(this.review,this.data.prefixes);
    dialog.showModal();
  } catch (error) {
    this.data.reject(error);
    Blaze.remove(this.view);
  }
});

Template.syncReviewOWLGrEd.onDestroyed(function () {
  this.resolveReview(null);
});

Template.syncReviewOWLGrEd.events({
  'click .owlgred-review-cancel'(_event,instance) {
    instance.review.dialog.close();
  },
  'keydown #owlgred-review-entity'(event) {
    if (event.key==='Enter') event.preventDefault();
  },
  'input #owlgred-review-entity, change #owlgred-review-type, change #owlgred-review-action'(_event,instance) {
    applyFilters(instance.review,instance.data.prefixes);
  },
  'change .owlgred-review-choice'(_event,instance) {
    updateCounts(instance.review);
  },
  'submit form'(event,instance) {
    event.preventDefault();
    const state = instance.review;
    state.response = new Map(state.cards.map(({row,select})=>[row.id,select?.value ?? 'keep']));
    state.dialog.close();
  }
});

export function showSyncReview(ontologyName, rows, options) {
  const data = reviewViewData(ontologyName,rows,options);
  return new Promise((resolve,reject)=>{
    Blaze.renderWithData(Template.syncReviewOWLGrEd,{...data,resolve,reject},document.body);
  });
}
