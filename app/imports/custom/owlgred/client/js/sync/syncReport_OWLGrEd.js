import { hasSyncReviewAction } from './syncOntology_OWLGrEd.js';

function describeAnnotationReview(annotation) {
  if (!annotation) return null;
  const term = value=>value.iriValue ? '<'+value.value+'>' : JSON.stringify(value.value ?? '')+
    (value.language ? '@'+value.language : value.datatype &&
      value.datatype!=='http://www.w3.org/2001/XMLSchema#string' ? '^^<'+value.datatype+'>' : '');
  const members = annotation.members.map(member=>typeof member==='boolean' ? (member?'negative assertion':'') : member);
  const values = annotation.after ? term(annotation)+' → '+term(annotation.after) : term(annotation);
  return [annotation.owner,...members,annotation.carrier,annotation.representation,annotation.property,values].filter(Boolean).join(' · ');
}

function describeFactReview(fact) {
  if (!fact) return null;
  const value = fact.object ?? JSON.stringify(fact.literal)+'^^'+fact.datatype;
  const saved = fact.representation+(fact.negative?' (negative assertion)':'');
  return [fact.subject,fact.property,value,saved].join(' · ');
}

function describePropertyReview(property) {
  if (!property) return null;
  const format = values=>values.join(' · ') || 'none';
  return [property.iri,property.representation,property.owner,
    `${property.field} ${format(property.before)} → ${format(property.after)}`].filter(Boolean).join(' · ');
}

function describeIdentityReview(identity) {
  if (!identity) return null;
  const label = identity.savedFromDefault ? 'Saved default namespace used to infer identity' : 'Saved ontology IRI';
  return [label+' · '+(identity.saved ?? 'None recorded'),
    'Uploaded ontology IRI · '+(identity.uploaded ?? 'None declared')].join(' - ');
}

function describeNamespaceReview(namespace) {
  if (!namespace) return null;
  const uses = namespace.uses.map(use=>[use.name,use.type,use.owner,use.field].filter(Boolean).join(' · '));
  return ['Saved namespace IRI · '+namespace.saved,
    'Uploaded namespace IRI · '+(namespace.uploaded ?? 'Prefix omitted'),
    uses.length ? 'Saved uses · '+uses.join(', ') : 'No uses found in the saved name and expression fields'].join(' - ');
}

function describeBoxReview(box) {
  if (!box) return null;
  const row = value=>[value.field,value.annotation ?
    value.annotation.p+' '+value.annotation.v+(value.annotation.lang ? '@'+value.annotation.lang : '') :
    value.value].filter(Boolean).join(' ');
  const lines = box.lines.map(line=>[line.type,line.label,[line.from,line.to].filter(Boolean).join(' → '),
    line.rows.map(row).join(', ')].filter(Boolean).join(' · '));
  return [box.iri,box.type+' box',box.candidateReason,...lines,...box.rows.map(row),
    box.dependency && 'Possible textual dependency - '+box.dependency].filter(Boolean).join(' · ');
}

function forkChangeDescription(fork) {
  if (!fork) return null;
  const state = ({members,disjoint,complete})=>
    `${members.join(", ")} (Disjoint ${disjoint?"on":"off"}, Complete ${complete?"on":"off"})`;
  if (fork.branch) return `Remove subclass branch ${fork.branch}`;
  if (fork.after.members.length===0) return `${state(fork.before)} → remove fork`;
  if (fork.after.members.length===1)
    return `${state(fork.before)} → direct Generalization from ${fork.after.members[0]}`;
  return `${state(fork.before)} → ${state(fork.after)}`;
}

const fieldLabels = {
  annotationPropertyEndpoint: "Annotation property connection",
  anonymousInstanceOfLine: "Instance-of line",
  associationAnnotation: "Association annotation",
  associationCharacteristic: "Property characteristic",
  associationLinks: "Association",
  associationMultiplicity: "Multiplicity",
  associationPropertyChain: "Property chain",
  attributes: "Attribute",
  axiomAnnotation: "Axiom annotation",
  ClassName: "Class membership",
  classNameExpression: "Class expression",
  dataFacts: "Data property assertion",
  datatypeDefinition: "Datatype definition",
  disjointClassExpressions: "Disjoint class expression",
  equivalentClassExpressions: "Equivalent class expression",
  forkDefinition: "Subclass fork",
  objFacts: "Object property assertion",
  propertyGroup: "Property group",
  propertyMigration: "Property representation",
  restrictionLine: "Restriction line",
  superClassExpressions: "Superclass expression",
  superClasses: "Subclass relationship",
  types: "Class membership"
};

const operationLabels = {
  add: "Add", added: "Added", create: "Create", created: "Created",
  update: "Update", updated: "Updated", replace: "Replace", replaced: "Replaced",
  delete: "Delete", remove: "Remove", removed: "Removed", submitted: "Submitted"
};

function describeOperation(operation) {
  const action = operationLabels[operation.status] || operationLabels[operation.action];
  const format = (...parts) => ({
    text: [action, ...parts].filter(Boolean).join(" · ") || "Diagram change",
    detail: operation.reason || operation.error
  });
  if (operation.annotationReview) return format(describeAnnotationReview(operation.annotationReview));
  if (operation.factReview) return format(describeFactReview(operation.factReview));
  if (operation.boxReview) return format(describeBoxReview(operation.boxReview));
  if (operation.propertyReview) return format(describePropertyReview(operation.propertyReview));
  if (operation.forkReview) {
    return format(operation.iri, "Subclass fork", forkChangeDescription(operation.forkReview));
  }
  if (operation.classAxiomTitle) {
    const title = operation.classAxiomTitle.replace(/^Remove /u, "");
    return format(title, operation.representations?.join(", "));
  }
  if (operation.field === "anonymousSubclassLine") {
    const relation = [operation.expression || "Unnamed class", operation.superclassIri || operation.iri]
      .filter(Boolean).join(" is a subclass of ");
    return format(relation, "Generalization line");
  }
  if (operation.field === "anonymousInstanceOfLine") {
    return format(operation.iri, "Instance-of line", operation.expression);
  }
  const { appearance, fact } = operation;
  const restriction = operation.field === "restrictionLine"
    ? operation.restriction || operation.newLine || operation.oldLine : operation.restriction;
  const subject = operation.iri || operation.subclassIri || operation.subjectIri ||
    appearance?.domainIri || restriction?.subjectIri || operation.elementId;
  const field = operation.field || operation.representation || operation.kind || operation.bucket;
  const fieldLabel = fieldLabels[field] ?? field?.replace(/([a-z])([A-Z])/g, "$1 $2").toLowerCase();
  const label = restriction && field === "restrictionLine"
    ? `${fieldLabel} (${restriction.inverse ? "inverse" : "forward"})`
    : operation.propertyKind ? `${fieldLabel} (${operation.propertyKind} property)` : fieldLabel;
  const property = operation.propertyIri || appearance?.propertyIri || fact?.p || restriction?.propertyIri;
  const target = operation.superclassIri || appearance?.rangeIri || fact?.object || restriction?.fillerIri ||
    operation.endpointIri || (operation.field === "propertyMigration" ? operation.representation : null);
  const members = ["axiomAnnotation", "allDisjointClasses", "allEquivalentClasses", "allDifferent", "sameAsGroups", "forkDefinition", "propertyGroup"].includes(operation.field)
    ? operation.members?.join(", ") : null;
  const value = operation.annotationValue == null ? null : JSON.stringify(operation.annotationValue);
  return format(subject, label, members, property === subject ? null : property, target, value);
}

export function buildSyncReport(ontologyName, reviewed, result) {
  const { applied, skipped, deferred, failures, aborted } = result;
  const reviewChanges = reviewed.changes.filter(change=>change.previousStatus==='review');
  const informationalReview = reviewChanges.length>0 && !reviewChanges.some(hasSyncReviewAction);
  const visibleChanges = informationalReview ? reviewed.changes.filter(change=>change.previousStatus!=='review') : reviewed.changes;
  const kept = visibleChanges.filter(change => change.status === "kept");
  const review = kept.filter(change => change.previousStatus === "review");
  const keptBySettings = kept.filter(change => change.previousStatus !== "review");
  const describeChange = change => [change.title,change.description,forkChangeDescription(change.forkReview),
    change.groupReview && `Saved members · ${change.groupReview.members.join(", ")}`,change.boxReview ? describeBoxReview(change.boxReview) : describePropertyReview(change.propertyReview),
    describeFactReview(change.factReview),describeAnnotationReview(change.annotationReview),
    describeIdentityReview(change.identityReview),describeNamespaceReview(change.namespaceReview)];
  const describeKept = change => {
    const blocker = change.reviewBlocker;
    return {
      text: describeChange(change).filter(Boolean).join(" - "),
      detail: blocker ? [blocker.detail, blocker.check].filter(Boolean).join(" ") : change.reason
    };
  };
  const inventory = result.axiomInventory;
  const stored = inventory?.status==='saved' ? [
    inventory.unsupported && `${inventory.unsupported} unsupported`,
    inventory.hidden && `${inventory.hidden} hidden by import settings`
  ].filter(Boolean) : [];
  const submitted = applied.filter(operation => operation.status === "submitted");
  const confirmed = applied.filter(operation => operation.status !== "submitted");
  const comparisonCodes = new Set(["TWO_WAY_ONLY", "ONTOLOGY_IRI_UNVERIFIED"]);
  const comparisonNotes = reviewed.warnings.filter(warning => comparisonCodes.has(warning.code))
    .map(warning => warning.message);
  const warnings = new Map();
  for (const warning of reviewed.warnings) {
    if (comparisonCodes.has(warning.code) || (informationalReview && warning.code === "UNSAFE_MATCH")) continue;
    if (warning.code === "CLASS_EXPRESSION_DEFERRED" && warning.detail) {
      warnings.set(JSON.stringify([warning.code, warning.detail]), {
        text: "Could not verify this uploaded class expression against the saved diagram.",
        detail: warning.detail
      });
    } else if (warning.message) {
      warnings.set(warning.message, warning.message);
    }
  }
  for (const message of result.warnings) {
    if (message) warnings.set(message, message);
  }
  const warningItems = [...warnings.values()];
  const sections = [
    { title: "Failed to apply", items: failures.map(describeOperation), expanded: true },
    { title: "Deferred changes", items: deferred.map(describeOperation), expanded: !failures.length },
    { title: "Warnings", items: warningItems, expanded: !failures.length && !deferred.length },
    { title: "Applied changes", items: confirmed.map(describeOperation) },
    { title: "Submitted for saving", items: submitted.map(describeOperation) },
    { title: "Kept by Review", items: review.map(describeKept) },
    { title: "Deletions approved in Review", items: reviewed.changes
      .filter(change=>change.reviewDecision==='delete')
      .map(change=>describeChange(change).filter(Boolean).join(" - ")) },
    ...[['replace','Replacements approved in Review'],['add','Additions approved in Review']].map(([decision,title])=>({
      title,items:reviewed.changes.filter(change=>change.reviewDecision===decision)
        .map(change=>describeChange(change).filter(Boolean).join(" - "))
    })),
    { title: "Axiom inventory", showCount: false, items: inventory?.status==="saved"
      ? [stored.length ? `Added ${stored.join(" and ")} to the diagram’s axiom inventory.`
          : "No new axioms were added to the inventory.",
        ...(inventory.examples ?? []).map(({type,owner,reason})=>
          [type,owner,reason].filter(Boolean).join(" · "))]
      : [] },
    { title: "Kept by settings", items: keptBySettings.map(describeKept) },
    { title: "Skipped by synchronization", items: skipped.map(describeOperation) },
    { title: "About the comparison", items: comparisonNotes }
  ].filter(section => section.items.length);
  const total = visibleChanges.length;
  const counts = [
    { count: total, label: total === 1 ? "difference" : "differences" },
    { count: confirmed.length, label: "applied" },
    { count: kept.length, label: "kept" },
    { count: skipped.length, label: "skipped" },
    { count: submitted.length, label: "submitted" },
    { count: deferred.length, label: "deferred" },
    { count: failures.length, label: "failed" },
    { count: warningItems.length, label: warningItems.length === 1 ? "warning" : "warnings" }
  ].filter(({ count }) => count > 0);
  let summary = "Synchronization complete.";
  if (aborted) summary = "Synchronization stopped before all changes could be applied.";
  else if (failures.length || deferred.length || warningItems.length) summary = "Some changes or warnings need your attention.";
  else if (!total && !confirmed.length && !submitted.length) {
    summary = informationalReview ? "No actionable differences found." : "No differences found.";
  }
  const tone = aborted || failures.length ? "danger"
    : deferred.length || review.length || warningItems.length ? "warning" : "info";
  return { title: "Synchronization report", source: ontologyName, summary, counts, tone, sections };
}
