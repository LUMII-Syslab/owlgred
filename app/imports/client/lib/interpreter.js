import { Elements } from "../../db/platform/collections.js";
import { reset_variable } from "../../platform/client/js/utilities/utils.js";
import { Tracker } from "meteor/tracker";

let displayedReport;

$(document).on("keypress", function (e) {
  // if modal is open, than closing it
  var modal_path = ".modal.in";
  if (e.keyCode === 13 && _.size($(modal_path)) > 0) {
    $(modal_path).find(".btn.btn-primary").trigger("click");
  }
});

function isPromise(promise) {
  return !!promise && typeof promise.then === "function";
}

var Interpreter = {
  customExtensionPoints: {},
  extensionPoints: {
    SelectAll: function () {
      var editor = this.editor;
      editor.selection.selectAll();
    },
  },

  methods: function (list) {
    Object.assign(this.extensionPoints, list);
  },

  customMethods: function (list) {
    Object.assign(this.customExtensionPoints, list);
  },

  execute: function (method_name, args, obj_type) {
    var func =
      Interpreter.extensionPoints[method_name] ||
      Interpreter.customExtensionPoints[method_name];
    if (func) {
      if (isPromise(func)) {
        console.error(
          "Attention: attempt to execute asynchronous extension procedure synchronously!",
        );
      }

      if (obj_type) {
        return func.apply(obj_type, args);
      } else {
        return func.apply(this, args);
      }
    } else {
      //if method_name is empty string or undefined, then not displaying error msg
      if (method_name) {
        console.error("Error: No such function - ", method_name);
      }
    }
  },

  executeAsync: async function (method_name, args, obj_type) {
    var func =
      Interpreter.extensionPoints[method_name] ||
      Interpreter.customExtensionPoints[method_name];
    if (func) {
      if (obj_type) {
        return await func.apply(obj_type, args);
      } else {
        return await func.apply(this, args);
      }
    } else {
      //if method_name is empty string or undefined, then not displaying error msg
      if (method_name) {
        console.error("Error: No such function - ", method_name);
      }
    }
  },

  executeExtensionPoint: function (obj_type, extension_point_name, args) {
    var method_name = this.getExtensionPointProcedure(
      extension_point_name,
      obj_type,
    );
    if (!_.isArray(args)) {
      args = [args];
    }

    return this.execute(method_name, args, obj_type);
  },

  executeExtensionPointAsync: async function (
    obj_type,
    extension_point_name,
    args,
  ) {
    var method_name = this.getExtensionPointProcedure(
      extension_point_name,
      obj_type,
    );
    if (!_.isArray(args)) {
      args = [args];
    }

    return await this.executeAsync(method_name, args, obj_type);
  },

  getExtensionPointProcedure: function (extension_point, obj_type) {
    //collects all object type translets
    var translet = _.find(
      obj_type["extensionPoints"],
      function (extensionPoint) {
        return extensionPoint["extensionPoint"] === extension_point;
      },
    );

    if (translet) {
      return translet.procedure;
    }
  },

  setActiveElement: function (elem_id) {
    Session.set("activeElement", elem_id);
    var elem = Elements.findOne({ _id: elem_id });
    if (elem) {
      Session.set("activeElementType", elem["elementTypeId"]);
    }
  },

  resetActiveElement: function () {
    Session.set("activeElement", reset_variable());
    Session.set("activeElementType", reset_variable());
  },

  showErrorMsg: function (text, delay) {
    if (!delay) {
      delay = 5000;
    }

    //type is one of the bootstrap's variables - danger, warning, etc.
    Session.set("errorMsg", { type: "danger", text: text });

    if (delay > 0) {
      //removing the message after 5 sec
      Meteor.setTimeout(function () {
        Interpreter.destroyErrorMsg();
      }, delay);
    }
  },

  destroyErrorMsg: function () {
    Session.set("errorMsg", reset_variable());
  },

  showReportMsg: function ({ title, source, summary, tone = "info", counts = [], sections = [] }) {
    if (!Session.get("activeDiagram")) return false;
    const scope = ["activeDiagram", "activeProject", "versionId"]
      .map(key => [key, Session.get(key)]);

    this.destroyReportMsg();
    const report = document.createElement("section");
    report.className = "panel panel-" + (tone === "info" ? "default" : tone);
    report.style.overflowWrap = "anywhere";
    report.style.marginTop = "12px";
    report.setAttribute("aria-label", title);

    const heading = document.createElement("div");
    heading.className = "panel-heading";
    const close = document.createElement("button");
    close.className = "btn btn-default btn-xs pull-right";
    close.type = "button";
    close.textContent = "Close";
    close.setAttribute("aria-label", "Close " + title);
    close.addEventListener("click", () => {
      const tab = findDiagramTab()?.link;
      const download = document.getElementById("download-diagram-image");
      this.destroyReportMsg();
      (tab || download)?.focus();
    });
    const name = document.createElement("h4");
    name.className = "panel-title";
    name.textContent = title;
    heading.append(close, name);
    report.append(heading);

    const body = document.createElement("div");
    body.className = "panel-body";
    if (source) {
      const file = document.createElement("p");
      file.className = "text-muted small";
      file.textContent = "Uploaded ontology · " + source;
      body.append(file);
    }
    const status = document.createElement("p");
    status.setAttribute("role", "status");
    status.textContent = summary;
    body.append(status);

    if (counts.length) {
      const totals = document.createElement("ul");
      totals.className = "list-inline small";
      totals.setAttribute("aria-label", "Synchronization totals");
      for (const { count, label } of counts) {
        const item = document.createElement("li");
        const number = document.createElement("strong");
        number.textContent = count;
        item.append(number, " " + label);
        totals.append(item);
      }
      body.append(totals);
    }

    for (const section of sections) {
      const details = document.createElement("details");
      details.style.marginTop = "8px";
      details.open = section.expanded ?? false;
      const label = document.createElement("summary");
      label.style.cursor = "pointer";
      label.textContent = section.title + (section.showCount === false ? "" : " (" + section.items.length + ")");
      const list = document.createElement("ul");
      list.style.marginTop = "6px";
      list.style.paddingLeft = "20px";
      if (section.items.length > 6) {
        list.style.maxHeight = "min(16rem, 40vh)";
        list.style.overflowY = "auto";
        list.tabIndex = 0;
        list.setAttribute("aria-label", section.title);
      }
      for (const entry of section.items) {
        const item = document.createElement("li");
        item.style.marginBottom = "6px";
        item.textContent = typeof entry === "string" ? entry : entry.text;
        if (entry.detail) {
          const detail = document.createElement("div");
          detail.className = "small text-muted";
          detail.textContent = entry.detail;
          item.append(detail);
        }
        list.append(item);
      }
      details.append(label, list);
      body.append(details);
    }
    report.append(body);

    function findDiagramTab() {
      if (Session.get("activeElementType")) return;
      // The query-only view can render a hidden sidebar with the same ID.
      const links = document.querySelectorAll(
        '[id="compartment-forms"] [id="dialog"] .nav-tabs a[data-toggle="tab"]'
      );
      for (const link of links) {
        if (link.textContent.trim() !== "Diagram" || !link.getClientRects().length) continue;
        const href = link.getAttribute("href");
        if (!href?.startsWith("#")) continue;
        const dialog = link.closest('[id="dialog"]');
        const pane = [...dialog.querySelectorAll(".tab-pane")]
          .find(candidate => candidate.id === href.slice(1) && candidate.getClientRects().length);
        if (pane) return { link, panel: pane.querySelector(":scope > .panel-body") || pane };
      }
    }

    function placeReport() {
      if (scope.some(([key, value]) => Session.get(key) !== value)) return;
      const diagramTab = findDiagramTab();
      if (diagramTab) {
        if (diagramTab.panel.lastElementChild !== report) diagramTab.panel.append(report);
        return;
      }

      // Keep the result visible while an element tab is selected or the dialog is hidden.
      const buttons = document.getElementById("download-diagram-image")?.closest(".row");
      const editor = document.getElementById("Diagram_Editor");
      if (buttons?.getClientRects().length) {
        if (buttons.nextElementSibling !== report) buttons.after(report);
      } else if (editor?.getClientRects().length) {
        if (editor.previousElementSibling !== report) editor.before(report);
      } else {
        report.remove();
      }
    }

    // Tabs and sidebars can be replaced or hidden without leaving the diagram.
    const observer = new MutationObserver(placeReport);
    observer.observe(document.body, {
      childList: true,
      subtree: true,
      attributes: true,
      attributeFilter: ["class", "style", "hidden"]
    });
    const lifetime = Tracker.autorun(() => {
      if (scope.some(([key, value]) => Session.get(key) !== value)) {
        this.destroyReportMsg();
      } else {
        placeReport();
      }
    });
    displayedReport = { report, lifetime, observer };
    return true;
  },

  destroyReportMsg: function () {
    if (!displayedReport) return;
    displayedReport.lifetime.stop();
    displayedReport.observer.disconnect();
    displayedReport.report.remove();
    displayedReport = undefined;
  },

  getEditorType: function () {
    //var diagram_type = DiagramTypes.findOne({_id: Session.get("diagramType")});
    //if (!diagram_type)
    //	return;

    //return diagram_type["editorType"];
    return Session.get("editorType");
  },

  destroy: function () {
    //this.editor =
  },
};

export { Interpreter };
