// The PLAER page. It draws the document from the state the build embedded:
// Markdown blocks, and Lean blocks whose declarations became boxes.
//
// Opened as a file, the page is read-only. Served by scripts/serve.py, the play
// buttons check proofs with Lean and every block can be edited; edits are
// written back to the paper's Markdown file at once, and Lean compiles them in
// the background. Proofs are checked only when their play button is pressed.
(() => {
  "use strict";

  let state = JSON.parse(document.getElementById("plaer-state").textContent);
  const root = document.getElementById("plaer-document");
  let live = false;        // scripts/serve.py is answering
  let editing = null;      // index of the block being edited, or "new"
  let draft = null;        // a box being added: {kind, text, at}, where `at` is its position
  let removed = null;      // the last removed block, for Undo
  let watching = false;    // polling the server while Lean compiles
  let nextId = 0;
  const status = node("span", "notebook-status");
  status.setAttribute("role", "status");
  status.setAttribute("aria-live", "polite");

  // ── Small helpers ─────────────────────────────────────────────────────────

  function node(tag, className, text) {
    const element = document.createElement(tag);
    if (className) element.className = className;
    if (text !== undefined) element.textContent = text;
    return element;
  }

  function action(label, callback, accessible = label) {
    const button = node("button", "cell-action", label);
    button.type = "button";
    button.setAttribute("aria-label", accessible);
    button.addEventListener("click", callback);
    return button;
  }

  function link(text, href) {
    const anchor = node("a", "", text);
    anchor.href = href;
    anchor.target = "_blank";
    anchor.rel = "noopener";
    return anchor;
  }

  async function api(path, body) {
    const response = await fetch(path, body === undefined ? {} : {
      method: "POST", headers: {"Content-Type": "application/json"},
      body: JSON.stringify(body), signal: AbortSignal.timeout(600000)
    });
    const result = await response.json();
    if (!response.ok) throw Object.assign(new Error(result.error || "The PLAER server could not do that."), {fromServer: true});
    return result;
  }

  // ── Markdown and Lean text ────────────────────────────────────────────────

  // Markdown permits mathematics but not executable HTML or unsafe link URLs.
  const mathHtml = (text, displayMode = false) => katex.renderToString(
    text.replace(/&lt;/g, "<").replace(/&gt;/g, ">"), {displayMode, throwOnError: false, trust: false});
  marked.use({extensions: [{
    name: "inlineMath", level: "inline", start: source => source.indexOf("$"),
    tokenizer(source) {
      const match = /^\$([^$\n]+)\$/.exec(source);
      if (match) return {type: "inlineMath", raw: match[0], text: match[1]};
    },
    renderer: token => mathHtml(token.text)
  }, {
    name: "displayMath", level: "block", start: source => source.indexOf("$$"),
    tokenizer(source) {
      const match = /^\$\$\s*\n?([\s\S]+?)\$\$(?:\n|$)/.exec(source);
      if (match) return {type: "displayMath", raw: match[0], text: match[1]};
    },
    renderer: token => mathHtml(token.text, true)
  }]});

  function renderMarkdown(source, target) {
    target.innerHTML = marked.parse(source.replace(/</g, "&lt;").replace(/>/g, "&gt;"));
    for (const anchor of target.querySelectorAll("a")) {
      if (!/^(https?:|mailto:|#|\/)/i.test(anchor.getAttribute("href") || "")) anchor.removeAttribute("href");
      anchor.rel = "noopener noreferrer";
    }
    for (const image of target.querySelectorAll("img")) {
      if (!/^(https?:|data:image\/(png|jpeg|webp);base64,)/i.test(image.getAttribute("src") || "")) image.remove();
    }
    for (const code of target.querySelectorAll("code.language-lean")) highlightLean(code, code.textContent);
  }

  // ── HTML cells ────────────────────────────────────────────────────────────
  // A prose cell is HTML; Markdown and $…$ mathematics work in it too. HTML that
  // only shows things renders in the page. A cell with a script, a style sheet or
  // an event handler runs in a sandboxed frame of its own: it can do anything
  // inside that frame, and nothing to the page or to other cells.
  const ACTIVE_HTML = /<\s*(script|style|link|iframe|object|embed|form)\b|\son[a-z]+\s*=|javascript:/i;

  function pageStyles() {
    return [...document.querySelectorAll("style")].map(style => style.textContent).join("\n");
  }

  function renderProse(source, target) {
    const html = marked.parse(source);
    if (!ACTIVE_HTML.test(source)) {
      target.innerHTML = html;
      for (const anchor of target.querySelectorAll("a")) anchor.rel = "noopener noreferrer";
      for (const code of target.querySelectorAll("code.language-lean")) highlightLean(code, code.textContent);
      return;
    }
    const id = "cell-frame-" + nextId++;
    const frame = node("iframe", "cell-frame");
    frame.dataset.frame = id;
    frame.title = "Interactive cell";
    frame.setAttribute("sandbox", "allow-scripts allow-popups allow-popups-to-escape-sandbox");
    // The frame reports its height, so it sits in the page like any other cell.
    frame.srcdoc = "<!doctype html><html><head><meta charset=\"utf-8\"><base target=\"_blank\">" +
      "<style>" + pageStyles() + "\nhtml, body { margin: 0; padding: 0; background: transparent !important; min-height: 0; }</style></head>" +
      "<body><div class=\"cell-output prose\">" + html + "</div><script>" +
      "new ResizeObserver(() => parent.postMessage({plaerFrame: " + JSON.stringify(id) + ", " +
      "height: document.documentElement.scrollHeight}, \"*\")).observe(document.body);<\/script></body></html>";
    target.append(frame);
  }

  window.addEventListener("message", event => {
    const data = event.data;
    if (!data || typeof data.plaerFrame !== "string") return;
    const frame = document.querySelector(`iframe[data-frame="${data.plaerFrame}"]`);
    if (frame && event.source === frame.contentWindow) frame.style.height = Math.ceil(data.height) + "px";
  });

  // Highlight known tokens using text nodes, preserving the exact Lean source.
  function highlightLean(target, text) {
    const pattern = /(--.*$)|(\b(?:def|abbrev|theorem|lemma|example|structure|class|inductive|instance|axiom|where|fun|let|in|by|import|open|namespace|end|variable)\b)|(\b\d+\b)/gm;
    let previous = 0;
    target.replaceChildren();
    for (const match of text.matchAll(pattern)) {
      target.append(document.createTextNode(text.slice(previous, match.index)));
      target.append(node("span", match[1] ? "comment" : match[2] ? "keyword" : "numeral", match[0]));
      previous = match.index + match[0].length;
    }
    target.append(document.createTextNode(text.slice(previous)));
  }

  function renderLatex(latex, target) {
    try {
      katex.render(latex, target, {displayMode: true, throwOnError: true, trust: false, output: "htmlAndMathml"});
    } catch (error) {
      target.textContent = "Mathematical rendering unavailable. Select Lean to read the statement.";
    }
  }

  // ── What a formal box shows ───────────────────────────────────────────────

  // A box shows its LaTeX. Without LaTeX from Lean, it says why and shows its
  // Lean instead. Its Lean is edited with the cell's Edit Lean button.
  function views(name, label, latex, latexError, mathClass, others) {
    const mathPanel = node("div", "definition-panel math-panel");
    const math = node("div", mathClass);
    mathPanel.append(math);
    if (latex) renderLatex(latex, math);
    else math.append(node("p", "latex-missing", "Lean could not typeset this in LaTeX: " +
      String(latexError || "unsupported notation").split("\n")[0]));
    for (const {key, panel} of others) panel.hidden = Boolean(latex) || key !== "lean";
    return {toggle: null, mathPanel};
  }

  // The declaration's Lean, exactly as written in the paper: shown when it has no LaTeX.
  function leanSourcePanel(item, blockIndex) {
    const panel = node("div", "definition-panel lean-panel");
    const pre = node("pre");
    const code = node("code", "lean-source");
    highlightLean(code, item.source);
    pre.append(code);
    panel.append(pre);
    return panel;
  }


  function heading(className, eyebrow, eyebrowClass, title, toggle, source) {
    const box = node("div", className);
    const text = node("div");
    text.append(node("p", "eyebrow " + eyebrowClass, eyebrow), node("h2", "theorem-title", title));
    if (source) text.append(source);
    box.append(text);
    if (toggle) box.append(toggle);
    return box;
  }

  // Where the declaration is written, shown right under the box's title.
  function sourceLink(item) {
    const line = node("p", "box-source");
    line.append(link(`${state.sourceFile}:${item.line}`, state.sourceUrl));
    return line;
  }

  // ── Definition boxes ──────────────────────────────────────────────────────

  function definitionBox(item, blockIndex) {
    const card = node("section", "definition");
    card.setAttribute("aria-label", item.title);
    const leanPanel = leanSourcePanel(item, blockIndex);
    const body = node("div", "definition-body");
    {
      const {toggle, mathPanel} = views(item.name, "Definition representation", item.latex, item.latexError, "display-math",
        [{key: "lean", label: "Lean", panel: leanPanel}]);
      // Domain and range first (Lean's own type for the name), then the definition.
      if (item.signatureLatex) {
        const signature = node("div", "display-math definition-signature");
        renderLatex(item.signatureLatex, signature);
        mathPanel.prepend(signature);
      }
      // A dictionary entry: its LaTeX form, defined as this Lean.
      if (item.meaningLean) {
        const meaning = node("p", "notation-meaning");
        meaning.append("Defined in Lean as ", node("code", "", item.meaningLean));
        if (item.leanFunction && item.leanFunction !== item.meaningLean) {
          meaning.append(", that is ", node("code", "", item.leanFunction));
        }
        mathPanel.append(meaning);
      }
      card.append(heading("definition-heading", "Definition", "", item.title, toggle, sourceLink(item)));
      body.append(mathPanel, leanPanel);
    }
    if (item.caption) card.append(caption(item.caption));
    card.append(body);
    if (item.notes && item.notes.length) card.append(notationNotes(item.notes));
    return card;
  }

  // What an unusual symbol in the formula means, such as subtraction in ℕ.
  function notationNotes(notes) {
    const box = node("div", "box-notes");
    renderMarkdown(notes.join(" "), box);
    return box;
  }

  function caption(text) {
    const box = node("div", "box-caption");
    renderMarkdown(text, box);
    return box;
  }

  // ── Statement boxes: the statement, and the proofs attached to it ─────────
  // Keep the math prominent. A proof appears only as where it lives and
  // whether Lean accepts it; proof bodies are never embedded in the card.

  // A claim is a conjecture until one of its proofs is checked; then it is a
  // theorem. Axioms are not shown: Plaer/Check.lean fails any proof that uses
  // an axiom beyond Lean's standard three (propext, Classical.choice, Quot.sound).
  function statementBox(item, blockIndex) {
    const card = node("section", "proof-check");
    card.setAttribute("aria-label", "Claim and proof checks: " + item.title);
    const leanPanel = leanSourcePanel(item, blockIndex);
    const {toggle, mathPanel} = views(item.name, "Statement representation", item.statementLatex, item.latexError, "theorem-math",
      [{key: "lean", label: "Lean", panel: leanPanel}]);
    card.append(heading("proof-heading", "", "theorem-label", item.title, toggle, sourceLink(item)));
    const eyebrow = card.querySelector(".eyebrow");
    function refreshKind() {
      const proved = (item.proofs || []).filter(proof => proof.result && proof.result.ok && !proof.result.pending);
      eyebrow.textContent = proved.length ? "Theorem" : "Conjecture";
      card.dataset.kind = eyebrow.textContent.toLowerCase();
    }
    refreshKind();
    if (item.caption) card.append(caption(item.caption));
    const statement = node("div", "theorem-statement");
    statement.append(mathPanel, leanPanel);
    card.append(statement);
    if (item.notes && item.notes.length) card.append(notationNotes(item.notes));

    if (!item.proofs.length) {
      card.append(node("p", "proof-none", "No proof attached. Add a line such as “-- proof: proofs/File.lean Namespace.name” under it."));
    }
    item.proofs.forEach((proof, index) => card.append(proofRow(item, proof, index, refreshKind)));
    return card;
  }

  function proofRow(item, proof, index, changed) {
    const row = node("div", "proof-actions");
    const where = proof.file;
    const run = node("button", "verify-proof", "Run proof");
    run.type = "button";
    run.setAttribute("aria-label", `Run proof ${proof.declaration}: ${item.title}`);
    run.title = live ? "Check " + where : "Start the local PLAER server to check this proof.";
    run.disabled = !live;
    const result = node("span", "proof-result");
    result.setAttribute("role", "status");
    result.setAttribute("aria-live", "polite");
    const text = node("span", "proof-status");
    result.append(text);
    const label = node("span", "proof-where");
    label.append(node("code", "", proof.declaration), document.createTextNode(" · " + where));
    const error = node("p", "proof-error");
    error.hidden = true;
    const wrapper = node("div", "proof-row");
    row.append(run, result, label);
    wrapper.append(row, error);

    function show() {
      error.hidden = true;
      if (proof.result.pending) { result.dataset.state = "unverified"; text.textContent = "Not checked"; return; }
      // A proof checked before this page was opened, such as when it was built: press
      // play to check it again here.
      const earlier = proof.result.ok && !proof.checkedNow;
      result.dataset.state = earlier ? "earlier" : proof.result.ok ? "verified" : "rejected";
      text.textContent = earlier ? "Proved in another run" : proof.result.ok ? "Proved" : "Not proved";
    }
    show();
    async function check() {
      run.disabled = true;
      error.hidden = true;
      result.dataset.state = "checking";
      text.textContent = "Checking proof file…";
      try {
        const report = await api("/api/verify", {theorem: item.name, proof: index});
        if (report.name !== item.name || report.statementHash !== item.statementHash) {
          throw new Error("The statement changed. Reload the document.");
        }
        Object.assign(proof, report, {checkedNow: true});
        show();
        changed();
      } catch (problem) {
        result.dataset.state = "unverified";
        text.textContent = "Unavailable";
        error.textContent = String(problem.message || "The proof file could not be checked.").split("\n")[0].slice(0, 240);
        error.hidden = false;
      } finally {
        run.disabled = false;
      }
    }
    run.addEventListener("click", check);
    return wrapper;
  }



  // ── All other Lean: imports, notation rules, examples, structures ─────────
  // It matters to Lean, not to the reader, so it is folded into one line.

  function codeBlock(item) {
    const pre = node("pre", "lean-code");
    const code = node("code", "lean-source");
    highlightLean(code, item.text);
    pre.append(code);
    const details = node("details", "lean-setup");
    details.append(node("summary", "", "Lean"), pre);
    return details;
  }

  function blockContent(block, index) {
    const output = node("div", block.kind === "markdown" ? "cell-output prose" : "lean-block");
    if (block.kind === "markdown") { renderProse(block.text, output); return output; }
    if (block.pending) {
      output.classList.add("lean-pending");
      output.append(node("p", "lean-pending-note", state.leanError ? "Lean rejected this block. Its error is at the top of the page."
        : "Lean is compiling this box…"));
    }
    for (const item of block.items) {
      output.append(item.type === "code" ? codeBlock(item)
        : item.statement ? statementBox(item, index) : definitionBox(item, index));
    }
    return output;
  }

  // ── Editing (only when served by scripts/serve.py) ────────────────────────

  const TEMPLATES = {
    definition: {kind: "lean", text: "/-- Title of the definition -/\ndef Namespace.name (n : ℕ) : ℕ := n"},
    lean: {kind: "lean", text: "example : 2 + 2 = 4 := rfl"},
    conjecture: {kind: "lean", text: "/-- Title of the conjecture -/\ndef Namespace.name_statement : Prop :=\n  ∀ n : ℕ, n + 0 = n\n-- proof: proofs/File.lean Namespace.Proofs.name"},
    markdown: {kind: "markdown", text: ""}
  };

  // Saving never waits for Lean. While Lean compiles in the background, ask the
  // server every second and draw its boxes when they are ready, unless a box
  // is open for editing (that redraw happens when the editor closes).
  async function watch() {
    if (watching || !state.compiling) return;
    watching = true;
    try {
      while (state.compiling) {
        await new Promise(resolve => setTimeout(resolve, 1000));
        const latest = await api("/api/document");
        if (latest.revision !== state.revision) break;   // another edit took over
        state = latest;
      }
      if (!state.compiling) {
        draw();
        status.textContent = state.leanError ? "Saved. Lean rejected the paper (see above)" : "Saved and compiled";
      }
    } catch (problem) {
      status.textContent = "Lost contact with the PLAER server";
    } finally {
      watching = false;
    }
    watch();
  }

  async function send(request, waiting) {
    status.textContent = waiting;
    try {
      state = await api("/api/document", {...request, revision: state.revision});
      editing = null;
      draft = null;
      draw();
      status.textContent = "Saved to " + state.paperFile + (state.compiling ? ". Lean is compiling…" : "");
      watch();
      return true;
    } catch (problem) {
      status.textContent = "Not saved";
      return problem.message;
    }
  }

  // The cell being edited. Its text area is kept across redraws, so the cursor
  // stays where it is while the boxes below it update.
  let active = null;   // {index, area, original, timer, sending, queued}

  // Write the editor's text to the paper and let Lean recompute, without closing
  // the editor. Called a moment after typing stops.
  async function autosave() {
    if (!active) return;
    if (active.sending) { active.queued = true; return; }
    const text = active.area.value;
    const position = active.index === "new" ? draft.at ?? state.blocks.length : active.index;
    const request = active.index === "new"
      ? {op: "insert", index: position, kind: draft.kind, text}
      : {op: "replace", index: position, text};
    if (active.index !== "new" && state.blocks[position]?.text === text) return;
    active.sending = true;
    status.textContent = "Saving…";
    try {
      state = await api("/api/document", {...request, revision: state.revision});
      if (active.index === "new") { active.index = position; editing = position; draft = null; }
      active.problem.hidden = true;
      status.textContent = "Saved to " + state.paperFile + (state.compiling ? ". Lean is recomputing…" : "");
      draw();
      watch();
    } catch (problem) {
      status.textContent = "Not saved";
      active.problem.textContent = problem.message;
      active.problem.hidden = false;
    } finally {
      if (active) {
        active.sending = false;
        if (active.queued) { active.queued = false; autosave(); }
      }
    }
  }

  // Close the editor, after saving whatever was typed last.
  async function finish() {
    if (!active) return;
    clearTimeout(active.timer);
    await autosave();
    while (active?.sending) await new Promise(resolve => setTimeout(resolve, 50));
    active = null;
    editing = null;
    draft = null;
    draw();
  }

  function editor(block, index) {
    const box = node("div", "cell-edit");
    if (active && active.index === index) {
      // the same edit, redrawn: keep the text area, its text, cursor and focus
      const {area, problem, selection} = active;
      box.append(area, problem, active.actions);
      requestAnimationFrame(() => {
        area.focus();
        area.setSelectionRange(selection[0], selection[1]);
      });
      return box;
    }
    const area = node("textarea", "cell-editor");
    area.value = block.text;
    area.spellcheck = block.kind === "markdown";
    area.rows = Math.max(5, block.text.split("\n").length + 1);
    area.placeholder = block.kind === "lean"
      ? "Write Lean declarations. Attach proofs with: -- proof: proofs/File.lean Namespace.name"
      : "Write HTML or Markdown; use $…$ for mathematics. A <script> or <style> runs in this cell's own sandboxed frame.";
    area.setAttribute("aria-label", block.kind === "lean" ? "Lean source" : "HTML source");
    const problem = node("pre", "proof-error edit-error");
    problem.hidden = true;
    const actions = node("div", "cell-edit-actions");
    active = {index, area, problem, actions, original: block.text, timer: null, sending: false,
              queued: false, selection: [0, 0]};
    const remember = () => { if (active) active.selection = [area.selectionStart, area.selectionEnd]; };
    area.addEventListener("input", () => {
      remember();
      area.rows = Math.max(5, area.value.split("\n").length + 1);
      clearTimeout(active.timer);
      active.timer = setTimeout(autosave, 700);
    });
    area.addEventListener("keyup", remember);
    area.addEventListener("click", remember);
    area.addEventListener("keydown", event => {
      if (event.key === "Escape" || (event.key === "Enter" && (event.shiftKey || event.ctrlKey || event.metaKey))) {
        event.preventDefault();
        finish();
      }
    });
    const revert = action("Revert", () => {
      area.value = active.original;
      remember();
      clearTimeout(active.timer);
      autosave();
    }, "Undo every change made in this editor");
    actions.append(action("Done", finish), revert,
      node("span", "cell-shortcut", "Saved as you type · Esc to close"));
    box.append(area, problem, actions);
    requestAnimationFrame(() => area.focus());
    return box;
  }

  function controls(block, index) {
    const header = node("div", "cell-heading");
    header.append(node("span", "cell-kind", block.kind === "lean" ? "Lean" : "HTML"));
    const buttons = node("div", "cell-controls");
    buttons.append(action(block.kind === "lean" ? "Edit Lean" : "Edit", async () => { await finish(); editing = index; draft = null; draw(); }));
    for (const [label, offset] of [["↑", -1], ["↓", 1]]) {
      const move = action(label, () => send({op: "move", index, offset}, "Saving…").then(report),
        offset < 0 ? "Move box up" : "Move box down");
      move.disabled = index + offset < 0 || index + offset >= state.blocks.length;
      buttons.append(move);
    }
    buttons.append(action("Remove", async () => {
      const copy = {index, kind: block.kind, text: block.text};
      if (report(await send({op: "remove", index}, "Saving…"))) { removed = copy; draw(); }
    }));
    header.append(buttons);
    return header;
  }

  // Show why an edit made outside an editor was refused.
  function report(outcome) {
    if (outcome !== true) status.textContent = String(outcome).split("\n")[0].slice(0, 240);
    return outcome === true;
  }

  // Between every two cells, as in a notebook: add any kind of cell right there.
  const ADDERS = [["HTML", "markdown"], ["Definition", "definition"], ["Conjecture", "conjecture"], ["Lean", "lean"]];
  function adder(at) {
    const bar = node("div", "cell-adder");
    for (const [label, template] of ADDERS) {
      bar.append(action("+ " + label, async () => { await finish(); draft = {...TEMPLATES[template], at}; editing = "new"; draw(); },
        `Add ${label === "HTML" ? "an" : "a"} ${label} cell here`));
    }
    return bar;
  }

  function toolbar() {
    const bar = node("div", "notebook-toolbar");
    if (removed) {
      bar.append(action("Undo remove", async () => {
        const {index, kind, text} = removed;
        if (report(await send({op: "insert", index: Math.min(index, state.blocks.length), kind, text}, "Saving…"))) {
          removed = null;
          draw();
        }
      }));
    }
    bar.append(status);
    return bar;
  }

  // ── Drawing ───────────────────────────────────────────────────────────────

  function draw() {
    root.replaceChildren();
    if (live && state.leanError) root.append(node("pre", "build-error", "Lean rejected the paper:\n\n" + state.leanError));
    const draftCell = () => {
      const cell = node("section", "block editable");
      cell.append(editor(draft, "new"));
      root.append(cell);
    };
    state.blocks.forEach((block, index) => {
      if (live && draft && draft.at === index) draftCell();
      else if (live && !draft) root.append(adder(index));
      const cell = node("section", "block" + (live ? " editable" : ""));
      if (live) cell.append(controls(block, index));
      if (editing === index) {
        cell.append(editor(block, index));
        // what the paper shows for this cell, updated as Lean recomputes
        const preview = blockContent(block, index);
        preview.classList.add("cell-preview");
        cell.append(preview);
      } else {
        const content = blockContent(block, index);
        if (live && block.kind === "markdown") content.addEventListener("dblclick", async () => { await finish(); editing = index; draw(); });
        cell.append(content);
      }
      root.append(cell);
    });
    if (live && draft && draft.at >= state.blocks.length) draftCell();
    else if (live && !draft) root.append(adder(state.blocks.length));
    if (live) root.append(toolbar());
  }

  document.querySelector(".print-button").addEventListener("click", () => window.print());
  draw();
  // A copy of the page with no PLAER server behind it, opened as a file or from a
  // static host, is read-only. It says so, and how to open the paper to edit it,
  // so it is never mistaken for the paper itself.
  function readOnlyNotice() {
    const notice = node("div", "read-only-notice");
    notice.append(node("strong", "", "Read-only copy. "),
      "Boxes cannot be edited and proofs show the results of the last build. To edit this paper and check its proofs, run ",
      node("code", "", "python plaer.py open " + state.paperFile.replace(/\/Paper\.md$/, "")),
      " and open the address it prints.");
    root.before(notice);
  }
  if (/^https?:$/.test(location.protocol)) {
    api("/api/document").then(current => { state = current; live = true; draw(); watch(); }, problem => {
      // The PLAER server answers with a reason, for example that Lean rejects the
      // paper as it is on disk. A static host has no API at all.
      if (problem.fromServer) root.prepend(node("pre", "build-error", problem.message));
      else readOnlyNotice();
    });
  } else {
    readOnlyNotice();
  }
})();
