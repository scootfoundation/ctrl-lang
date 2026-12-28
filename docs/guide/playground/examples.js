// Make the examples on a docs page runnable. As in tools/check_docs.py, code
// blocks gather until the `main` module, which makes a program.

import { run, stop, watch } from './runner.js';
import { whyNot } from './runnable.js';
import { highlight } from './highlight.js';
import { editor } from './editor.js';

const runButtons = [];
watch(running => { for (const button of runButtons) button.disabled = running; });

function element(tag, properties, ...children) {
  const made = Object.assign(document.createElement(tag), properties);
  made.append(...children);
  return made;
}

const button = (label, onclick) => element('button', { type: 'button', textContent: label, onclick });

// `<!-- vary: Counter.add(«3|1|8») -->` before a block makes that 3 a button
// which steps through the values. The first is the one in the source.
const comments = block => {
  const found = [];
  for (let node = block.previousSibling; node && (node.nodeType === 8 || !node.textContent.trim()); node = node.previousSibling) {
    if (node.nodeType === 8) found.unshift(node.data);
  }
  return found;
};

// The source as coloured HTML, with a button for each value that can be changed.
function colour(block, source) {
  const marks = [];
  for (const comment of comments(block)) {
    const [, before, choices, after] = comment.match(/^\s*vary: (.*?)«(.*)»(.*?)\s*$/) ?? [];
    if (choices === undefined) continue;
    const values = choices.split('|');
    const at = source.indexOf(before + values[0] + after);
    if (at < 0) continue;
    const knob = element('button', { type: 'button', className: 'knob', textContent: values[0] });
    knob.dataset.values = JSON.stringify(values);
    // an empty choice has nothing to click, so the style sheet shows what it adds
    knob.dataset.add = '+ ' + values.find(value => value).trim();
    knob.setAttribute('aria-label', 'Change ' + (values[0] || knob.dataset.add));
    marks.push({ at: at + before.length, length: values[0].length, html: knob.outerHTML });
  }
  let html = '', done = 0;
  for (const mark of marks.sort((a, b) => a.at - b.at)) {
    html += highlight(source.slice(done, mark.at)) + mark.html;
    done = mark.at + mark.length;
  }
  return html + highlight(source.slice(done));
}

// the place in an element's text that is `at` characters in
function place(within, at) {
  const texts = document.createTreeWalker(within, NodeFilter.SHOW_TEXT);
  for (let node; (node = texts.nextNode()); at -= node.length) {
    if (at <= node.length) return [node, at];
  }
}

// one note at a time, over everything, as code blocks clip what is inside them
const tip = element('div', { className: 'tip', id: 'tip', hidden: true });
tip.setAttribute('role', 'tooltip');
document.body.append(tip);
let noted;
function hide() {
  noted?.removeAttribute('aria-describedby');
  noted = undefined;
  tip.hidden = true;
}
function show(on) {
  hide();
  noted = on;
  on.setAttribute('aria-describedby', 'tip');
  tip.textContent = on.dataset.note;
  tip.hidden = false;
  const at = on.getClientRects()[0], above = at.top - tip.offsetHeight - 8;
  tip.style.left = `${Math.max(8, Math.min(at.left, document.documentElement.clientWidth - tip.offsetWidth - 8))}px`;
  tip.style.top = `${above > 8 ? above : at.bottom + 8}px`;
}
addEventListener('scroll', hide, { capture: true, passive: true });
addEventListener('keydown', event => { if (event.key === 'Escape') hide(); });

// `<!-- note: «text on a line» words -->` before a block outlines that text and
// shows the words when it is pointed at, focused or tapped.
function annotate(block, code) {
  for (const comment of comments(block)) {
    const [, on, note] = comment.match(/^\s*note: «(.*?)» (.*?)\s*$/) ?? [];
    const at = note === undefined ? -1 : code.textContent.indexOf(on);
    if (at < 0) continue;
    const range = document.createRange();
    range.setStart(...place(code, at));
    range.setEnd(...place(code, at + on.length));
    const made = element('span', { className: 'noted', tabIndex: 0 });
    made.dataset.note = note;
    made.append(range.extractContents());
    range.insertNode(made);
    made.onpointerenter = made.onfocus = made.onclick = () => show(made);
    made.onpointerleave = made.onblur = hide;
  }
}

// A file's name, above it, which folds it away. A file with nothing pointed out,
// beside one that has something, starts folded.
function fold(modules) {
  const marked = block => block.querySelector('.noted');
  const some = modules.some(({ block }) => marked(block));
  for (const module of modules) {
    const { name, block } = module;
    const head = button(`${name}.trl`, () => set(!module.folded));
    head.className = 'file';
    function set(folded) {
      module.folded = folded;
      head.setAttribute('aria-expanded', !folded);
      block.classList.toggle('folded', folded);
      module.editor?.classList.toggle('folded', folded);
    }
    block.before(head);
    set(some && !marked(block));
  }
}

function addControls(modules) {
  // a program of several files says which is which
  if (modules.length > 1) fold(modules);
  const last = modules[modules.length - 1].block;
  // the source on the page, with whatever has been changed by its buttons
  const shown = () => Object.fromEntries(modules.map(({ name, block }) => [name + '.trl', block.textContent]));
  const reason = whyNot(shown());
  if (reason) {
    last.after(element('p', { className: 'trellis-note', textContent: reason }));
    return;
  }

  let editors;   // one for each module, while editing
  const files = () => editors
    ? Object.fromEntries(modules.map(({ name }, at) => [name + '.trl', editors[at].value]))
    : shown();

  const output = element('pre', { className: 'trellis-output', hidden: true });
  const status = element('span', { className: 'trellis-status' });
  status.setAttribute('role', 'status');

  // the output the page was written with, which is wrong once a value changes
  const written = last.nextElementSibling?.matches('div.language-text') ? last.nextElementSibling : null;
  let again = false;   // a value changed while a program was running
  // tells a drawing of this example that its source is different
  const changed = () => { for (const { block } of modules) block.dispatchEvent(new CustomEvent('trellis:change')); };

  const start = () => {
    output.textContent = '';
    output.hidden = true;
    output.classList.remove('failed');
    stopButton.hidden = false;
    run(files(), {
      status: text => { status.textContent = text; },
      output: text => { output.hidden = false; output.append(text); },
      done: text => {
        status.textContent = text;
        stopButton.hidden = true;
        output.classList.toggle('failed', text === 'Failed');
        // after the runner has finished telling everyone that it is free
        if (again) { again = false; queueMicrotask(start); }
      },
    });
  };

  const knobs = modules.flatMap(({ block }) => [...block.querySelectorAll('.knob')]);
  for (const knob of knobs) {
    knob.onclick = () => {
      const values = JSON.parse(knob.dataset.values);
      knob.textContent = values[(values.indexOf(knob.textContent) + 1) % values.length];
      changed();
      if (written) written.hidden = true;
      if (stopButton.hidden && runButton.disabled) status.textContent = 'Another example is running.';
      else if (runButton.disabled) again = true;
      else start();
    };
  }
  const runButton = button('Run', start);
  runButton.className = 'primary';
  runButtons.push(runButton);
  const stopButton = button('Stop', stop);
  stopButton.hidden = true;

  const editButton = button('Edit', () => {
    const sources = shown();
    editors = modules.map(module => {
      const { name, block } = module;
      const source = sources[name + '.trl'].replace(/\n$/, '');
      const made = editor(source, name + '.trl', () => { if (!runButton.disabled) start(); });
      made.element.dataset.file = name + '.trl';
      module.editor = made.element;
      made.element.classList.toggle('folded', Boolean(module.folded));
      block.hidden = true;
      block.after(made.element);
      return made;
    });
    editButton.hidden = true;
    resetButton.hidden = false;
    const main = modules.findIndex(({ name }) => name === 'main');
    if (!modules[main].folded) editors[main].focus({ preventScroll: true });
  });
  const resetButton = button('Reset', () => {
    for (const made of editors ?? []) made.element.remove();
    editors = undefined;
    for (const module of modules) module.editor = undefined;
    for (const { block } of modules) block.hidden = false;
    for (const knob of knobs) knob.textContent = JSON.parse(knob.dataset.values)[0];
    changed();
    if (written) written.hidden = false;
    output.hidden = true;
    status.textContent = '';
    editButton.hidden = false;
    resetButton.hidden = true;
  });
  resetButton.hidden = true;
  if (knobs.length) {
    for (const knob of knobs) knob.addEventListener('click', () => { resetButton.hidden = false; });
    status.textContent = 'Click a boxed value to change it.';
  }

  const bar = element('div', { className: 'trellis-bar' }, runButton, stopButton, editButton, resetButton, status);
  // after the last block, and so after its editor too
  last.after(bar, output);
}

const moduleName = block => block.textContent.match(/^(?:trusted )?(?:pure|state|shell) module (\w+)/)?.[1];

// the theme's highlighter does not know Trellis
for (const code of document.querySelectorAll('div.language-typescript code')) {
  const block = code.closest('div.language-typescript');
  code.innerHTML = colour(block, code.textContent);
  annotate(block, code);
  const name = moduleName(block);
  if (name) block.dataset.file = `${name}.trl`;
}

// a program is main, the modules before it and those right after it
const blocks = [...document.querySelectorAll('div.language-typescript')];
let modules = [];
for (let at = 0; at < blocks.length; at++) {
  const name = moduleName(blocks[at]);
  if (!name) continue;
  modules.push({ name, block: blocks[at] });
  if (name !== 'main') continue;
  for (let next; (next = blocks[at + 1]) && next === blocks[at].nextElementSibling && moduleName(next) !== 'main'; at++) {
    modules.push({ name: moduleName(next), block: next });
  }
  addControls(modules);
  modules = [];
}
