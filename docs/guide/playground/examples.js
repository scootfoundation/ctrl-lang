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

// The source as coloured HTML, with a button for each value that can be changed
// and a note above each line that a `<!-- note: «text on the line» words -->`
// comment picks out. A note is drawn by the style sheet, so it is not part of the
// code that runs.
function colour(block, source) {
  const marks = [];
  for (const comment of comments(block)) {
    const [, on, note] = comment.match(/^\s*note: «(.*?)» (.*?)\s*$/) ?? [];
    if (note !== undefined) {
      const found = source.indexOf(on);
      if (found < 0) continue;
      const at = source.lastIndexOf('\n', found) + 1;
      const made = element('span', { className: 'note' });
      made.dataset.note = note;
      made.style.marginLeft = `${source.slice(at).match(/^ */)[0].length}ch`;
      marks.push({ at, length: 0, html: made.outerHTML });
      continue;
    }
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

function addControls(modules) {
  // a program of several files says which is which
  if (modules.length > 1) for (const { block } of modules) block.classList.add('named');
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
    editors = modules.map(({ name, block }) => {
      const source = sources[name + '.trl'].replace(/\n$/, '');
      const made = editor(source, name + '.trl', () => { if (!runButton.disabled) start(); });
      made.element.dataset.file = name + '.trl';
      block.hidden = true;
      block.after(made.element);
      return made;
    });
    editButton.hidden = true;
    resetButton.hidden = false;
    editors[editors.length - 1].focus({ preventScroll: true });
  });
  const resetButton = button('Reset', () => {
    for (const made of editors ?? []) made.element.remove();
    editors = undefined;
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

// the theme's highlighter does not know Trellis
for (const code of document.querySelectorAll('div.language-typescript code')) {
  code.innerHTML = colour(code.closest('div.language-typescript'), code.textContent);
  const name = code.textContent.match(/^(?:trusted )?(?:pure|state|shell) module (\w+)/)?.[1];
  if (name) code.closest('div.language-typescript').dataset.file = `${name}.trl`;
}

let modules = [];
for (const block of document.querySelectorAll('div.language-typescript')) {
  const name = block.textContent.match(/^(?:trusted )?(?:pure|state|shell) module (\w+)/)?.[1];
  if (!name) continue;
  modules.push({ name, block });
  if (name !== 'main') continue;
  addControls(modules);
  modules = [];
}
