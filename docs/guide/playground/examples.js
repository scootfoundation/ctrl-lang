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

function addControls(modules) {
  const last = modules[modules.length - 1].block;
  const originals = Object.fromEntries(modules.map(({ name, block }) => [name + '.trl', block.textContent]));
  const reason = whyNot(originals);
  if (reason) {
    last.after(element('p', { className: 'trellis-note', textContent: reason }));
    return;
  }

  let editors;   // one for each module, while editing
  const files = () => editors
    ? Object.fromEntries(modules.map(({ name }, at) => [name + '.trl', editors[at].value]))
    : originals;

  const output = element('pre', { className: 'trellis-output', hidden: true });
  const status = element('span', { className: 'trellis-status' });
  status.setAttribute('role', 'status');

  const start = () => {
    output.textContent = '';
    output.hidden = true;
    stopButton.hidden = false;
    run(files(), {
      status: text => { status.textContent = text; },
      output: text => { output.hidden = false; output.append(text); },
      done: text => { status.textContent = text; stopButton.hidden = true; },
    });
  };
  const runButton = button('Run', start);
  runButton.className = 'primary';
  runButtons.push(runButton);
  const stopButton = button('Stop', stop);
  stopButton.hidden = true;

  const editButton = button('Edit', () => {
    editors = modules.map(({ name, block }) => {
      const source = originals[name + '.trl'].replace(/\n$/, '');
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
    for (const made of editors) made.element.remove();
    editors = undefined;
    for (const { block } of modules) block.hidden = false;
    output.hidden = true;
    status.textContent = '';
    editButton.hidden = false;
    resetButton.hidden = true;
  });
  resetButton.hidden = true;

  const bar = element('div', { className: 'trellis-bar' }, runButton, stopButton, editButton, resetButton, status);
  // after the last block, and so after its editor too
  last.after(bar, output);
}

// the theme's highlighter does not know Trellis
for (const code of document.querySelectorAll('div.language-typescript code')) {
  code.innerHTML = highlight(code.textContent);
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
