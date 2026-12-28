// A code editor: a textarea with see-through text over the same text in colour.

import { highlight } from './highlight.js';

// Gives { element, value, focus() }. `run` is called on Ctrl or Cmd with Enter.
export function editor(source, label, run) {
  const code = document.createElement('code');
  const colours = document.createElement('pre');
  colours.setAttribute('aria-hidden', 'true');
  colours.append(code);
  const input = document.createElement('textarea');
  Object.assign(input, { spellcheck: false, autocomplete: 'off', autocapitalize: 'off', wrap: 'off' });
  input.setAttribute('aria-label', label);
  const sheet = document.createElement('div');
  sheet.className = 'code-sheet';
  sheet.append(colours, input);
  const element = document.createElement('div');
  element.className = 'code-editor highlight';
  element.append(sheet);

  // the space keeps the height of a last line that is empty
  const paint = () => { code.innerHTML = highlight(input.value) + ' '; };
  input.addEventListener('input', paint);
  input.addEventListener('keydown', event => {
    if (event.key === 'Enter' && (event.ctrlKey || event.metaKey)) {
      event.preventDefault();
      run();
    }
  });
  input.value = source;
  paint();

  return {
    element,
    get value() { return input.value; },
    set value(text) { input.value = text; paint(); },
    focus: options => input.focus(options),
  };
}
