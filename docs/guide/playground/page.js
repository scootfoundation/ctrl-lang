import { run as runProgram, stop as stopProgram, watch } from './runner.js';
import { editor } from './editor.js';

const output = document.getElementById('output');
const panel = document.getElementById('result');
const status = document.getElementById('status');
const run = document.getElementById('run');
const stop = document.getElementById('stop');
const example = document.getElementById('example');

const examples = {
  'Hello': `shell module main exports main;

import Process from shell module standard/system;

main: () => void uses Process
main = () => {
  Process.print("hello\\n");
};
`,
  'Effects': `shell module main exports main;

import Process from shell module standard/system;
import toString from pure module standard/number;

effect Counter {
  query current: () => integer;
  mutation add: (integer) => void;
}

main: () => void uses Process
main = () => {
  Process.print(toString(counted()) + "\\n");
};

counted: () => integer
counted = () => {
  mutable count = 0;
  try {
    return work();
  } handle {
    on Counter.current do () => resume(count);
    on Counter.add do n => {
      count = count + n;
      return resume();
    };
  }
};

work: () => integer uses Counter
work = () => {
  Counter.add(3);
  Counter.add(4);
  return Counter.current();
};
`,
  'Records and unions': `shell module main exports main;

import Process from shell module standard/system;
import sum, map from pure module standard/list;
import toString from pure module standard/number;

type Shape = Square(number) | Circle(number);

main: () => void uses Process
main = () => {
  shapes = [Square(2.0), Circle(1.0)];
  Process.print(toString(sum(map(shapes, area))) + "\\n");
};

area: Shape => number
area = shape => match shape {
  Square(side)   then side * side
  Circle(radius) then 3.14 * radius * radius
};
`,
};

for (const name of Object.keys(examples)) example.add(new Option(name));
const saved = () => { try { return localStorage.getItem('trellis-source'); } catch { return null; } };
// what was last run here, which may be several files
function kept() {
  const text = saved();
  if (text === null) return null;
  try { return JSON.parse(text); } catch { return { 'main.trl': text }; }
}

// an example opened from another page is carried in the address
function linked() {
  const found = location.hash.match(/^#files=(.*)$/);
  try { return found && JSON.parse(decodeURIComponent(found[1])); } catch { return null; }
}

// an editor for each file, with tabs to choose between them if there are several
let editors = {};
const place = document.getElementById('editor');
function load(files) {
  editors = {};
  const tabs = document.createElement('div');
  tabs.className = 'tabs';
  tabs.hidden = Object.keys(files).length < 2;
  place.replaceChildren(tabs);
  const show = chosen => {
    for (const [name, { element }] of Object.entries(editors)) element.hidden = name !== chosen;
    for (const tab of tabs.children) tab.setAttribute('aria-pressed', tab.textContent === chosen);
  };
  for (const [name, text] of Object.entries(files)) {
    editors[name] = editor(text.replace(/\n$/, ''), name, () => { if (!run.disabled) start(); });
    editors[name].element.dataset.file = name;
    const tab = document.createElement('button');
    Object.assign(tab, { type: 'button', textContent: name, onclick: () => show(name) });
    tabs.append(tab);
    place.append(editors[name].element);
  }
  show('main.trl' in files ? 'main.trl' : Object.keys(files)[0]);
}
load(linked() ?? kept() ?? { 'main.trl': examples.Hello });
example.onchange = () => {
  if (examples[example.value]) load({ 'main.trl': examples[example.value] });
};

watch(running => {
  run.disabled = running;
  stop.disabled = !running;
});

function start() {
  const files = Object.fromEntries(Object.entries(editors).map(([name, { value }]) => [name, value]));
  try { localStorage.setItem('trellis-source', JSON.stringify(files)); } catch { /* not kept */ }
  // from here a reload gives what was run, not what the link carried
  history.replaceState(null, '', location.pathname);
  output.textContent = '';
  panel.hidden = false;
  runProgram(files, {
    status: text => { status.textContent = text; },
    output: text => { output.append(text); },
    done: text => { status.textContent = text; },
  });
}

run.onclick = start;
stop.onclick = stopProgram;
