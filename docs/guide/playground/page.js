import { run as runProgram, stop as stopProgram, watch } from './runner.js';
import { editor } from './editor.js';

const output = document.getElementById('output');
const panel = document.getElementById('result');
const status = document.getElementById('status');
const run = document.getElementById('run');
const stop = document.getElementById('stop');
const example = document.getElementById('example');

const examples = {
  'Hello': `shell module main exports { main };

import { Process } from shell module standard/system;

main: () => void uses Process
main = () => {
  Process.print("hello\\n");
};
`,
  'Effects': `shell module main exports { main };

import { Process } from shell module standard/system;
import { toString } from pure module standard/number;

effect Counter {
  query current: () => integer;
  mutation add: (integer) => void;
}

work: () => integer uses Counter
work = () => {
  Counter.add(3);
  Counter.add(4);
  return Counter.current();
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

main: () => void uses Process
main = () => {
  Process.print(toString(counted()) + "\\n");
};
`,
  'Records and unions': `shell module main exports { main };

import { Process } from shell module standard/system;
import { sum, map } from pure module standard/list;
import { toString } from pure module standard/number;

type Shape = Square(number) | Circle(number);

area: Shape => number
area = shape => match shape {
  Square(side)   then side * side
  Circle(radius) then 3.14 * radius * radius
};

main: () => void uses Process
main = () => {
  shapes = [Square(2.0), Circle(1.0)];
  Process.print(toString(sum(map(shapes, area))) + "\\n");
};
`,
};

for (const name of Object.keys(examples)) example.add(new Option(name));
const saved = () => { try { return localStorage.getItem('trellis-source'); } catch { return null; } };
const source = editor(saved() ?? examples.Hello, 'Source', () => { if (!run.disabled) start(); });
source.element.dataset.file = 'main.trl';
document.getElementById('editor').append(source.element);
example.onchange = () => {
  if (examples[example.value]) source.value = examples[example.value];
};

watch(running => {
  run.disabled = running;
  stop.disabled = !running;
});

function start() {
  try { localStorage.setItem('trellis-source', source.value); } catch { /* not kept */ }
  output.textContent = '';
  panel.hidden = false;
  runProgram({ 'main.trl': source.value }, {
    status: text => { status.textContent = text; },
    output: text => { output.append(text); },
    done: text => { status.textContent = text; },
  });
}

run.onclick = start;
stop.onclick = stopProgram;
