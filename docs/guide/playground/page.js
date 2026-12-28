const source = document.getElementById('source');
const output = document.getElementById('output');
const status = document.getElementById('status');
const run = document.getElementById('run');
const stop = document.getElementById('stop');
const example = document.getElementById('example');

const examples = {
  'Hello': `shell module main exports { main };

import { Process } from module system;

main: () => void uses Process
main = () => {
  Process.print("hello\\n");
};
`,
  'Effects': `shell module main exports { main };

import { Process } from module system;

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

import { Process } from module system;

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
const saved = () => { try { return localStorage.getItem('ctrl-source'); } catch { return null; } };
source.value = saved() ?? examples.Hello;
example.onchange = () => {
  if (examples[example.value]) source.value = examples[example.value];
};

let worker;

function finish(text) {
  status.textContent = text;
  run.disabled = false;
  stop.disabled = true;
}

function start() {
  try { localStorage.setItem('ctrl-source', source.value); } catch { /* not kept */ }
  output.textContent = '';
  run.disabled = true;
  stop.disabled = false;
  worker ??= new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
  worker.onmessage = ({ data }) => {
    if (data.kind === 'status') status.textContent = data.text;
    else if (data.kind === 'output') {
      // a program that prints for ever must not fill the page
      if (output.textContent.length < 100000) output.textContent += data.text;
    } else if (data.kind === 'failed') {
      output.textContent += data.text;
      finish('Failed');
    } else finish(data.text);
  };
  worker.onerror = event => {
    worker = undefined;
    finish('Could not start: ' + (event.message || 'this browser may be too old'));
  };
  worker.postMessage({ files: { 'main.ctrl': source.value } });
}

run.onclick = start;
stop.onclick = () => {
  worker.terminate();
  worker = undefined;
  finish('Stopped');
};
source.addEventListener('keydown', event => {
  if (event.key === 'Enter' && (event.ctrlKey || event.metaKey) && !run.disabled) start();
});
