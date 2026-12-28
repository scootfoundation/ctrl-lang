// The one worker a page runs programs in. It is kept between runs, so that the
// compiler is only loaded once.

// the build of the site this page is from, which the worker's files must be from too
const build = new URL(import.meta.url).search;

let worker;
let current;   // what to tell about the program that is running
const watchers = [];

// call `watcher` with whether a program is running, whenever that changes
export function watch(watcher) { watchers.push(watcher); }

function finish(text) {
  const done = current;
  current = undefined;
  for (const watcher of watchers) watcher(false);
  done?.done(text);
}

// `files` maps file names to sources. `on` has status(text), output(text) and
// done(text). Only one program runs at a time.
export function run(files, on) {
  if (current) return;
  let room = 100000;   // a program that prints for ever must not fill the page
  current = on;
  for (const watcher of watchers) watcher(true);
  worker ??= new Worker(new URL('./worker.js' + build, import.meta.url), { type: 'module' });
  worker.onmessage = ({ data }) => {
    if (data.kind === 'status') return current?.status(data.text);
    if (data.kind === 'done') return finish(data.text);
    if (room > 0) current?.output(data.text.slice(0, room));
    room -= data.text.length;
    if (data.kind === 'failed') finish('Failed');
  };
  worker.onerror = event => {
    worker = undefined;
    finish('Could not start: ' + (event.message || 'this browser may be too old'));
  };
  worker.postMessage({ files });
}

export function stop() {
  if (!current) return;
  worker.terminate();
  worker = undefined;
  finish('Stopped');
}
