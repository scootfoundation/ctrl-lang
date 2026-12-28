// Runs a Trellis program built with `./trellis --web`. It supplies the `Page`
// operations: showing a page, waiting for what happens next, fetching and
// keeping text. Waiting needs JSPI, which lets WebAssembly pause in place.

import * as wasi from './wasi/index.js';

const app = document.getElementById('app');
const problem = document.getElementById('problem');
const encoder = new TextEncoder(), decoder = new TextDecoder();

// what has happened and not been asked for yet
const events = [];
let wake = null;
function happened(...parts) {
  events.push(parts);
  wake?.();
}
app.addEventListener('click', event => {
  const target = event.target.closest('[data-click]');
  if (!target) return;
  // stopping the click would also stop a box from being ticked
  if (!event.target.closest('input[type=checkbox], input[type=radio], label')) event.preventDefault();
  happened('click', target.dataset.click, '');
});
// the program's page stays, so a form never loads another
app.addEventListener('submit', event => {
  event.preventDefault();
  const name = event.target.dataset.submit;
  if (name !== undefined) happened('click', name, '');
});
app.addEventListener('input', event => {
  const name = event.target.dataset.input;
  if (name !== undefined) happened('input', name, event.target.value);
});
app.addEventListener('change', event => {
  const name = event.target.dataset.check;
  if (name !== undefined) happened('input', name, String(event.target.checked));
});
// Keys that type nothing have names longer than one character. What is typed
// comes as `input`, and holding a modifier alone says nothing.
const modifiers = ['Shift', 'Control', 'Alt', 'AltGraph', 'Meta', 'CapsLock', 'Dead', 'Process', 'Unidentified'];
app.addEventListener('keydown', event => {
  const target = event.target.closest('[data-keys]');
  if (!target || event.isComposing || event.key.length === 1 || modifiers.includes(event.key)) return;
  happened('input', target.dataset.keys, event.key);
});

// The address is what comes after the `#`, so that any server can serve every
// one of them. Links to `#…`, the back button and `Page.go` all change it.
function address() {
  // a `%` that stands for itself must not stop the rest being read
  return location.hash.slice(1).replace(/(%[0-9a-f]{2})+/gi, run => {
    try { return decodeURIComponent(run); } catch { return run; }
  });
}
addEventListener('hashchange', () => happened('moved', address(), ''));

// Change what is on the page into what is wanted, keeping the elements that
// stay, so that typing is not interrupted. An element with `data-key` is matched
// by its key, and everything else by its place among the rest.
const keyOf = node => node.nodeType === Node.ELEMENT_NODE ? node.getAttribute('data-key') : null;

// which of the nodes shown each wanted node takes over, if any
function matched(old, fresh) {
  const keyed = new Map(), rest = [];
  for (const node of old) {
    const key = keyOf(node);
    if (key === null) rest.push(node);
    else if (!keyed.has(key)) keyed.set(key, node);
  }
  let at = 0;
  return fresh.map(next => {
    const key = keyOf(next);
    let now;
    if (key === null) now = rest[at++];
    else {
      now = keyed.get(key);
      keyed.delete(key);
    }
    return now && now.nodeName === next.nodeName ? now : null;
  });
}

function update(shown, wanted) {
  const old = [...shown.childNodes], fresh = [...wanted.childNodes];
  const kept = matched(old, fresh);
  // what goes is removed first, so that what stays need not move to close a gap
  const staying = new Set(kept);
  for (const node of old) if (!staying.has(node)) node.remove();
  fresh.forEach((next, at) => {
    const now = kept[at];
    const node = now ?? next;
    if (shown.childNodes[at] !== node) shown.insertBefore(node, shown.childNodes[at] ?? null);
    if (now) patch(now, next);
  });
}

function patch(now, next) {
  if (now.nodeType !== Node.ELEMENT_NODE) {
    if (now.nodeValue !== next.nodeValue) now.nodeValue = next.nodeValue;
    return;
  }
  // a box whose ticking the program decides, or has decided
  const ticked = now.nodeName === 'INPUT'
    && (now.hasAttribute('checked') || next.hasAttribute('checked') || next.hasAttribute('data-check'));
  for (const { name } of [...now.attributes]) {
    if (!next.hasAttribute(name)) now.removeAttribute(name);
  }
  for (const { name, value } of next.attributes) {
    if (now.getAttribute(name) !== value) now.setAttribute(name, value);
    if (name === 'value' && now.value !== value) now.value = value;
  }
  if (ticked) now.checked = next.hasAttribute('checked');
  update(now, next);
}

// moving an element takes the focus from it, so it is given back
function change(wanted) {
  const focused = document.activeElement;
  update(app, wanted);
  if (focused !== document.activeElement && app.contains(focused)) focused.focus({ preventScroll: true });
}

let memory;
const text = (at, length) => decoder.decode(new Uint8Array(memory.buffer, at, length));
// the strings the program is about to copy out
let parts = [];
const give = strings => { parts = strings.map(string => encoder.encode(string)); };
const store = 'trellis:' + location.pathname + ':';

const page = {
  put(at, length) {
    // a click or typing not asked for yet was made on the page being replaced,
    // and what it names may stand for something else on the new one
    for (let i = events.length - 1; i >= 0; i--) {
      if (events[i][0] === 'click' || events[i][0] === 'input') events.splice(i, 1);
    }
    const wanted = document.createElement('template');
    wanted.innerHTML = text(at, length);
    change(wanted.content);
  },
  wait: new WebAssembly.Suspending(async () => {
    while (!events.length) await new Promise(resolve => { wake = resolve; });
    give(events.shift());
    return parts.length;
  }),
  length: at => parts[at].length,
  copy: (at, to) => new Uint8Array(memory.buffer).set(parts[at], to),
  fetch(tagAt, tagLength, urlAt, urlLength) {
    const tag = text(tagAt, tagLength);
    fetch(text(urlAt, urlLength))
      .then(async reply => happened(reply.ok ? 'reply' : 'failed', tag, reply.ok ? await reply.text() : ''))
      .catch(() => happened('failed', tag, ''));
  },
  keep(nameAt, nameLength, valueAt, valueLength) {
    // storage can be full or turned off; the program carries on without it
    try { localStorage.setItem(store + text(nameAt, nameLength), text(valueAt, valueLength)); } catch {}
  },
  kept(nameAt, nameLength) {
    let found = null;
    try { found = localStorage.getItem(store + text(nameAt, nameLength)); } catch {}
    if (found === null) return 0;
    give([found]);
    return 1;
  },
  address() { give([address()]); },
  go(at, length) { location.hash = encodeURI(text(at, length)); },
};

async function start() {
  if (!WebAssembly.Suspending) throw new Error('This browser cannot run the app: it has no JSPI.');
  const output = wasi.ConsoleStdout.lineBuffered(line => { problem.textContent += line + '\n'; });
  const host = new wasi.WASI(['app'], [], [new wasi.OpenFile(new wasi.File([])), output, output], { debug: false });
  // the page names the build it is from, as loader.js?v=<build>
  const { instance } = await WebAssembly.instantiateStreaming(fetch('./app.wasm' + new URL(import.meta.url).search),
    { wasi_snapshot_preview1: host.wasiImport, page });
  memory = instance.exports.memory;
  host.inst = instance;
  try {
    await WebAssembly.promising(instance.exports._start)();
  } catch (error) {
    if (!(error instanceof wasi.WASIProcExit)) throw error;
  }
}

start().catch(error => { problem.textContent += error.message + '\n'; });
