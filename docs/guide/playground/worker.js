// Runs off the page's thread, so that a program that never ends can be stopped.

import { runClang } from './clang/bundle.js';
import * as wasi from './wasi/index.js';

// The page asks for this file as worker.js?v=<build>. What changes between builds
// is loaded with the same ending, so that a browser never mixes two of them.
const build = new URL(import.meta.url).search;

let loading;

async function load() {
  const get = async url => {
    const response = await fetch(new URL(url + build, import.meta.url));
    if (!response.ok) throw new Error(`could not load ${url}: ${response.status}`);
    return response;
  };
  const [{ compile, runProgram }, compiler, runtime, library] = await Promise.all([
    import('./compile.js' + build),
    get('./trellisc.wasm').then(r => r.arrayBuffer()).then(b => WebAssembly.compile(b)),
    get('./runtime.o').then(r => r.arrayBuffer()).then(b => new Uint8Array(b)),
    get('./library.json').then(r => r.json()),
  ]);
  // say how much of clang has arrived
  const clang = (args, files) => runClang(args, files, {
    fetchProgress: ({ doneLength, totalLength }) => {
      const percent = Math.floor(100 * doneLength / totalLength);
      if (percent < 100) self.postMessage({ kind: 'status', text: `Loading clang: ${percent}%` });
    },
  });
  return { compile, runProgram, compiler, runtime, library, runClang: clang, wasi };
}

self.onmessage = async ({ data }) => {
  const say = (kind, text) => self.postMessage({ kind, text });
  try {
    say('status', loading ? 'Compiling…' : 'Loading the compiler. The first time takes a while…');
    loading ??= load();
    const tools = await loading;
    say('status', 'Compiling…');
    const result = await tools.compile(tools, data.files);
    if (!result.program) return say('failed', result.errors);
    say('status', 'Running…');
    const status = await tools.runProgram(tools, result.program, text => say('output', text));
    say('done', status ? `Ended with status ${status}` : 'Done');
  } catch (error) {
    loading = undefined;
    const deep = error instanceof RangeError ? 'The program recursed too deeply for the browser. ' : '';
    say('failed', deep + (error.message ?? String(error)));
  }
};
