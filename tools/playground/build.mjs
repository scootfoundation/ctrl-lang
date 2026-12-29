// Build what the playground page loads:
//   node tools/playground/build.mjs <trellisc.ll of the current compiler> <folder>
// The compiler becomes WebAssembly, the runtime an object file, and clang is
// copied beside them. Then every example on the site is compiled and run the way
// the page does it.

import fs from 'node:fs';
import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runClang } from '@yowasp/clang';
import { wasmify, clangFlags, irFlags, linkFlags } from '../../docs/guide/playground/wasmify.js';
import { compile, runProgram } from '../../docs/guide/playground/compile.js';
import { whyNot } from '../../docs/guide/playground/runnable.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.join(here, '../..');
const [compilerIr, out] = process.argv.slice(2);
const read = file => fs.readFileSync(file, 'utf8');
fs.mkdirSync(out, { recursive: true });

const sources = {
  'trellisc.ll': wasmify(read(compilerIr)),
  'runtime.c': read(path.join(root, 'runtime/trellis_runtime.c')),
};
const built = await runClang(['clang', ...clangFlags, '-c', 'runtime.c', '-o', 'runtime.o'], sources);
const runtime = built['runtime.o'];
const linked = await runClang(['clang', ...clangFlags, ...irFlags, ...linkFlags, 'trellisc.ll', 'runtime.o', '-o', 'trellisc.wasm'],
  { ...sources, 'runtime.o': runtime });
fs.writeFileSync(path.join(out, 'runtime.o'), runtime);
fs.writeFileSync(path.join(out, 'trellisc.wasm'), linked['trellisc.wasm']);

const library = {};
for (const name of fs.readdirSync(path.join(root, 'library/standard'))) {
  library['standard/' + name] = read(path.join(root, 'library/standard', name));
}
fs.writeFileSync(path.join(out, 'library.json'), JSON.stringify(library));

const modules = path.join(here, 'node_modules');
fs.cpSync(path.join(modules, '@yowasp/clang/gen'), path.join(out, 'clang'), { recursive: true });
// Trellis needs no C++, which is half of what clang comes with
execFileSync('tar', ['--delete', '--wildcards', '-f', path.join(out, 'clang/llvm-resources.tar'), '*c++*']);
fs.cpSync(path.join(modules, '@bjorn3/browser_wasi_shim/dist'), path.join(out, 'wasi'), { recursive: true });

// ---- the examples on the site

const tools = {
  compiler: await WebAssembly.compile(linked['trellisc.wasm']),
  runtime, library, runClang,
  wasi: await import('@bjorn3/browser_wasi_shim'),
};
let count = 0, failed = 0;
for (const page of fs.readdirSync(path.join(root, 'docs/guide')).filter(name => name.endsWith('.md'))) {
  const source = read(path.join(root, 'docs/guide', page));
  const blocks = [...source.matchAll(/^```(typescript|text)\n(.*?)^```$/gms)];
  const moduleName = body => body.match(/^(?:trusted )?(?:pure|state|shell) module (\w+)/)?.[1];
  // nothing but space and comments between a block and the one before it
  const follows = at => /^(?:\s|<!--[^\n]*-->)*$/.test(source.slice(blocks[at - 1].index + blocks[at - 1][0].length, blocks[at].index));
  let files = {};
  for (let at = 0; at < blocks.length; at++) {
    const [, kind, body] = blocks[at];
    if (kind !== 'typescript') continue;
    const name = moduleName(body);
    files[name + '.trl'] = body;
    if (name !== 'main') continue;
    // and the modules listed right after main
    while (blocks[at + 1]?.[1] === 'typescript' && follows(at + 1) && moduleName(blocks[at + 1][2]) !== 'main') {
      at++;
      files[moduleName(blocks[at][2]) + '.trl'] = blocks[at][2];
    }
    const program = files;
    files = {};
    if (whyNot(program)) continue;
    count++;
    const wanted = Object.values(program).join('').match(/\/\/ error: (.*)/)?.[1];
    const expected = blocks[at + 1]?.[1] === 'text' ? blocks[at + 1][2] : '';
    const result = await compile(tools, program);
    let printed = '';
    if (result.program) await runProgram(tools, result.program, text => { printed += text; });
    if (wanted ? !result.errors?.includes(wanted) : printed !== expected) {
      failed++;
      console.log(`${page}: an example printed ${JSON.stringify(printed)} ${result.errors ?? ''}`);
    }
  }
}
// calls in tail position millions deep, which `optimise` has to leave as such
for (const name of ['tail-calls/loops', 'tail-calls/bounded-memory']) {
  const folder = path.join(root, 'tests/features', name);
  const result = await compile(tools, { 'main.trl': read(path.join(folder, 'main.trl')) });
  let printed = '';
  try {
    if (result.program) await runProgram(tools, result.program, text => { printed += text; });
  } catch (error) {
    printed += error.message;
  }
  if (printed !== read(path.join(folder, 'expected.txt'))) {
    failed++;
    console.log(`${name}: ${result.errors ?? printed}`);
  }
}

console.log(`${count} examples, ${failed} problems`);
process.exit(failed ? 1 : 0);
