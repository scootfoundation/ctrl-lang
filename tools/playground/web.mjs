// The second half of `./trellis --web <source folder> <out folder>`: turn the IR
// the compiler wrote to <out>/app.ll into a folder a web server can serve.
// What the source folder keeps in `static/` is copied there too.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runClang } from '@yowasp/clang';
import { wasmify, clangFlags, irFlags, linkFlags } from '../../docs/guide/playground/wasmify.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.join(here, '../..');
const [source, out] = process.argv.slice(2);
const read = file => fs.readFileSync(file, 'utf8');

const files = {
  'app.ll': wasmify(read(path.join(out, 'app.ll'))),
  'runtime.c': read(path.join(root, 'runtime/trellis_runtime.c')),
};
const runtime = await runClang(['clang', ...clangFlags, '-DTRELLIS_PAGE', '-c', 'runtime.c', '-o', 'runtime.o'], files);
const built = await runClang(['clang', ...clangFlags, ...irFlags, ...linkFlags, 'app.ll', 'runtime.o', '-o', 'app.wasm'],
  { ...files, 'runtime.o': runtime['runtime.o'] });
fs.writeFileSync(path.join(out, 'app.wasm'), built['app.wasm']);
fs.rmSync(path.join(out, 'app.ll'));

for (const name of ['index.html', 'loader.js']) {
  fs.copyFileSync(path.join(root, 'web', name), path.join(out, name));
}
fs.cpSync(path.join(here, 'node_modules/@bjorn3/browser_wasi_shim/dist'), path.join(out, 'wasi'), { recursive: true });
const own = path.join(source, 'static');
if (fs.existsSync(own)) fs.cpSync(own, out, { recursive: true });
