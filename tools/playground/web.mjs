// The second half of `./trellis --web <source folder> <out folder>`: turn the IR
// the compiler wrote to <out>/app.ll into a folder a web server can serve.
// What the source folder keeps in `static/` is copied there too.

import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runClang } from '@yowasp/clang';
import { wasmify, optimise, clangFlags, irFlags, linkFlags } from '../../docs/guide/playground/wasmify.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.join(here, '../..');
const [source, out] = process.argv.slice(2);
const read = file => fs.readFileSync(file, 'utf8');

const files = {
  'app.ll': wasmify(read(path.join(out, 'app.ll'))),
  'runtime.c': read(path.join(root, 'runtime/trellis_runtime.c')),
};
const runtime = await runClang(['clang', ...clangFlags, '-DTRELLIS_PAGE', '-c', 'runtime.c', '-o', 'runtime.o'], files);
files['app.ll'] = await optimise(runClang, files['app.ll']);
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

// A browser may keep these files for a while. The page asks for the loader, and
// the loader for the program, by what is in them, so that it never mixes builds.
const page = path.join(out, 'index.html');
const hash = createHash('sha256');
for (const name of ['app.wasm', 'loader.js']) hash.update(fs.readFileSync(path.join(out, name)));
fs.writeFileSync(page, read(page).replace('src="./loader.js"', `src="./loader.js?v=${hash.digest('hex').slice(0, 12)}"`));
