// Compile and run Trellis, in a browser or in Node. `tools` holds the compiler
// (a WebAssembly module), the runtime object, the library sources, `runClang`
// and the WASI shim.

// from the same build of the site as this file: see worker.js
const { wasmify, optimise, clangFlags, irFlags, linkFlags } = await import('./wasmify.js' + new URL(import.meta.url).search);

const encode = text => new TextEncoder().encode(text);

// `files` maps names to texts; a name may have folders in it
function folder(wasi, files) {
  const entries = new Map(), inside = {};
  for (const [name, text] of Object.entries(files)) {
    const slash = name.indexOf('/');
    if (slash < 0) entries.set(name, new wasi.File(encode(text)));
    else (inside[name.slice(0, slash)] ??= {})[name.slice(slash + 1)] = text;
  }
  for (const [name, held] of Object.entries(inside)) entries.set(name, new wasi.Directory(folder(wasi, held)));
  return entries;
}

// standard output and errors, a chunk at a time
function stream(wasi, write) {
  const decoder = new TextDecoder();
  return new wasi.ConsoleStdout(bytes => write(decoder.decode(bytes, { stream: true })));
}

async function start(wasi, module, args, directories, write) {
  const host = new wasi.WASI(args, [], [
    new wasi.OpenFile(new wasi.File([])), stream(wasi, write), stream(wasi, write), ...directories,
  ], { debug: false });
  const instance = await WebAssembly.instantiate(module, { wasi_snapshot_preview1: host.wasiImport });
  return host.start(instance);
}

// `files` maps file names to sources. Gives { program } or { errors }.
export async function compile(tools, files) {
  const { wasi } = tools;
  const out = new wasi.PreopenDirectory('/out', new Map());
  let said = '';
  const status = await start(wasi, tools.compiler,
    ['trellisc', 'build', '/library', '/source', '/out/program.ll'],
    [new wasi.PreopenDirectory('/library', folder(wasi, tools.library)),
     new wasi.PreopenDirectory('/source', folder(wasi, files)), out],
    text => { said += text; });
  const written = out.dir.contents.get('program.ll');
  if (status !== 0 || !written) return { errors: said.replaceAll('/source/', '') };
  const ir = await optimise(tools.runClang, wasmify(new TextDecoder().decode(written.data)));
  const built = await tools.runClang(
    ['clang', ...clangFlags, ...irFlags, ...linkFlags, 'program.ll', 'runtime.o', '-o', 'program.wasm'],
    { 'program.ll': ir, 'runtime.o': tools.runtime });
  return { program: built['program.wasm'] };
}

export async function runProgram(tools, bytes, write) {
  const module = await WebAssembly.compile(bytes);
  return start(tools.wasi, module, ['program'], [], write);
}
