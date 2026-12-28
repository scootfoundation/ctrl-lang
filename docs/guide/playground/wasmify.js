// Change the compiler's LLVM IR, which is written for x86-64, into what
// WebAssembly accepts. It has no `tailcc`, so calls in tail position are only
// marked `tail`, which the tail-call feature honours. A function's address
// cannot fill 64 bits of a constant, so it is written as a pointer and padding.

// split a constant's elements at the commas outside brackets
function elements(text) {
  const found = [];
  let depth = 0, start = 0;
  for (let i = 0; i < text.length; i++) {
    if (text[i] === '(') depth++;
    if (text[i] === ')') depth--;
    if (text[i] === ',' && depth === 0) {
      found.push(text.slice(start, i).trim());
      start = i + 1;
    }
  }
  found.push(text.slice(start).trim());
  return found;
}

export function wasmify(ir) {
  return ir.split('\n').map(line => {
    if (line.startsWith('@"str.')) return line;   // the text of a string
    const cell = line.match(/^(@.+?) = private constant \[\d+ x i64\] \[(.*)\]$/);
    if (cell && cell[2].includes('ptrtoint (')) {
      const items = elements(cell[2]).flatMap(item => {
        const address = item.match(/^i64 ptrtoint \((ptr .+) to i64\)$/);
        return address ? [['ptr', address[1]], ['i32', 'i32 0']] : [['i64', item]];
      });
      const types = items.map(item => item[0]).join(', ');
      const values = items.map(item => item[1]).join(', ');
      return `${cell[1]} = private constant <{ ${types} }> <{ ${values} }>, align 8`;
    }
    return line.replaceAll('tailcc ', '').replaceAll('musttail ', 'tail ');
  }).join('\n');
}

// what clang is told, both for the runtime and for a program
export const clangFlags = ['--target=wasm32-wasip1', '-O1', '-mtail-call', '-Wno-override-module'];
export const linkFlags = ['-Wl,-z,stack-size=8388608'];
// For a program's IR. LLVM's optimiser gathers a function's returns into one,
// after which the WebAssembly backend no longer sees its tail calls, and a
// browser runs out of stack. Without those passes the calls stay where they are.
export const irFlags = ['-Xclang', '-disable-llvm-passes'];
