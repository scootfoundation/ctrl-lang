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

// LLVM's optimiser turns a function's returns into one, which leaves a call in
// tail position jumping to it. WebAssembly only has a tail call where the return
// follows the call, so give each such jump a return of its own again. Without
// this a browser runs out of stack.
export function retail(ir) {
  return ir.split(/^(?=define )/m).map(retailFunction).join('');
}

function retailFunction(text) {
  if (!text.startsWith('define ')) return text;
  const end = text.indexOf('\n}\n');
  const [first, ...lines] = text.slice(0, end).split('\n');
  let blocks = [{ label: null, lines: [] }];
  for (const line of lines) {
    const label = line.match(/^("[^"]*"|[\w.$-]+):/);
    if (label) blocks.push({ label: label[1], head: line, lines: [] });
    else if (line.trim()) blocks.at(-1).lines.push(line);
  }
  for (const exit of blocks.slice(1)) {
    // a block that only chooses what to return
    const ret = exit.lines.at(-1)?.match(/^\s*ret (?:void$|(.+) (\S+)$)/);
    const phis = exit.lines.slice(0, -1).map(line => line.match(/^\s*(\S+) = phi (.+?) (\[ .*)$/));
    if (!ret || phis.includes(null)) continue;
    const [, type, value] = ret;
    const jumps = new RegExp(`label %${exit.label.replace(/[.$"]/g, '\\$&')}(?![\\w.$-])`);
    const choices = phis.map(([, name, type, rest]) => ({
      name, type,
      from: new Map([...rest.matchAll(/\[ (.+?), %("[^"]*"|[\w.$-]+) \]/g)].map(m => [m[2], m[1]])),
    }));
    let left = 0, moved = 0;
    for (const block of blocks) {
      if (!block.lines.some(line => jumps.test(line))) continue;
      if (block.lines.at(-1).trim() !== `br label %${exit.label}`
          || !/^\s*(\S+ = )?tail call /.test(block.lines.at(-2) ?? '')) {
        left++;
        continue;
      }
      const chosen = choices.find(choice => choice.name === value);
      const given = chosen ? chosen.from.get(block.label) : value;
      block.lines[block.lines.length - 1] = type ? `  ret ${type} ${given}` : '  ret void';
      for (const choice of choices) choice.from.delete(block.label);
      moved++;
    }
    if (moved === 0) continue;
    if (left === 0) blocks = blocks.filter(block => block !== exit);
    else exit.lines = [...choices.map(({ name, type, from }) => `  ${name} = phi ${type} `
      + [...from].map(([label, value]) => `[ ${value}, %${label} ]`).join(', ')), exit.lines.at(-1)];
  }
  const body = blocks.flatMap(block => block.label === null ? block.lines : ['', block.head, ...block.lines]);
  return [first, ...body].join('\n') + text.slice(end);
}

// what clang is told, both for the runtime and for a program
export const clangFlags = ['--target=wasm32-wasip1', '-O2', '-msimd128', '-mtail-call', '-Wno-override-module'];
export const linkFlags = ['-Wl,-z,stack-size=8388608'];
// for IR that has been through `optimise`, so that nothing undoes `retail`
export const irFlags = ['-Xclang', '-disable-llvm-passes'];

// A program's IR, as `wasmify` left it, optimised and with its tail calls kept.
export async function optimise(runClang, ir) {
  const built = await runClang(['clang', ...clangFlags, '-S', '-emit-llvm', 'in.ll', '-o', 'out.ll'], { 'in.ll': ir });
  const out = built['out.ll'];
  return retail(typeof out === 'string' ? out : new TextDecoder().decode(out));
}
