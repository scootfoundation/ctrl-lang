// The examples that cannot run in the browser yet, and why. Used by the docs
// pages and by tools/playground/build.mjs, which runs all the others.

export function whyNot(files) {
  const source = Object.values(files).join('\n');
  if (source.includes('module standard/browser') || source.includes('module web/app')) {
    return 'This program is a web page of its own, so it cannot run here.';
  }
  if (source.includes('external effect')) {
    return 'This program calls C, so it cannot run here.';
  }
  // pausing and working after resume need a second stack, which WebAssembly does not give
  if (/\bpause\b|\w+ = resume\(/.test(source)) {
    return 'This example cannot run in the browser yet.';
  }
  return null;
}
