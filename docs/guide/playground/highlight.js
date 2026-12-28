// Colour ctrl source, for the examples and the editors alike. The words are
// those of docs/grammar.md.

const keywords = new Set(('module exports import from type external effect query mutation pause once where is ' +
  'final uses try handle resume mutable on do if else match then return using trusted').split(' '));
const types = new Set('number integer boolean string void never'.split(' '));

const tokens = /(\/\/.*)|("(?:\\.|[^"\\\n])*"?|`(?:\\.|[^`\\])*`?)|\b(\d+(?:\.\d+)?)\b|\b(?:(pure(?=\s+module\b)|state(?=\s+module\b)|shell(?=\s+module\b)|scope(?=\s*\{)|spawn(?=\s+[A-Za-z]))|(true|false)\b|([A-Z][A-Za-z0-9]*)|([a-z][A-Za-z0-9]*))/g;

const escape = text => text.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');

// The source as HTML, with the class names the stylesheet colours.
export function highlight(source) {
  let html = '', done = 0;
  for (const found of source.matchAll(tokens)) {
    const [text, comment, string, number, role, constant, capital, word] = found;
    const kind = comment ? 'c1' : string ? 's' : number ? 'mi' : role || keywords.has(word) ? 'k'
      : constant ? 'mi' : capital || types.has(word) ? 'kt' : null;
    if (!kind) continue;
    html += escape(source.slice(done, found.index)) + `<span class="${kind}">${escape(text)}</span>`;
    done = found.index + text.length;
  }
  return html + escape(source.slice(done));
}
