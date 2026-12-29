// Colour Trellis source, for the examples and the editors alike. The words are
// those of docs/grammar.md.

const keywords = new Set(('module exports import from type external effect query mutation pause once where is ' +
  'final uses try handle resume mutable on do if else match then return using trusted').split(' '));
const types = new Set('number single integer boolean string void never'.split(' '));

const tokens = /(\/\/.*)|("(?:\\.|[^"\\\n])*"?|`(?:\\.|[^`\\])*`?)|\b(\d+(?:\.\d+)?)\b|\b(?:(pure(?=\s+module\b)|state(?=\s+module\b)|shell(?=\s+module\b)|spawn(?=\s+[A-Za-z]))|(true|false)\b|([A-Z][A-Za-z0-9]*)|([a-z][A-Za-z0-9]*))/g;

const escape = text => text.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');

const span = (kind, text) => `<span class="${kind}">${escape(text)}</span>`;

// the name in a top-level type line, and in the definition under it
const declares = (source, at, name) => (at === 0 || source[at - 1] === '\n')
  && /^(?:<[^>\n]*>)?\s*[:=](?!=)/.test(source.slice(at + name.length));

// inside an html block: tags, attributes, strings, values in braces and words
const markup = /(<\/?[a-z][A-Za-z0-9]*|\/?>)|("[^"\n]*"?)|([a-z][A-Za-z0-9]*(?=[^<>]*>))|(\$?\{)|(`)/g;

// Colours an html block from `at`, just after its opening backtick, and says where it ends.
function block(source, at) {
  let html = '', done = at, inTag = false;
  markup.lastIndex = at;
  for (let found; (found = markup.exec(source));) {
    const [text, tag, string, attribute, hole, end] = found;
    if (!tag && !hole && !end && !inTag) continue;
    html += escape(source.slice(done, found.index));
    done = found.index + text.length;
    if (end) return [html + span('s', text), done];
    if (hole) {
      let depth = 1, close = done;
      for (; close < source.length && depth; close++) depth += { '{': 1, '}': -1 }[source[close]] ?? 0;
      html += escape(text) + highlight(source.slice(done, close - 1)) + (depth ? '' : '}');
      done = markup.lastIndex = depth ? source.length : close;
      continue;
    }
    if (tag) inTag = !tag.endsWith('>');
    html += span(tag ? 'k' : string ? 's' : 'kt', text);
  }
  return [html + escape(source.slice(done)), source.length];
}

// The source as HTML, with the class names the stylesheet colours.
export function highlight(source) {
  let html = '', done = 0;
  // a pattern of its own, as a value in a block is coloured by calling this again
  const next = new RegExp(tokens);
  for (let found; (next.lastIndex = done, found = next.exec(source));) {
    if (found[0].startsWith('`') && source.slice(0, found.index).endsWith('html')) {
      const [coloured, end] = block(source, found.index + 1);
      html += escape(source.slice(done, found.index)) + span('s', '`') + coloured;
      done = end;
      continue;
    }
    const [text, comment, string, number, role, constant, capital, word] = found;
    const kind = comment ? 'c1' : string ? 's' : number ? 'mi' : role || keywords.has(word) ? 'k'
      : constant ? 'mi' : capital || (types.has(word) && source[found.index - 1] !== '/') ? 'kt' : declares(source, found.index, text) ? 'nf' : null;
    if (!kind) {
      html += escape(source.slice(done, found.index + text.length));
    } else {
      html += escape(source.slice(done, found.index)) + span(kind, text);
    }
    done = found.index + text.length;
  }
  return html + escape(source.slice(done));
}
