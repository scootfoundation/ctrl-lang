// The tour on a wide screen: each section's text on the left, and what it shows,
// drawings, code and demos, on the right. On a narrow screen the style sheet puts
// them back in the order they were written.

const SHOWN = 'figure, .file, div.highlighter-rouge, .language-text, .trellis-bar, .trellis-output, .trellis-note, .demo';

const make = className => Object.assign(document.createElement('div'), { className });
const main = document.querySelector('main');
let prose, stage, at;
for (const node of [...main.children]) {
  // a wide section keeps the whole width
  if (node.matches('.wide')) prose = undefined;
  else if (node.matches('h2, h3')) {
    const row = make(node.matches('h2') ? 'row' : 'row minor');
    node.before(row);
    prose = make('prose');
    stage = make('stage');
    row.append(prose, stage);
    at = 0;
  }
  if (!prose) continue;   // the introduction
  node.style.order = at++;
  (node.matches(SHOWN) ? stage : prose).append(node);
}
main.classList.add('columns');

// a drawing needs a certain width, so in a narrower column it is scaled down
const fit = new ResizeObserver(entries => {
  for (const { target } of entries) {
    const canvas = target.querySelector('canvas');
    if (!canvas || !target.clientWidth) continue;
    const needed = parseFloat(canvas.style.minWidth);
    canvas.parentElement.style.zoom = Math.min(1, Math.max(0.7, target.clientWidth / needed));
  }
});
document.querySelectorAll('figure.drawing').forEach(figure => fit.observe(figure));
