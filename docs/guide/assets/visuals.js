// The moving pictures on the docs pages: play a program, schedule its tasks, and
// try a checked type.

import { highlight } from '../playground/highlight.js';

function element(tag, className, ...children) {
  const made = document.createElement(tag);
  if (className) made.className = className;
  made.append(...children);
  return made;
}

function button(label, onclick) {
  const made = element('button', '', label);
  made.type = 'button';
  made.onclick = onclick;
  return made;
}

// The reader picks which paused task goes next. Time runs down, so the one
// picked second lands a row lower.
function scheduler(place) {
  const said = place.querySelector('.said');
  const lanes = [...place.querySelectorAll('.lane')];
  const start = said.textContent;
  let done = 0;
  const buttons = lanes.map(lane => {
    const rest = lane.querySelector('.rest');
    const resume = button('resume()', () => {
      done += 1;
      rest.dataset.order = done;
      resume.disabled = true;
      resume.textContent = done === 1 ? 'resumed first' : 'resumed second';
      said.textContent += `\n${lane.dataset.task} ends`;
      again.hidden = false;
    });
    rest.append(resume);
    return resume;
  });
  const again = button('Start again', () => {
    done = 0;
    said.textContent = start;
    again.hidden = true;
    lanes.forEach((lane, at) => {
      delete lane.querySelector('.rest').dataset.order;
      buttons[at].disabled = false;
      buttons[at].textContent = 'resume()';
    });
  });
  again.hidden = true;
  said.after(again);
}

// Integer<0, 20> times Integer<0, 5> always fits Integer<0, 100>
function ranges(place) {
  const slider = (name, high, value) => {
    const input = element('input');
    Object.assign(input, { type: 'range', min: 0, max: high, value });
    const shown = element('output');
    return { input, shown, row: element('label', 'range-row', element('code', '', name), input, shown) };
  };
  const price = slider('price: Integer<0, 20>', 20, 12);
  const quantity = slider('quantity: Integer<0, 5>', 5, 3);
  const fill = element('div', 'range-fill');
  const total = element('output');
  const update = () => {
    price.shown.textContent = price.input.value;
    quantity.shown.textContent = quantity.input.value;
    const product = price.input.value * quantity.input.value;
    fill.style.width = `${product}%`;
    total.textContent = `total = ${product}`;
  };
  price.input.oninput = quantity.input.oninput = update;
  place.append(
    element('p', '', 'Drag the sliders. Whatever the two values are, the product stays inside ',
      element('code', '', 'Money'), ', so the compiler accepts it without a check when it runs.'),
    price.row, quantity.row,
    element('div', 'range-track', fill),
    element('div', 'range-ends', element('span', '', '0'), total, element('span', '', '100')));
  update();
}

for (const place of document.querySelectorAll('.ranges')) ranges(place);

// a program built with `./ctrl --web`, beside the source it was built from
async function demo(place) {
  const app = place.dataset.app;
  const response = await fetch(`${app}/main.ctrl`);
  if (!response.ok) return;
  const code = element('code');
  code.innerHTML = highlight(await response.text());
  const source = element('div', 'demo-code highlight', element('pre', '', code));
  source.dataset.file = 'main.ctrl';
  source.tabIndex = 0;
  const game = element('iframe');
  game.src = `${app}/index.html`;
  game.title = `The ${app} program, running`;
  place.append(source, game);
}

for (const place of document.querySelectorAll('.demo')) demo(place);

for (const code of document.querySelectorAll('.trace code')) {
  code.classList.add('highlight');
  code.innerHTML = highlight(code.textContent);
}
for (const place of document.querySelectorAll('.scheduler')) scheduler(place);
