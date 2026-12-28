// The moving pictures on the docs pages: play a program, step through one, and
// try a checked type. The steps are in walkthroughs.json, which tools/check_docs.py
// holds against the examples they describe.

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

// the `main` example that comes before `place`
function exampleBefore(place) {
  const blocks = [...document.querySelectorAll('div.language-typescript')];
  return blocks.filter(block => block.compareDocumentPosition(place) & Node.DOCUMENT_POSITION_FOLLOWING).pop();
}

function walkthrough(place, steps) {
  const source = exampleBefore(place);
  const lines = source.textContent.split('\n');

  const code = source.querySelector('pre').cloneNode(true);
  const mark = element('div', 'walk-mark');
  const sheet = element('div', 'walk-sheet', mark, code);
  const scroller = element('div', 'walk-code highlight', sheet);

  const say = element('p', 'walk-say');
  say.setAttribute('aria-live', 'polite');
  const stack = element('ol', 'walk-stack');
  const extras = element('div', 'walk-extras');
  const output = element('pre', 'walk-output');
  const count = element('span', 'walk-count');

  let at = 0, timer;
  const pause = () => { clearInterval(timer); timer = undefined; play.textContent = 'Play'; };

  function show(to) {
    at = to;
    const step = steps[at];
    const line = lines.findIndex(text => text.includes(step.at));
    const height = parseFloat(getComputedStyle(code).lineHeight);
    const top = parseFloat(getComputedStyle(code).paddingTop) + code.offsetTop + line * height;
    mark.style.transform = `translateY(${top}px)`;
    mark.style.height = `${height}px`;
    mark.dataset.flow = step.flow ?? '';
    scroller.scrollTo({ top: top - scroller.clientHeight / 2 });

    say.textContent = step.say;
    // newest on top
    const before = new Set([...stack.children].map(item => item.textContent));
    stack.replaceChildren(...step.stack.toReversed().map(frame => {
      const item = element('li', `frame-${frame.kind}`, frame.name);
      if (!before.has(frame.name)) item.classList.add('new');
      return item;
    }));
    stack.dataset.flow = step.flow ?? '';

    extras.replaceChildren();
    for (const [name, value] of Object.entries(step.vars ?? {})) {
      extras.append(element('span', 'walk-var', `${name} = ${value}`));
    }
    if (step.queue) {
      extras.append(element('span', 'walk-label', 'Queue'));
      if (!step.queue.length) extras.append(element('span', 'walk-empty', 'empty'));
      for (const task of step.queue) extras.append(element('span', 'walk-task', task));
    }
    output.textContent = steps.slice(0, at + 1).map(each => each.print ?? '').join('');
    count.textContent = `Step ${at + 1} of ${steps.length}`;
    back.disabled = at === 0;
    next.disabled = at === steps.length - 1;
  }

  const back = button('Back', () => { pause(); show(at - 1); });
  const next = button('Next', () => { pause(); show(at + 1); });
  const play = button('Play', () => {
    if (timer) return pause();
    if (at === steps.length - 1) show(0);
    play.textContent = 'Pause';
    timer = setInterval(() => {
      if (at < steps.length - 1) show(at + 1);
      if (at === steps.length - 1) pause();
    }, 2200);
  });
  play.className = 'primary';

  const side = element('div', 'walk-side',
    element('span', 'walk-label', 'Running now, newest on top'), stack, extras,
    element('span', 'walk-label', 'Output'), output);
  place.append(
    element('div', 'walk-head', element('strong', '', 'Watch it run'), play, back, next, count),
    say,
    element('div', 'walk-body', scroller, side));
  show(0);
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

const places = document.querySelectorAll('.walkthrough');
if (places.length) {
  const response = await fetch(new URL('./walkthroughs.json', import.meta.url));
  const walkthroughs = await response.json();
  for (const place of places) walkthrough(place, walkthroughs[place.dataset.name]);
}
