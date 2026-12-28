// A program that runs on the page, beside its source.

import { highlight } from '../playground/highlight.js';

function element(tag, className, ...children) {
  const made = document.createElement(tag);
  if (className) made.className = className;
  made.append(...children);
  return made;
}

// a program built with `./trellis --web`, beside the source it was built from
async function demo(place) {
  const app = place.dataset.app, file = place.dataset.file ?? 'main.trl';
  const response = await fetch(`${app}/${file}`);
  if (!response.ok) return;
  const code = element('code');
  code.innerHTML = highlight(await response.text());
  const source = element('div', 'demo-code highlight', element('pre', '', code));
  source.dataset.file = file;
  source.tabIndex = 0;
  const game = element('iframe');
  game.src = `${app}/index.html`;
  game.title = `The ${app} program, running`;
  place.append(source, game);
}

for (const place of document.querySelectorAll('.demo')) demo(place);

