// A program that runs on the page, beside its source.

import { highlight } from '../playground/highlight.js';

function element(tag, className, ...children) {
  const made = document.createElement(tag);
  if (className) made.className = className;
  made.append(...children);
  return made;
}

// a program built with `./trellis --web`, beside the modules it was built from
async function demo(place) {
  const app = place.dataset.app, files = place.dataset.files.split(' ');
  const sources = await Promise.all(files.map(async file => {
    const response = await fetch(`${app}/${file}`);
    return response.ok ? response.text() : null;
  }));
  if (sources.includes(null)) return;
  const code = element('code'), pre = element('pre', '', code);
  const source = element('div', 'demo-code highlight', pre);
  source.tabIndex = 0;
  const tabs = files.map((file, at) => {
    const tab = element('button', '', file);
    tab.type = 'button';
    tab.onclick = () => show(at);
    return tab;
  });
  function show(at) {
    code.innerHTML = highlight(sources[at]);
    source.scrollTo(0, 0);
    tabs.forEach((tab, i) => tab.setAttribute('aria-pressed', i === at));
  }
  show(0);
  const game = element('iframe');
  game.src = `${app}/index.html`;
  game.title = `The ${app} program, running`;
  place.append(element('div', 'demo-source', element('div', 'demo-tabs', ...tabs), source), game);
}

for (const place of document.querySelectorAll('.demo')) demo(place);
