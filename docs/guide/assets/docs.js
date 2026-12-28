// The sidebar: the sections of the page being read, and the tree that the pages
// hang on. Its pear is beside whatever is on the screen.

import { branch, curve, line, pear, plate, post, vine, INK } from './engraving.js';

const pages = document.querySelector('.pages');
const current = pages.querySelector('[aria-current]');
const headings = [...document.querySelectorAll('main h2[id]')];

const links = headings.map((heading, at) => {
  const link = document.createElement('a');
  link.className = at ? 'section' : 'section first';
  link.href = `#${heading.id}`;
  link.textContent = heading.textContent;
  return link;
});
current?.after(...links);

const canvas = document.createElement('canvas');
canvas.setAttribute('aria-hidden', 'true');
pages.prepend(canvas);

let here = -1;
const paint = plate(canvas, (c, wide, high) => {
  const foot = link => link.offsetTop + link.offsetHeight + 4;
  const arms = [...pages.querySelectorAll('a:not(.section, .source)')], top = foot(arms[0]);
  post(c, 14, 0, high);
  arms.forEach((link, i) => {
    const y = foot(link), long = link === current ? 170 : 44;
    line(c, [[14, y], [wide - 4, y]], 0.6, INK);
    // leaves only hang, to keep off the words above
    vine([[28, y + 20], [31, y + 7], [40, y + 1], [40 + long / 2, y + 2], [40 + long, y]],
      { width: link === current ? 5 : 3.4, size: 12, gap: 17, start: link === current ? 0.55 : 0.35, side: 1, seed: 30 + i }).draw(c);
  });
  branch(c, curve([[26, high], [29, high * 0.7], [25, high * 0.4], [28, top + 17]]), at => 11 - at * 6, INK, 4);
  if (here >= 0) pear(c, 60, links[here].offsetTop + parseFloat(getComputedStyle(links[here]).paddingTop) - 7, 19);
  else if (current) pear(c, 208, foot(current) + 1, 24);
});

// the canvas is as tall as the window, so links can move without it changing size
const moved = new ResizeObserver(paint);
pages.querySelectorAll('a, .group').forEach(each => moved.observe(each));
document.fonts.addEventListener('loadingdone', paint);

const mark = () => {
  // the last heading to have passed the top, or the last of all at the end of the page
  const atEnd = scrollY > 0 && innerHeight + scrollY >= document.documentElement.scrollHeight - 2;
  const passed = headings.filter(heading => heading.getBoundingClientRect().top < 140).length;
  const now = (atEnd ? links.length : passed) - 1;
  if (now === here) return;
  here = now;
  links.forEach((link, at) => link.classList.toggle('here', at === here));
  paint();
};
addEventListener('scroll', mark, { passive: true });
mark();
