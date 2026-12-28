// The sidebar lists the sections of the page being read and marks the one on
// screen, and the four kinds of operation each get a colour.

const current = document.querySelector('.pages [aria-current]');
const headings = [...document.querySelectorAll('main h2[id]')];

const links = headings.map(heading => {
  const link = document.createElement('a');
  link.className = 'section';
  link.href = `#${heading.id}`;
  link.textContent = heading.textContent;
  return link;
});

if (current && links.length) {
  current.after(...links);
  const mark = () => {
    // the last heading to have passed the top, or the last of all at the end of the page
    const atEnd = innerHeight + scrollY >= document.documentElement.scrollHeight - 2;
    const passed = headings.filter(heading => heading.getBoundingClientRect().top < 140).length;
    const here = (atEnd ? links.length : passed) - 1;
    links.forEach((link, at) => link.classList.toggle('here', at === here));
  };
  addEventListener('scroll', mark, { passive: true });
  mark();
}

for (const code of document.querySelectorAll('main td code')) {
  if (['query', 'mutation', 'pause', 'final'].includes(code.textContent)) code.className = code.textContent;
}
