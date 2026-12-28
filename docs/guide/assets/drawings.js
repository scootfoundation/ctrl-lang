// The drawings on the docs pages. `<figure class="drawing" data-drawing="run">`
// becomes one. If an example comes after it in the same section, the drawing is of
// that example, and follows the values that are changed in it.

import { INK, RED, animate, bell, blossom, cut, ease, fonts, frame, label, lerp, line, part, pear, plate, post, rain, random,
  shoot, soil, tie, vine, wire } from './engraving.js';

function element(tag, properties, ...children) {
  const made = Object.assign(document.createElement(tag), properties);
  made.append(...children);
  return made;
}

// the modules after the figure, up to the next heading, read as one example
function exampleAfter(figure) {
  const blocks = [];
  for (let node = figure.nextElementSibling; node && !node.matches('h2, h3'); node = node.nextElementSibling) {
    if (node.matches('div.language-typescript')) blocks.push(node);
  }
  if (!blocks.length) return null;
  return {
    blocks,
    get textContent() { return blocks.map(block => block.textContent).join('\n'); },
    addEventListener: (type, heard) => blocks.forEach(block => block.addEventListener(type, heard)),
  };
}

function canvasIn(figure, description, high, wide) {
  const canvas = element('canvas', {});
  canvas.setAttribute('role', 'img');
  canvas.setAttribute('aria-label', description);
  canvas.style.height = `${high}px`;
  canvas.style.minWidth = `${wide}px`;
  figure.append(element('div', { className: 'drawing-plate' }, canvas));
  return canvas;
}

const button = (text, onclick) => element('button', { type: 'button', textContent: text, onclick });

// a drawing that is grown from nothing by `grow` and is whole when the page opens
function growing(canvas, time, draw) {
  let grown = 1, stop = () => {};
  const paint = plate(canvas, (c, wide, high) => draw(c, wide, high, grown));
  return () => {
    stop();
    stop = animate(time, t => { grown = t; paint(); });
  };
}

// marks the lines of an example that contain these texts
function mark(example, texts) {
  for (const block of example?.blocks ?? []) {
    const pre = block.querySelector('pre');
    if (!pre) continue;
    pre.querySelectorAll('.line-mark').forEach(old => old.remove());
    const code = pre.querySelector('code') ?? pre;
    let start = 0;
    for (const line of code.textContent.split('\n')) {
      const end = start + line.length;
      if (texts.some(wanted => line.includes(wanted))) {
        const range = document.createRange();
        range.setStart(...place(code, start));
        range.setEnd(...place(code, end));
        // a line that wraps covers several rows
        const rects = [...range.getClientRects()], from = pre.getBoundingClientRect().top;
        if (rects.length) {
          const middles = rects.map(rect => (rect.top + rect.bottom) / 2);
          const top = Math.min(...middles) - 11.5 - from, high = Math.max(...middles) + 11.5 - from - top;
          const made = element('span', { className: 'line-mark' });
          made.style.setProperty('--top', `${top}px`);
          made.style.setProperty('--high', `${high}px`);
          pre.prepend(made);
        }
      }
      start = end + 1;
    }
  }
}

// the place in an element's text that is `at` characters in
function place(within, at) {
  const texts = document.createTreeWalker(within, NodeFilter.SHOW_TEXT);
  for (let node; (node = texts.nextNode()); at -= node.length) {
    if (at <= node.length) return [node, at];
  }
}

// a path that wanders a little along a rail
function along(from, to, y, sway = 4, seed = 1) {
  const next = random(seed), count = Math.max(2, Math.round((to - from) / 70));
  return Array.from({ length: count + 1 }, (_, i) => [lerp(from, to, i / count), y + (i % 2 ? -1 : 1) * sway * (0.5 + next() * 0.5)]);
}

function again(figure, grow) {
  const made = button('Grow it again', grow);
  made.className = 'primary';
  figure.append(element('div', { className: 'drawing-bar' }, made));
}

// ---- effects: a run of three functions, one operation at a time

function run(figure, example) {
  const canvas = canvasIn(figure, 'A pear tree trained on three rails, one for each of work, counted and main. Each operation blossoms on work, and a shoot from it is tied to the function that handles it.', 420, 820);
  const bar = element('div', { className: 'drawing-bar' }), said = element('p', { className: 'drawing-said' });
  said.setAttribute('aria-live', 'polite');
  figure.append(bar, said);

  let steps, at;
  function plan() {
    const source = example?.textContent ?? '';
    const [first, second] = [...source.matchAll(/Counter\.add\((\d+)\)/g)].map(found => Number(found[1])).concat(3, 4);
    const limit = Number(source.match(/Counter\.current\(\) > (\d+)/)?.[1] ?? 5), count = first + second;
    steps = [
      { name: 'call work', said: 'main calls counted, and counted calls work.', lines: ['return work()', 'Process.print(counted()'] },
      { name: `Counter.add(${first})`, held: `count = ${first}`, said: `counted adds ${first} and resumes, so work carries on.`, lines: [`  Counter.add(${first})`, 'count = count + n'] },
      { name: `Counter.add(${second})`, held: `count = ${count}`, said: `counted adds ${second} and resumes again.`, lines: [`  Counter.add(${second})`, 'count = count + n'] },
      { name: 'Counter.current()', held: `resume(${count})`, said: `counted answers ${count}.`, lines: ['if (Counter.current()', 'on Counter.current'] },
      count > limit
        ? { name: 'Fail.fail("too big")', fails: true, said: 'Fail is final. work is cut here, and main prints the reason.', lines: ['Fail.fail("too big")', 'on Fail.fail', 'Process.print(reason'] }
        : { name: 'return "ok"', said: `${count} is not over ${limit}, so work finishes and main prints ok.`, lines: ['return "ok"', 'Process.print(counted()'] },
    ];
  }

  const LEFT = 92, WORK = 92, COUNTED = 228, MAIN = 350;

  // what each step adds to the drawing, as functions of how far it has grown
  function layers(wide, high) {
    const right = wide - 22, places = [0, 1, 2, 3].map(i => 318 + i * (wide - 508) / 3), last = places[3];
    const climb = vine([[130, high - 10], [135, MAIN + 14], [158, MAIN - 8], [178, COUNTED + 60], [188, COUNTED + 8], [216, COUNTED - 12],
      [238, WORK + 70], [250, WORK + 10], [276, WORK - 4], [300, WORK]], { width: 9, taper: 0.2, seed: 4 });
    const made = [(c, grown) => {
      for (const [y, name] of [[WORK, 'work'], [COUNTED, 'counted'], [MAIN, 'main']]) {
        wire(c, LEFT - 6, right, y);
        label(c, name, LEFT - 18, y, { name: true, align: 'right' });
      }
      for (const x of [LEFT, right]) post(c, x, 44, high - 14);
      climb.draw(c, grown);
    }];
    places.forEach((x, i) => {
      const step = steps[i + 1], before = places[i - 1] ?? 300;
      const stem = vine([[before, WORK], [lerp(before, x, 0.35), WORK - (i ? 5 : 1)], [lerp(before, x, 0.7), WORK + (i ? 4 : 1)], [x, WORK]],
        { width: 7.2 - i * 0.7, taper: 0.1, seed: 40 + i, gap: i ? 19 : 30 });
      const above = (c, text, place) => label(c, text, place, i % 2 ? 14 : 36, { align: 'center' });
      if (i === 3 && !step.fails) {
        const rest = vine([[x, WORK], [x + 40, WORK - 4], [right - 40, WORK]], { width: 5, taper: 0.1, seed: 77 });
        made.push((c, grown) => {
          stem.draw(c, part(0, 0.3, grown));
          rest.draw(c, part(0.3, 0.8, grown));
          pear(c, right - 52, WORK + 2, 34 * ease(part(0.8, 1, grown)));
          if (grown > 0.3) above(c, step.name, right - 52);
        });
        return;
      }
      const handler = step.fails ? MAIN : COUNTED;
      const sent = shoot([[x + 8, WORK], [x + 42, lerp(WORK, handler, 0.28)], [x + 35, lerp(WORK, handler, 0.66)], [x + 54, handler]], 11 + i);
      const end = step.fails && vine([[x, WORK], [x + 16, WORK - 2], [x + 34, WORK]], { width: 5, taper: 0.1, gap: 60, size: 1 });
      const after = step.fails && vine(along(x + 54, right - 70, MAIN, 4, 8), { width: 5, seed: 21 });
      made.push((c, grown) => {
        const answered = step.fails ? 0 : ease(part(0.8, 1, grown));
        stem.draw(c, part(0, 0.3, grown));
        sent.draw(c, part(0.36, 0.72, grown));
        if (step.fails) {
          end.draw(c, part(0.2, 0.36, grown));
          if (grown > 0.36) cut(c, x + 34, WORK);
        }
        if (answered < 0.5) blossom(c, x, WORK - 2, 13 * ease(part(0.25, 0.42, grown)) * (1 - answered));
        pear(c, x - 12, WORK + 4, 34 * answered);
        if (grown > 0.2) above(c, step.name, x);
        if (grown > 0.7) {
          tie(c, x + 54, handler);
          if (step.held) label(c, step.held, x + 54, handler + 36, { align: 'center' });
        }
        if (step.fails && grown > 0.74) {
          after.draw(c, part(0.74, 0.92, grown));
          pear(c, right - 70, MAIN + 3, 32 * ease(part(0.88, 1, grown)));
          if (grown > 0.88) label(c, 'prints too big', right - 98, MAIN + 38, { align: 'right' });
        }
      });
    });
    return made;
  }

  // the finished steps are kept as a picture, so that only one is drawn for each frame
  let made, kept, size, grown = 1, stop = () => {};
  const paint = plate(canvas, (c, wide, high) => {
    if (!made || size !== wide) {
      made = layers(wide, high);
      size = wide;
      kept = null;
    }
    if (kept?.at !== at) {
      const picture = element('canvas', { width: canvas.width, height: canvas.height }), inner = picture.getContext('2d');
      inner.setTransform(c.getTransform());
      inner.lineCap = inner.lineJoin = 'round';
      for (const layer of made.slice(0, at)) layer(inner, 1);
      kept = { at, picture };
    }
    c.drawImage(kept.picture, 0, 0, wide, high);
    made[at](c, grown);
  });

  function show(step, moving) {
    at = step;
    const go = button(at === 4 ? 'Run it again' : 'Next', () => { show(at === 4 ? 0 : at + 1, true); bar.firstChild.focus(); });
    go.className = 'primary';
    bar.replaceChildren(go, ...steps.map(({ name }, i) => {
      const made = button(name, () => { show(i, true); bar.children[i + 1].focus(); });
      made.className = 'step';
      if (i === at) made.setAttribute('aria-current', 'step');
      return made;
    }));
    said.textContent = steps[at].said;
    mark(example, moving ? steps[at].lines : []);
    stop();
    grown = 1;
    if (moving) stop = animate(1600, t => { grown = t; paint(); });
    else paint();
  }
  plan();
  show(4, false);
  return () => {
    plan();
    made = null;
    show(4, true);
  };
}

// ---- values: a stem for each, carried through the functions of a pipeline

function flow(figure, example) {
  const canvas = canvasIn(figure, 'A stem for each number in the list. Those that do not pass filter stop at its post. map doubles the rest, which join and set one pear, their sum.', 330, 640);
  const grow = growing(canvas, 2000, (c, wide, high, grown) => {
    const text = example.textContent;
    const values = text.match(/\[([\d, ]+)\]/)[1].split(',').map(Number), over = Number(text.match(/n > (\d+)/)[1]);
    const LEFT = 62, filter = wide * 0.36, map = wide * 0.62, join = wide * 0.82, mid = 184;
    for (const [x, name] of [[filter, `filter n > ${over}`], [map, 'map(double)']]) {
      post(c, x, 40, high - 8);
      label(c, name, x, 22, { align: 'center' });
    }
    wire(c, join - 20, wide - 14, mid);
    let sum = 0;
    values.forEach((value, i) => {
      const y = 82 + i * 68, passes = value > over;
      label(c, String(value), LEFT - 18, y, { align: 'right' });
      const end = passes ? map : filter - 26;
      vine(along(LEFT, end, y, 4, 30 + i), { width: 4.5, taper: passes ? 0 : 0.7, size: 17, gap: 17, seed: 140 + i }).draw(c, part(0, passes ? 0.55 : 0.35, grown));
      if (!passes) return;
      sum += value * 2;
      vine([[map, y], [map + 34, y], [lerp(map, join, 0.65), lerp(y, mid, 0.75)], [join, mid]], { width: 8, taper: 0.1, size: 19, gap: 18, seed: 150 + i })
        .draw(c, part(0.55, 0.8, grown));
      if (grown > 0.6) label(c, String(value * 2), map + 24, y - 22);
    });
    if (!sum) return;
    vine(along(join, wide - 54, mid, 3, 12), { width: 9, seed: 160 }).draw(c, part(0.8, 0.9, grown));
    pear(c, wide - 46, mid + 3, 40 * ease(part(0.88, 1, grown)));
    if (grown > 0.94) label(c, String(sum), wide - 46, mid - 30, { align: 'center' });
  });
  again(figure, grow);
  return grow;
}

// ---- match: a rail for each arm, and the value grows along its own

function match(figure, example) {
  const canvas = canvasIn(figure, 'A rail for each arm of match, one for Apple, Pear and Quince. A stem grows from fruit along the rail of the case it is, and sets a pear. Without an arm there is no rail, and the stem is drawn in red.', 290, 620);
  const CASES = [['Apple(3)', 'Apple', '3 apples for pressing'], ['Pear(4)', 'Pear', '4 pears for the table'], ['Quince', 'Quince', 'quince for jam']];
  let chosen = 1;
  const grow = growing(canvas, 1100, (c, wide, high, grown) => {
    const missing = /\/\/\s*Quince then/.test(example.textContent);
    const ROOT_X = 76, LEFT = wide * 0.3, right = wide - 16, rails = [58, 148, 238];
    label(c, 'fruit', ROOT_X - 14, 148, { name: true, align: 'right' });
    CASES.forEach(([, name], i) => {
      const y = rails[i], absent = missing && name === 'Quince';
      label(c, absent ? 'no arm for Quince' : `${name} then`, LEFT + 8, y - 40, { ink: absent ? RED : INK });
      if (absent) return;
      wire(c, LEFT, right, y);
      post(c, LEFT, y - 16, y + 16, 3);
    });
    const at = missing ? 2 : chosen, y = rails[at];
    const climb = [[ROOT_X, 148], [lerp(ROOT_X, LEFT, 0.35), lerp(148, y, 0.15)], [lerp(ROOT_X, LEFT, 0.7), lerp(148, y, 0.85)], [LEFT, y]];
    if (missing) {
      vine(climb, { width: 7, seed: 171 }).draw(c, grown, RED);
      return;
    }
    vine(climb, { width: 8, taper: 0.1, seed: 171 }).draw(c, part(0, 0.4, grown));
    vine(along(LEFT, right - 70, y, 4, 172 + at), { width: 6.5, seed: 175 }).draw(c, part(0.4, 0.8, grown));
    pear(c, right - 70, y + 3, 36 * ease(part(0.8, 1, grown)));
    if (grown > 0.9) label(c, CASES[at][2], right - 98, y + 38, { align: 'right' });
  });

  const said = element('p', { className: 'drawing-said' });
  said.setAttribute('aria-live', 'polite');
  const choices = CASES.map(([text, name], i) => {
    const made = button(text, () => { chosen = i; update(); mark(example, [`${name}${name === 'Quince' ? '' : '(count)'} then`]); grow(); });
    made.className = 'step';
    return made;
  });
  function update() {
    const missing = /\/\/\s*Quince then/.test(example.textContent);
    choices.forEach((each, i) => each.setAttribute('aria-pressed', i === chosen));
    said.textContent = missing ? 'Does not compile: match does not cover Quince.' : `match takes the ${CASES[chosen][1]} arm.`;
    said.classList.toggle('failed', missing);
  }
  figure.append(element('div', { className: 'drawing-bar' }, 'fruit is', ...choices), said);
  update();
  return () => {
    update();
    mark(example, []);
    grow();
  };
}

// ---- handlers: the same code twice, answered differently

function gardeners(figure, example) {
  const canvas = canvasIn(figure, 'Two identical trellises with rails for plan and forecast. On each, plan asks how much rain there is and forecast answers. The answers differ, so the pears say different things.', 270, 760);
  const PLAN = 82, FORECAST = 196;
  const grow = growing(canvas, 1500, (c, wide, high, grown) => {
    const answers = [...example.textContent.matchAll(/forecast\((\d+)\)/g)].map(found => Number(found[1]));
    label(c, 'plan', 70, PLAN, { name: true, align: 'right' });
    label(c, 'forecast', 70, FORECAST, { name: true, align: 'right' });
    const half = (wide - 82) / 2;
    answers.forEach((millimetres, i) => {
      const left = 82 + i * half, right = left + half - 26, ask = left + half * 0.3;
      for (const y of [PLAN, FORECAST]) wire(c, left, right, y);
      for (const x of [left, right]) post(c, x, 36, high - 30);
      vine(along(left + 4, ask, PLAN, 3, 181), { width: 7.5, taper: 0.1, seed: 182 }).draw(c, part(0, 0.25, grown));
      shoot([[ask + 6, PLAN], [ask + 36, PLAN + 30], [ask + 30, FORECAST - 38], [ask + 48, FORECAST]], 183).draw(c, part(0.3, 0.55, grown));
      vine(along(ask, right - 46, PLAN, 3, 184), { width: 6, seed: 185 }).draw(c, part(0.6, 0.85, grown));
      const answered = ease(part(0.55, 0.65, grown));
      if (grown > 0.2 && answered < 0.5) blossom(c, ask, PLAN - 2, 13 * (1 - answered));
      pear(c, ask - 12, PLAN + 4, 32 * answered);
      if (grown > 0.2) label(c, 'Weather.rain()', ask, 22, { align: 'center' });
      if (grown > 0.52) {
        tie(c, ask + 48, FORECAST);
        label(c, `resume(${millimetres})`, ask + 48, FORECAST + 36, { align: 'center' });
      }
      pear(c, right - 46, PLAN + 3, 40 * ease(part(0.85, 1, grown)));
      if (grown > 0.93) label(c, millimetres > 2 ? 'stay in' : 'prune the pear', right - 24, PLAN + 62, { align: 'right' });
    });
  });
  again(figure, grow);
  return grow;
}

// ---- every failure: a stem for each way the desks can be, cut where one is full

function every(figure, example) {
  const canvas = canvasIn(figure, 'Eight stems, one for each way the flight, hotel and car desks can be free or full. A stem is cut below the first full desk and cancels what it holds. One climbs past all three and sets a pear.', 350, 680);
  const grow = growing(canvas, 1800, (c, wide, high, grown) => {
    const forgets = /cancelled = \[\]/.test(example.textContent);
    const DESKS = ['flight', 'hotel', 'car'], RAILS = [214, 148, 82], FOOT = 280, LEFT = 82;
    DESKS.forEach((name, i) => {
      wire(c, LEFT - 6, wide - 14, RAILS[i]);
      label(c, name, LEFT - 18, RAILS[i], { name: true, align: 'right' });
    });
    for (const x of [LEFT, wide - 14]) post(c, x, 40, FOOT + 8);
    for (let way = 0; way < 8; way++) {
      const x = lerp(LEFT + 36, wide - 50, way / 7);
      const full = DESKS.findIndex((_, i) => way & (4 >> i));   // the first full desk
      const booked = full < 0 ? 3 : full;
      const top = full < 0 ? 46 : RAILS[full] + 24;
      vine([[x, FOOT], [x + 4, lerp(FOOT, top, 0.35)], [x - 4, lerp(FOOT, top, 0.7)], [x, top]],
        { width: 5, taper: 0.2, size: 14, gap: 24, seed: 200 + way }).draw(c, part(0, 0.6, grown));
      if (grown > 0.6 && full >= 0) cut(c, x, top);
      // what it still holds when it ends
      const held = full < 0 || forgets ? booked : 0;
      for (let i = 0; i < held; i++) pear(c, x + 13, RAILS[i] + 3, 24 * ease(part(0.6, 0.85, grown)));
      if (grown > 0.85) label(c, full < 0 ? 'booked' : `holds ${held}`, x, FOOT + 28, { align: 'center' });
    }
  });
  again(figure, grow);
  return grow;
}

// ---- checked integers: what a product can reach, against a ruler

function checked(figure, example) {
  const bounds = () => ['Price', 'Quantity', 'Money'].map(type => Number(example.textContent.match(new RegExp(`${type}: Integer<0, (\\d+)>`))[1]));
  const canvas = canvasIn(figure, 'Stems for price and quantity, and one for their product, which has to end before the peg at the top of Money.', 290, 560);
  const LEFT = 118, PRICE = 70, QUANTITY = 142, PRODUCT = 226;
  return growing(canvas, 900, (c, wide, high, grown) => {
    const [price, quantity, money] = bounds(), most = price * quantity;
    const x = value => LEFT + value * (wide - LEFT - 40) / 160;
    label(c, 'price', LEFT - 22, PRICE, { align: 'right' });
    label(c, 'quantity', LEFT - 22, QUANTITY, { align: 'right' });
    label(c, 'price *', LEFT - 22, PRODUCT - 9, { align: 'right' });
    label(c, 'quantity', LEFT - 22, PRODUCT + 9, { align: 'right' });
    wire(c, LEFT - 8, x(44), PRICE);
    wire(c, LEFT - 8, x(12), QUANTITY);
    wire(c, LEFT - 8, wide - 14, PRODUCT);
    for (let value = 0; value <= 150; value += 10) {
      const long = value % 50 === 0;
      line(c, [[x(value), PRODUCT + 24], [x(value), PRODUCT + (long ? 36 : 30)]], long ? 1.3 : 0.8);
      if (long) label(c, String(value), x(value), PRODUCT + 48, { align: 'center' });
    }
    for (const [value, y, options] of [[price, PRICE, { width: 7, gap: 16, seed: 60 }], [quantity, QUANTITY, { width: 5, gap: 13, size: 17, seed: 61 }]]) {
      vine([[LEFT, y], [x(value / 2), y - 3], [x(value), y]], options).draw(c, grown);
      label(c, `0 to ${value}`, x(value) + 24, y - 24);
    }
    const over = most > money;
    vine(along(LEFT, x(Math.min(most, money)), PRODUCT, 4, 5), { width: 9, seed: 66 }).draw(c, part(0, over ? 0.65 : 1, grown));
    if (over) vine(along(x(money), x(most), PRODUCT, 4, 6), { width: 6, seed: 68 }).draw(c, part(0.65, 1, grown), RED);
    for (const value of [0, money]) post(c, x(value), PRODUCT - 34, PRODUCT + 24, 3);
    label(c, 'Money', x(money), PRODUCT - 48, { name: true, align: 'center' });
    if (over) label(c, `up to ${most}`, x(most) + 4, PRODUCT - 40, { ink: RED, align: 'center' });
    else pear(c, x(most) - 24, PRODUCT + 3, 28 * ease(part(0.8, 1, grown)));
  });
}

// ---- resume: one blossom sets one fruit

function once(figure, example) {
  const canvas = canvasIn(figure, 'A blossom for Ask.ask() on a branch, with the one pear it can set. A second pear is drawn in red.', 330, 560);
  return growing(canvas, 1100, (c, wide, high, grown) => {
    const y = 92, first = wide * 0.36, second = wide * 0.65, twice = /^\s*resume\(2\)/m.test(example.textContent);
    wire(c, 0, wide, y);
    vine([[0, y + 6], [wide * 0.2, y - 6], [first, y + 2], [wide * 0.6, y - 5], [wide * 0.82, y + 4], [wide - 14, y - 3]],
      { width: 17, taper: 0.55, size: 44, gap: 36, seed: 91 }).draw(c);
    blossom(c, wide * 0.16, y - 4, 27);
    label(c, 'Ask.ask()', wide * 0.16 + 48, y - 60);
    pear(c, first, y + 5, 168 * ease(part(0, 0.8, grown)));
    label(c, 'resume(1)', first + 84, y + 134);
    if (!twice) return;
    pear(c, second, y + 2, 92 * ease(part(0.3, 1, grown)), RED, '#f1f4ee');
    if (grown > 0.8) label(c, 'resume(2)', second + 56, y + 84, { ink: RED });
  });
}

// ---- tasks: stems with their own roots, joined where they are awaited

function tasks(figure, example) {
  const canvas = canvasIn(figure, 'Two tasks, a and b, growing side by side from their own roots. Each joins the main stem where it is awaited.', 330, 640);
  const LEFT = 100, BOTH = 72, A = 172, B = 272;
  const grow = growing(canvas, 2400, (c, wide, high, grown) => {
    const right = wide - 20, [firstAwaited] = example.textContent.match(/(?<=await\()[ab](?=\))/);
    const [first, second] = [wide * 0.56, wide * 0.76], joins = firstAwaited === 'a' ? { a: first, b: second } : { a: second, b: first };
    for (const y of [BOTH, A, B]) wire(c, LEFT - 6, right, y);
    label(c, 'both', LEFT - 18, BOTH, { name: true, align: 'right' });
    label(c, 'work("a")', LEFT - 18, A, { align: 'right' });
    label(c, 'work("b")', LEFT - 18, B, { align: 'right' });
    for (const x of [LEFT, right]) post(c, x, 26, high - 12);
    const together = part(0, 0.7, grown);
    vine([...along(LEFT + 14, joins.b - 58, B, 5, 3), [joins.b - 16, B - 16], [joins.b - 2, B - 52], [joins.b + 4, A + 6], [joins.b, BOTH]],
      { width: 6.5, taper: 0.4, seed: 120 }).draw(c, together);
    vine([...along(LEFT + 14, joins.a - 58, A, 5, 4), [joins.a - 16, A - 16], [joins.a - 2, A - 52], [joins.a, BOTH]],
      { width: 6.5, taper: 0.4, seed: 121 }).draw(c, together);
    vine(along(LEFT + 8, right - 60, BOTH, 4, 9), { width: 8, seed: 125 }).draw(c, together / 2 + part(0.7, 1, grown) / 2);
    for (const [name, x] of Object.entries(joins)) {
      if (grown < (x === first ? 0.72 : 0.84)) continue;
      tie(c, x, BOTH, 1.1);
      label(c, `await(${name})`, x, BOTH - 44, { align: 'center' });
    }
    pear(c, right - 60, BOTH + 3, 36 * ease(part(0.94, 1, grown)));
    if (grown > 0.95) label(c, '2', right - 34, BOTH + 34);
  });
  again(figure, grow);
  return grow;
}

// ---- modules: a role is how much shelter a module has

function modules(figure) {
  const ROLES = ['pure', 'state', 'shell'];
  let user = 0, used = 2;   // main has the first role, and imports a module of the second
  const canvas = canvasIn(figure, 'A seedling under a glass bell for pure, plants at three stages in a glazed frame for state, and a pear tree out in the rain for shell. A runner joins a module to the one it imports.', 350, 700);
  const grow = growing(canvas, 900, (c, wide, high, grown) => {
    const y = 246, places = [0.83, 0.52, 0.19].map(share => share * wide), [pure, state, shell] = places;
    const plant = (x, tall, seed, options) => vine([[x, y], [x + 4, y - tall * 0.35], [x - 3, y - tall * 0.7], [x + 2, y - tall]],
      { width: 3 + tall * 0.025, size: 18 + tall * 0.13, gap: 13, start: 0.15, seed, ...options }).draw(c);
    soil(c, pure - 110, pure + 110, y, 1);
    soil(c, state - 145, state + 145, y, 2);
    soil(c, shell - 122, shell + 122, y, 3);
    plant(pure, 96, 7);
    bell(c, pure, y + 3, 150, 176);
    frame(c, state, y, 256, () => {
      [[-84, 50], [0, 80], [84, 104]].forEach(([dx, tall], i) => plant(state + dx, tall, 15 + i));
      blossom(c, state + 88, y - 102, 9);
    });
    rain(c, shell - 100, 8, 216, 190);
    post(c, shell - 13, y - 200, y + 4);
    plant(shell, 192, 23, { width: 9, size: 34, gap: 14 });
    pear(c, shell + 40, y - 122, 34);
    pear(c, shell - 42, y - 92, 30);
    tie(c, shell - 7, y - 120, 0.8);
    ROLES.forEach((role, i) => label(c, role, places[i], y + 90, { name: true, align: 'center' }));
    if (user === used) return;
    const from = places[used], way = Math.sign(places[user] - from), allowed = used < user;
    const to = places[user] - (allowed ? 0 : way * 74);   // it cannot get under the glass
    const middle = [[from, y + 6], [from + way * 22, y + 38], [lerp(from, to, 0.35), y + 52], [lerp(from, to, 0.7), y + 48]];
    vine([...middle, ...(allowed ? [[to - way * 22, y + 38], [to, y + 6]] : [[to, y + 34]])], { width: 4, taper: 0.35, size: 14, gap: 26 })
      .draw(c, grown, allowed ? INK : RED);
  });

  const said = element('p', { className: 'drawing-said' });
  said.setAttribute('aria-live', 'polite');
  const choices = (chosen, choose) => {
    const made = ROLES.map((role, i) => {
      const each = button(role, () => { choose(i); update(); grow(); });
      each.className = 'step';
      return each;
    });
    made.update = () => made.forEach((each, i) => each.setAttribute('aria-pressed', i === chosen()));
    return made;
  };
  const users = choices(() => user, i => { user = i; }), usable = choices(() => used, i => { used = i; });
  function update() {
    users.update();
    usable.update();
    said.textContent = used <= user ? 'Allowed.' : `Not allowed. A ${ROLES[user]} module cannot import a ${ROLES[used]} module.`;
    said.classList.toggle('failed', used > user);
  }
  // listed as the page lists them: shell, state, pure
  figure.append(element('div', { className: 'drawing-bar' }, 'A', ...users.toReversed(), 'module importing a', ...usable.toReversed(), 'module'), said);
  update();
}

const DRAWINGS = { flow, match, gardeners, every, run, checked, once, tasks, modules };

await fonts;
for (const figure of document.querySelectorAll('figure.drawing')) {
  const example = exampleAfter(figure), changed = DRAWINGS[figure.dataset.drawing](figure, example);
  if (changed) example?.addEventListener('trellis:change', changed);
}
