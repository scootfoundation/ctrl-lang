// Draws trained plants on a canvas the way old fruit manuals were engraved:
// there are no greys, only ink lines that swell where the light does not reach.
//
// Everywhere on the site the trellis is code as it was written, so it is straight
// and still, and the plant is that code running. A blossom is an operation, a pear
// its answer, a tie the handler that holds it, and a cut stem is `final`. Red is
// only for what does not compile.

export const INK = '#18261d', RED = '#b92a19';
let PAPER = '#f1f4ee';   // of whatever the canvas being painted lies on
const PEAR = '#ecd976';
const NAMES = 'italic 17px Playfair', CODE = '13px "Spline Sans Mono"';
const TURN = Math.PI * 2;

export const clamp = (value, low = 0, high = 1) => Math.max(low, Math.min(high, value));
export const lerp = (a, b, t) => a + (b - a) * t;
export const ease = t => 1 - (1 - clamp(t)) ** 3;
// how far t is between two points in time
export const part = (from, to, t) => clamp((t - from) / (to - from));

// the same numbers every time, so that a drawing does not change when it is drawn again
export function random(seed) {
  return () => {
    seed = seed + 0x6D2B79F5 | 0;
    let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}

// ---- curves

// A smooth curve through points, as evenly spaced samples [x, y]. Each also has
// its angle, and `at`, how far along the curve it is.
export function curve(points, step = 2) {
  const fine = [];
  for (let i = 0; i < points.length - 1; i++) {
    const [p1, p2] = [points[i], points[i + 1]], p0 = points[i - 1] ?? p1, p3 = points[i + 2] ?? p2;
    const count = Math.max(4, Math.ceil(Math.hypot(p2[0] - p1[0], p2[1] - p1[1]) / 2));
    for (let k = 0; k < count; k++) {
      const t = k / count;
      fine.push([0, 1].map(d => 0.5 * (2 * p1[d] + (p2[d] - p0[d]) * t
        + (2 * p0[d] - 5 * p1[d] + 4 * p2[d] - p3[d]) * t ** 2 + (3 * p1[d] - p0[d] - 3 * p2[d] + p3[d]) * t ** 3)));
    }
  }
  fine.push(points.at(-1));
  const samples = [[...fine[0]]];
  let needed = step;
  for (let i = 1; i < fine.length; i++) {
    let [x, y] = fine[i - 1];
    const [toX, toY] = fine[i];
    let left = Math.hypot(toX - x, toY - y);
    while (left >= needed && left > 0) {
      x += (toX - x) * needed / left;
      y += (toY - y) * needed / left;
      samples.push([x, y]);
      left = Math.hypot(toX - x, toY - y);
      needed = step;
    }
    needed -= left;
  }
  samples.forEach((sample, i) => {
    const a = samples[Math.max(0, i - 1)], b = samples[Math.min(samples.length - 1, i + 1)];
    sample.angle = Math.atan2(b[1] - a[1], b[0] - a[0]);
    sample.at = i / Math.max(1, samples.length - 1);
  });
  return samples;
}

function trace(c, points, close) {
  c.beginPath();
  points.forEach(([x, y], i) => i ? c.lineTo(x, y) : c.moveTo(x, y));
  if (close) c.closePath();
}

export function line(c, points, width, ink = INK) {
  c.lineWidth = width;
  c.strokeStyle = ink;
  trace(c, points);
  c.stroke();
}

function shape(c, points, fill, width, ink = INK) {
  trace(c, points, true);
  c.fillStyle = fill;
  c.fill();
  c.lineWidth = width;
  c.strokeStyle = ink;
  c.stroke();
}

// the two sides of a line which is `width(at)` wide
function sides(points, width) {
  const left = [], right = [];
  points.forEach((point, i) => {
    const a = points[Math.max(0, i - 1)], b = points[Math.min(points.length - 1, i + 1)];
    const angle = Math.atan2(b[1] - a[1], b[0] - a[0]), half = width(i / (points.length - 1)) / 2;
    left.push([point[0] + Math.sin(angle) * half, point[1] - Math.cos(angle) * half]);
    right.push([point[0] - Math.sin(angle) * half, point[1] + Math.cos(angle) * half]);
  });
  return { left, right, all: left.concat(right.toReversed()) };
}

// the engraver's stroke: a line which swells and thins
export function stroke(c, points, width, ink = INK) {
  trace(c, sides(points, width).all, true);
  c.fillStyle = ink;
  c.fill();
}

const bulge = width => at => width * Math.sin(Math.PI * at);

// ---- parts of a plant

// half of a leaf's edge, along and across it, in lengths of the leaf
const EDGE = curve([[0, 0], [5, 10], [20, 25], [42, 30], [66, 23], [86, 10], [100, 0]], 1.6).map(([u, v]) => [u / 100, v / 100]);
const halfWidth = u => EDGE.reduce((best, [at, wide]) => Math.abs(at - u) < 0.02 ? Math.max(best, wide) : best, 0);

function leaf(c, { x, y, angle, length, bend, fold }, ink) {
  // a point `u` along the bent middle and `v` to one side of it
  const at = (u, v) => {
    const middle = angle + bend * u / 2, here = angle + bend * u;
    return [x + (Math.cos(middle) * u - Math.sin(here) * v) * length, y + (Math.sin(middle) * u + Math.cos(here) * v) * length];
  };
  const vein = (u, side) => {
    const end = Math.min(0.97, u + 0.2), wide = halfWidth(end) * 0.93 * side;
    return curve([at(u, 0), at(lerp(u, end, 0.45), wide * 0.52), at(end, wide)]);
  };
  const tooth = i => 1 + 0.03 * (i % 4);
  const outline = EDGE.map(([u, v], i) => at(u, -v * tooth(i))).concat(EDGE.map(([u, v], i) => at(u, v * fold * tooth(i))).reverse());
  shape(c, outline, PAPER, 0.8, ink);
  for (let i = 0; i < 35; i++) stroke(c, vein(0.04 + i / 35 * 0.82, fold), t => 0.85 - t * 0.55, ink);
  for (let i = 0; i < 7; i++) line(c, vein(0.06 + i / 7 * 0.74, -1), 0.45, ink);
  stroke(c, Array.from({ length: 13 }, (_, i) => at(i / 12, 0)), t => 1.5 - t, ink);
}

// a woody stem, with short lines curving round it from the side in shadow
export function branch(c, points, width, ink = INK, seed = 5) {
  const next = random(seed), edge = sides(points, at => width(at) * (1 + 0.05 * Math.sin(at * 40 + seed)));
  trace(c, edge.all, true);
  c.fillStyle = PAPER;
  c.fill();
  for (let i = 1; i < points.length; i++) {
    const point = points[i], before = points[i - 1], half = width(point.at) / 2;
    if (half < 1.6) continue;
    const along = Math.cos(point.angle), up = Math.sin(point.angle);
    const shadow = Math.abs(along) > 0.5 ? Math.sign(along) : up < 0 ? 1 : -1;
    for (const k of [0, 0.5]) {
      const reach = 0.5 + next() * 0.85, x = lerp(before[0], point[0], k), y = lerp(before[1], point[1], k);
      const at = across => [x + (-up * across * shadow + along * 0.35 * (1 - across ** 2)) * half,
        y + (along * across * shadow + up * 0.35 * (1 - across ** 2)) * half];
      stroke(c, [at(1), at(1 - reach * 0.5), at(1 - reach)], t => lerp(1.15, 0.1, t), ink);
    }
  }
  line(c, edge.left, 0.9, ink);
  line(c, edge.right, 1.3, ink);
}

// Plans a stem with leaves along a path. draw(c, grown) paints it, part grown or whole.
export function vine(path, { width = 7, taper = 0.3, size = 24, gap = 19, seed = 1, start = 0.02, side = 0 } = {}) {
  const next = random(seed), points = curve(path), count = Math.max(1, Math.floor(points.length * 2 / gap));
  const at = t => points[Math.round(clamp(t) * (points.length - 1))];
  const leaves = Array.from({ length: count }, (_, i) => {
    const place = lerp(start, 0.985, (i + 0.5) / count) + (next() - 0.5) * 0.3 / count;
    return { place, side: side || (i % 2 ? 1 : -1), turn: 0.75 + next() * 0.6, stalk: size * (0.3 + next() * 0.3),
      length: size * (0.72 + next() * 0.5) * (1 - place * 0.35), bend: (next() - 0.5) * 1.2, fold: 0.8 * (0.65 + next() * 0.5) };
  });
  return {
    draw(c, grown = 1, ink = INK) {
      if (grown <= 0) return;
      branch(c, points.slice(0, Math.max(2, Math.ceil(points.length * grown))), t => width * (1 - t * grown * taper) * ease((1 - t) * grown * 6 + 0.15), ink);
      for (const each of leaves) {
        const open = ease((grown - each.place) * 7);
        if (open < 0.03) continue;
        const [x, y] = at(each.place), angle = at(each.place).angle + each.side * each.turn, stalk = each.stalk * open;
        const lean = angle - each.side * 0.3, end = [x + Math.cos(angle) * stalk, y + Math.sin(angle) * stalk];
        stroke(c, curve([[x, y], [x + Math.cos(lean) * stalk / 2, y + Math.sin(lean) * stalk / 2], end]), t => 1.5 - t * 0.5, ink);
        leaf(c, { ...each, x: end[0], y: end[1], angle: angle + each.bend * 0.3, length: each.length * open }, ink);
      }
    },
  };
}

// a thin side shoot, for what an operation sends to its handler
export const shoot = (path, seed) => vine(path, { width: 2.6, taper: 0.35, size: 15, gap: 22, seed });

// how wide a pear is on the way down, in heights of the pear
const SIDE = curve([[0, 5], [4, 7.5], [14, 11], [28, 15], [44, 24], [60, 34], [76, 38], [90, 32], [98, 17], [100, 3]], 1).map(([v, w]) => [v / 100, w / 100]);

export function pear(c, x, y, size, ink = INK, fill = PEAR) {
  if (size < 1) return;
  c.save();
  c.translate(x, y);
  const top = size * 0.22, gap = Math.max(1.7, size / 34);
  const outline = SIDE.map(([v, w]) => [-w * size, top + v * size]).concat(SIDE.map(([v, w]) => [w * size, top + v * size]).reverse());
  stroke(c, curve([[size * 0.05, 0], [size * 0.015, size * 0.1], [0, top + 2]]), t => 2.4 - t * 0.9, ink);
  trace(c, outline, true);
  c.fillStyle = fill;
  c.fill();
  c.save();
  c.clip();
  // each line goes round the fruit, and is as thick as that place is dark
  for (let down = -gap * 4; down < size; down += gap) {
    const v = clamp(down / size, 0.005, 0.995), radius = SIDE.find(([at]) => at >= v)[1] * size;
    const facing = s => Math.sqrt(Math.max(0, 1 - s * s));
    const points = Array.from({ length: 29 }, (_, i) => i / 14 - 1).map(s => [s * radius, top + down + facing(s) * radius * 0.3]);
    stroke(c, points, t => {
      const s = t * 2 - 1, light = facing(s) * 0.72 - s * 0.55 - (v - 0.45) * 0.55;
      return clamp((0.78 - light) * 1.05, 0, 0.92) * gap * 1.05;
    }, ink);
  }
  c.restore();
  line(c, [...outline, outline[0]], 1, ink);
  for (let i = -2; i <= 2; i++) stroke(c, [[i * 1.2, top + size - 1], [i * 2.6, top + size + 3 - Math.abs(i)]], t => 1.8 - 1.5 * t, ink);
  c.restore();
}

// stands on a stem at x, y
export function blossom(c, x, y, size) {
  if (size < 1) return;
  line(c, [[x, y], [x, y - size * 0.9]], 1.6);
  y -= size * 1.5;
  for (let i = 0; i < 5; i++) {
    const angle = 0.3 + i / 5 * TURN, long = size * 0.95;
    const at = (u, v) => [x + (Math.cos(angle) * u - Math.sin(angle) * v) * long, y + (Math.sin(angle) * u + Math.cos(angle) * v) * long];
    const edge = curve([[3, 3], [25, 28], [60, 56], [88, 47], [102, 23], [90, 0]], 3).map(([u, v]) => [u / 100, v / 100]);
    shape(c, edge.map(([u, v]) => at(u, -v)).concat(edge.map(([u, v]) => at(u, v)).reverse()), '#fff', 0.8);
    for (let k = -2; k <= 2; k++) line(c, curve([at(0.2, k * 0.03), at(0.45, k * 0.08), at(0.62 - Math.abs(k) * 0.05, k * 0.13)]), 0.4);
  }
  for (let i = 0; i < 14; i++) {
    const angle = 0.5 + i / 14 * TURN, long = size * (0.2 + 0.065 * (i % 3)), end = [x + Math.cos(angle) * long, y + Math.sin(angle) * long];
    line(c, [[x, y], end], 0.5);
    c.beginPath();
    c.arc(...end, Math.max(0.8, size * 0.035), 0, TURN);
    c.fillStyle = INK;
    c.fill();
  }
}

// ---- the trellis

export function wire(c, from, to, y) {
  for (const side of [-1.2, 1.2]) line(c, [[from, y + side], [to, y + side]], 0.8);
  for (let x = from; x < to - 2; x += 5) line(c, [[x, y + 1.2], [x + 2.4, y - 1.2]], 0.5);
}

export function post(c, x, top, bottom, half = 4.5) {
  const next = random(Math.round(x));
  c.fillStyle = PAPER;
  c.fillRect(x - half, top, half * 2, bottom - top);
  line(c, [[x - half, bottom], [x - half, top], [x + half, top]], 0.9);
  line(c, [[x + half, top], [x + half, bottom]], half / 3);
  if (half < 4) return;
  for (let i = 0; i < (bottom - top) / 5; i++) {
    const grainX = x + half - next() * next() * half * 2, grainY = lerp(top, bottom, next());
    line(c, [[grainX, grainY], [grainX, Math.min(bottom, grainY + 8 + next() * 26)]], 0.55);
  }
}

// twine round a rail
export function tie(c, x, y, scale = 1) {
  const place = ([dx, dy]) => [x + dx * scale, y + dy * scale];
  for (let i = -2; i <= 2; i++) {
    c.beginPath();
    c.ellipse(x + i * 2.4 * scale, y, 2 * scale, 7.5 * scale, 0.15, 0, TURN);
    c.fillStyle = PEAR;
    c.fill();
    c.lineWidth = 0.9;
    c.strokeStyle = INK;
    c.stroke();
  }
  for (const end of [[[0, 6], [-3, 13], [-9, 17]], [[1, 6], [5, 13], [4, 20]]]) {
    const points = curve(end.map(place), 1);
    line(c, points, 2.4 * scale);
    line(c, points, 1.1 * scale, PEAR);
  }
}

// the clean end of a pruned stem
export function cut(c, x, y) {
  c.strokeStyle = INK;
  c.fillStyle = '#fff';
  for (const [wide, high, width] of [[3, 7, 1.3], [1.3, 3.4, 0.6]]) {
    c.beginPath();
    c.ellipse(x, y, wide, high, -0.25, 0, TURN);
    c.fill();
    c.lineWidth = width;
    c.stroke();
  }
}

export function soil(c, from, to, y, seed) {
  const next = random(seed), wide = to - from;
  stroke(c, curve([[from, y + 2], [from + wide * 0.3, y - 2], [from + wide * 0.7, y + 1], [to, y]], 4), t => 0.5 + bulge(1.4)(t));
  for (let i = 0; i < wide / 2.1; i++) {
    const x = from + wide * next(), deep = next() * next() * 22 * Math.sin(Math.PI * (x - from) / wide), long = 5 + next() * 13;
    stroke(c, [[x, y + 3 + deep], [x + long / 2, y + 4.2 + deep], [x + long, y + 3 + deep]], bulge(1.5));
  }
}

// a glass bell, drawn only where the light turns along its sides
export function bell(c, x, y, wide, high) {
  const half = wide / 2;
  const side = way => curve([[1.08 * half, 0], [half, -12], [0.97 * half, -high * 0.5], [0.8 * half, -high * 0.78], [0.4 * half, -high * 0.95], [5, -high]]
    .map(([dx, dy]) => [x + dx * way, y + dy]));
  const inside = (points, scale) => points.map(([px, py]) => [x + (px - x) * scale, py]);
  const [left, right] = [side(-1), side(1)];
  line(c, left, 1);
  line(c, right, 1.7);
  for (let i = 1; i < 13; i++) {
    const lines = inside(right, 1 - i * 0.028).slice(4 + i * 2, right.length - 5 - i * 3);
    if (lines.length > 3) stroke(c, lines, bulge(1.25 * (1 - i / 14)));
  }
  for (let i = 1; i < 6; i++) stroke(c, inside(left, 1 - i * 0.035).slice(12 + i * 3, Math.floor(left.length * 0.55)), bulge(0.8));
  c.strokeStyle = INK;
  c.lineWidth = 1.3;
  c.beginPath();
  c.ellipse(x, y, half * 1.08, 9, 0, 0, Math.PI);
  c.stroke();
  c.save();
  c.translate(x, y - high - 11);
  c.beginPath();
  c.arc(0, 0, 10, 0, TURN);
  c.fillStyle = PAPER;
  c.fill();
  c.stroke();
  c.clip();
  for (let i = -9; i < 10; i += 2) stroke(c, [[-9, i], [0, i + 3], [9, i]], t => clamp(t * 1.9 - 0.5 + i * 0.03, 0, 1.6));
  c.restore();
}

// a glazed frame on a low wooden box; `inside` draws what grows behind the glass
export function frame(c, x, y, wide, inside) {
  const left = x - wide / 2, right = x + wide / 2, top = y - 132, box = y - 34, next = random(12);
  const plank = (x0, y0, x1, y1) => shape(c, [[x0, y0], [x1, y0], [x1, y1], [x0, y1]], PAPER, 1.2);
  inside();
  plank(left, box, right, y + 2);
  line(c, [[left, box + 18], [right, box + 18]], 0.9);
  for (let i = 0; i < 60; i++) {
    const grainX = left + next() * (wide - 44), grainY = box + 3 + next() * 31;
    stroke(c, [[grainX, grainY], [grainX + 18, grainY + next() * 1.4 - 0.7], [grainX + 34 + next() * 8, grainY]], bulge(1.1));
  }
  for (let i = 0; i <= 3; i++) post(c, lerp(left, right, i / 3), top, box, 3);
  plank(left - 8, top - 8, right + 8, top + 1);
  for (let i = 1; i <= 3; i++) for (let k = 0; k < 5; k++) {
    const shine = lerp(left, right, i / 3) - 12 - k * 6;
    stroke(c, [[shine, top + 8 + k * 2], [shine - 4.5, top + 21], [shine - 9, top + 34 - k * 3]], bulge(0.9));
  }
}

export function rain(c, x, y, wide, high) {
  const next = random(44);
  for (let i = 0; i < 46; i++) {
    const dropX = x + next() * wide, dropY = y + next() * high, long = 12 + next() * 16;
    stroke(c, [[dropX, dropY], [dropX - long * 0.38, dropY + long]], t => 1.1 * t);
  }
}

// ---- the page

// `name` is for the names of functions and types, and the rest is code
export function label(c, text, x, y, { name = false, align = 'left', ink = INK } = {}) {
  c.font = name ? NAMES : CODE;
  c.textAlign = align;
  c.textBaseline = 'middle';
  c.lineWidth = 6;
  c.strokeStyle = PAPER;
  c.strokeText(text, x, y);
  c.fillStyle = ink;
  c.fillText(text, x, y);
}

// labels are drawn, so their fonts have to be there first; without them others will do
export const fonts = Promise.race([
  Promise.all([document.fonts.load(NAMES), document.fonts.load(CODE)]).catch(() => {}),
  new Promise(done => setTimeout(done, 3000)),
]);

// Keeps a canvas as sharp as the screen and as large as its box. Gives a function
// which draws it again.
export function plate(canvas, draw) {
  const c = canvas.getContext('2d');
  let wide = 0, high = 0;
  const paint = () => {
    if (!wide) return;
    PAPER = getComputedStyle(canvas).getPropertyValue('--paper').trim() || PAPER;
    c.setTransform(canvas.width / wide, 0, 0, canvas.height / high, 0, 0);
    c.clearRect(0, 0, wide, high);
    c.lineCap = c.lineJoin = 'round';
    draw(c, wide, high);
  };
  new ResizeObserver(() => {
    const [w, h] = [canvas.clientWidth, canvas.clientHeight];
    if (!w || !h || (w === wide && h === high)) return;
    [wide, high] = [w, h];
    const sharp = Math.max(2, devicePixelRatio);
    canvas.width = Math.round(w * sharp);
    canvas.height = Math.round(h * sharp);
    paint();
  }).observe(canvas);
  return paint;
}

// Calls step with 0 to 1 over a time. Gives a function that stops it.
export function animate(time, step) {
  if (matchMedia('(prefers-reduced-motion: reduce)').matches) {
    step(1);
    return () => {};
  }
  const start = performance.now();
  let frame = requestAnimationFrame(function next() {
    const t = clamp((performance.now() - start) / time);
    step(t);
    if (t < 1) frame = requestAnimationFrame(next);
  });
  return () => cancelAnimationFrame(frame);
}
