'use strict';
const el = (id) => document.getElementById(id);
const sliders = ['k', 'x', 'y'].map(el);
const normalized = el('normalized');
const originalPresets = [
  [0.5, 1.2, 0.4],
  [0.25, 1.2, 0.4],
  [0, 1.2, 0.4],
  [0, 1.2, 0],
];
const unitPresets = [
  [0.75, 1.2, 0.3],
  [0.25, 1.2, 0.3],
  [0, 1.2, 0.3],
  [0, 1.2, 0],
];
const presets = () => (normalized.checked ? unitPresets : originalPresets);
const buttons = [...el('examples').children];
const fmt = (n) => String(+n.toFixed(4));
// At k=0.65 a force of 1.000021… would otherwise read as exactly 1.
function formatLimit(value, limit) {
  const gap = Math.abs(Math.abs(value) - limit);
  return gap > 1e-10 && gap < 0.00005 ? value.toFixed(5) : fmt(value);
}
const xy = ([x, y]) => [300 + 94 * x, 265 - 94 * y].join(',');
const point = ([x, y]) => '(' + fmt(x) + ', ' + fmt(y) + ')';
function label(x, y, str, anchor = 'middle') {
  return (
    '<text x="' +
    x +
    '" y="' +
    y +
    '" text-anchor="' +
    anchor +
    '" stroke="#f8fbfa" stroke-width="3" paint-order="stroke">' +
    str +
    '</text>'
  );
}
for (const n of [-2, -1, 1, 2]) {
  el('ticks').innerHTML += label(300 + 94 * n, 288, n) + label(284, 270 - 94 * n, n, 'end');
}
function render() {
  const values = sliders.map((s) => s.valueAsNumber);
  const [k, x, y] = values;
  const unit = normalized.checked;
  const r = reach(k, x, y, unit);
  const [dx, dy] = r.vector;
  el('vector').textContent = unit ? '(1, k) / √(1+k²)' : '(1, k)';
  el('length').textContent = '向量长度 ' + fmt(Math.hypot(dx, dy));
  sliders.forEach((s, i) => (el(s.id + 'v').textContent = fmt(values[i])));
  buttons.forEach((btn, i) =>
    btn.setAttribute(
      'aria-pressed',
      presets()[i].every((v, j) => v === values[j]),
    ),
  );
  el('comparison').hidden = !unit || r.flat;
  el('outline').innerHTML = '';
  if (unit && !r.flat) {
    const original = reach(k, x, y);
    el('outline').innerHTML =
      '<polygon points="' +
      original.vertices.map(xy).join(' ') +
      '" fill="none" stroke="#687983" stroke-width="2" stroke-dasharray="5 5"/>';
    el('comparison').textContent =
      '归一化前 · 面积 ' + fmt(original.area) + ' · 目标' + (original.ok ? '可达' : '不可达');
  }
  el('shape').innerHTML = r.flat
    ? '<path d="M112 265H488" stroke="#008670" stroke-width="8" stroke-linecap="round"/>'
    : '<polygon points="' +
      r.vertices.map(xy).join(' ') +
      '" fill="#7cdac2" fill-opacity=".44" stroke="#008670" stroke-width="3"/>';
  const arrow = (t) =>
    '<path d="M300 265L' +
    xy([dx, t]) +
    '" stroke="#4164b8" stroke-width="3.5" stroke-dasharray="7 4" marker-end="url(#arrow)"/>';
  const tag = (t, s) => {
    const tx = 300 + 94 * dx + 24;
    const ty = 265 - 94 * t + (t < 0 ? 22 : -22);
    // Keep the label clear of the target, including its translucent halo.
    const close =
      Math.abs(tx - (300 + 94 * x)) < (r.flat ? 50 : 30) && Math.abs(ty - (265 - 94 * y)) < 28;
    return label(tx + (close ? (r.flat ? 84 : 60) : 0), ty + 5, s);
  };
  el('vectors').innerHTML =
    (r.flat
      ? arrow(0) + tag(0, 'u₀、u₁')
      : arrow(-dy) + arrow(dy) + tag(-dy, 'u₀') + tag(dy, 'u₁')) +
    '<circle cx="300" cy="265" r="4" fill="#153848"/>';
  el('dot').setAttribute('transform', 'translate(' + xy([x, y]) + ')');
  el('dimension').textContent = r.flat ? '线段 · 两个方向重合' : '菱形 · 两个方向独立';
  el('area').textContent = '面积 ' + fmt(r.area);
  el('answer').classList.toggle('no', !r.ok);
  const boundary = Math.abs(r.demand - 2) < 1e-10;
  el('status').textContent = r.ok
    ? '可达 · ' + (r.flat ? '在线段上' : boundary ? '在边界上' : '在菱形内')
    : '不可达 · ' + (r.offLine ? '偏离横轴' : '推力超限');
  el('test').textContent = r.offLine
    ? 'k = 0，纵坐标只能为 0。'
    : (r.flat ? '|x|' : unit ? '√(1+k²) (|x| + |y/k|)' : '|x| + |y/k|') +
      ' = ' +
      formatLimit(r.demand, 2) +
      (boundary ? '' : r.ok ? ' < 2' : ' > 2');
  el('pair').textContent = '目标 ' + point([x, y]);
  const best = bestSlope(x, y, unit);
  const optimalK = k < 0 ? -best.k : best.k;
  const result = best.peak > 1 + 1e-10 ? '，所有刻度都超限。' : '，可以到达。';
  el('optimum').textContent =
    '滑块范围内，k = ' +
    fmt(optimalK) +
    ' 时所需峰值推力最小，为 ' +
    formatLimit(best.peak, 1) +
    result;
  el('forces').hidden = r.offLine;
  document.querySelectorAll('.force').forEach((row, i) => {
    const v = i ? r.b : r.a;
    const size = (Math.min(1.5, Math.abs(v)) * 100) / 3;
    const over = Math.abs(v) > 1 + 1e-10;
    row.querySelector('.rail div').style.cssText =
      'left:' +
      (v < 0 ? 50 - size : 50) +
      '%;width:' +
      size +
      '%;background:' +
      (over ? '#cc4a22' : '#008778');
    row.querySelector('b').textContent = v === null ? '—' : formatLimit(v, 1);
    row.querySelector('b').style.color = over ? '#ac3410' : '#07594f';
  });
  const mid = r.ok ? step([0, 0], k, r.a, unit) : null;
  el('proof').textContent = r.ok
    ? (r.flat ? '均分推力。' : '') +
      '第一步 ' +
      point(mid) +
      '，第二步 ' +
      point(step(mid, k, r.b, unit)) +
      '。'
    : r.offLine
      ? '增大斜率的绝对值，或把目标移到绿色线段上。'
      : r.flat
        ? '即使两次同向用尽推力，横坐标的绝对值也最多为 2。'
        : '唯一解中至少一次推力的绝对值超过 1。把橙点移回菱形内试试。';
}
function selectPreset(i) {
  sliders.forEach((s, j) => (s.value = presets()[i][j]));
  render();
}
buttons.forEach((b, i) => (b.onclick = () => selectPreset(i)));
normalized.onchange = render;
el('optimize').onclick = () => {
  const [k, x, y] = sliders.map((s) => s.valueAsNumber);
  const best = bestSlope(x, y, normalized.checked);
  el('k').value = k < 0 ? -best.k : best.k;
  render();
};
el('reset').onclick = () => {
  normalized.checked = false;
  selectPreset(0);
};
sliders.forEach((s) => (s.oninput = render));
const plot = el('plot');
function move(e) {
  const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(plot.getScreenCTM().inverse());
  el('x').value = ((p.x - 300) / 94).toFixed(1);
  el('y').value = ((265 - p.y) / 94).toFixed(1);
  render();
}
plot.onpointerdown = (e) => {
  if (e.isPrimary && e.button === 0) {
    plot.setPointerCapture(e.pointerId);
    move(e);
  }
};
plot.onpointermove = plot.onpointerup = (e) => {
  if (plot.hasPointerCapture(e.pointerId)) move(e);
};
selectPreset(0);
