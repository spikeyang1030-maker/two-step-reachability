// MIT. x, y and k are finite and drawn from the sliders' grids.
function inputVector(k, normalized) {
  const s = normalized ? 1 / Math.sqrt(1 + k * k) : 1;
  return [s, k * s];
}
function step([x, y], k, u, normalized = false) {
  const [dx, dy] = inputVector(k, normalized);
  return [x + dx * u, -y + dy * u];
}
function reach(k, x, y, normalized = false) {
  const vector = inputVector(k, normalized);
  const [dx, dy] = vector;
  const flat = k === 0;
  const offLine = flat && y !== 0;
  const sum = x / dx;
  const difference = flat ? 0 : y / dy;
  const demand = offLine ? Infinity : Math.abs(sum) + Math.abs(difference);
  const ok = demand <= 2 + 1e-10;
  const a = offLine ? null : (sum - difference) / 2;
  const b = offLine ? null : (sum + difference) / 2;
  return {
    ok,
    flat,
    offLine,
    demand,
    a,
    b,
    vector,
    area: 8 * dx * Math.abs(dy),
    vertices: [
      [2 * dx, 0],
      [0, 2 * dy],
      [-2 * dx, 0],
      [0, -2 * dy],
    ],
  };
}
// demand is twice the minimum peak force, including over-limit solutions.
function bestSlope(x, y, normalized = false) {
  let best = { k: 0, peak: Infinity };
  for (let K = 0; K <= 20; ++K) {
    const k = K / 20;
    const peak = reach(k, x, y, normalized).demand / 2;
    if (peak < best.peak) best = { k, peak };
  }
  return best;
}
if (typeof module !== 'undefined') module.exports = { step, reach, bestSlope };
