// node check.cjs  (no packages required)
const assert = require('node:assert/strict');
const { step, reach, bestSlope } = require('./model.js');
const close = (a, b) => assert(Math.abs(a - b) < 1e-12, `${a} != ${b}`);

function checkGrid(normalized) {
  let count = 0,
    hits = 0,
    flatHits = 0,
    edge = 0,
    error = 0;
  for (let K = -20; K <= 20; ++K) {
    const k = K / 20;
    // Construct the unit vector from its angle, independently of the model.
    const angle = Math.atan(k);
    const dx = normalized ? Math.cos(angle) : 1;
    const dy = normalized ? Math.sin(angle) : k;
    const reference = reach(k, 0, 0, normalized);
    close(reference.vector[0], dx);
    close(reference.vector[1], dy);
    close(Math.hypot(...reference.vector), normalized ? 1 : Math.sqrt(1 + k * k));

    // Check all four corners, including the coincident pair at k=0.
    const v = reference.vertices;
    assert.equal(v.length, 4);
    const controls = [
      [1, 1],
      [-1, 1],
      [-1, -1],
      [1, -1],
    ];
    controls.forEach(([a, b], i) => {
      const mid = step([0, 0], k, a, normalized);
      close(mid[0], a * dx);
      close(mid[1], a * dy);
      const [p, q] = step(mid, k, b, normalized);
      close(p, v[i][0]);
      close(q, v[i][1]);
      close(p, (a + b) * dx);
      close(q, (b - a) * dy);
    });
    const det = v.reduce(
      (s, [x, y], i) => s + x * v[(i + 1) % 4][1] - y * v[(i + 1) % 4][0],
      0,
    );
    close(Math.abs(det) / 2, reference.area);
    if (normalized) close(reference.area, 4 * Math.abs(Math.sin(2 * angle)));

    for (let X = -25; X <= 25; X++)
      for (let Y = -25; Y <= 25; Y++) {
        // x=X/10, y=Y/10. Squaring removes the normalization radical.
        // Both sides are exact integers smaller than 2^53.
        const peak = Math.max(Math.abs(K * X - 20 * Y), Math.abs(K * X + 20 * Y));
        const left = normalized ? peak ** 2 * (400 + K * K) : peak;
        const right = normalized ? (400 * K) ** 2 : 20 * Math.abs(K);
        const expected = K === 0 ? Y === 0 && Math.abs(X) <= 20 : left <= right;
        const x = X / 10,
          y = Y / 10;
        const r = reach(k, x, y, normalized);
        assert.equal(r.ok, expected, JSON.stringify({ normalized, k, x, y }));
        assert.equal(r.flat, K === 0);
        assert.equal(r.offLine, K === 0 && Y !== 0);
        ++count;
        if (r.offLine) {
          assert.equal(r.demand, Infinity);
          assert.equal(r.a, null);
          assert.equal(r.b, null);
          continue;
        }
        // Even the displayed over-limit controls should reconstruct the target.
        if (!K) close(r.a, r.b);
        close(dx * (r.a + r.b), x);
        close(dy * (r.b - r.a), y);
        const force = Math.max(Math.abs(r.a), Math.abs(r.b));
        close(2 * force, r.demand);
        assert.equal(force <= 1 + 1e-10, expected);
        if (!r.ok) continue;
        ++hits;
        if (!K) ++flatHits;
        else if (left === right) ++edge;
        const mid = step([0, 0], k, r.a, normalized);
        const [p, q] = step(mid, k, r.b, normalized);
        error = Math.max(error, Math.abs(x - p), Math.abs(y - q));
      }
  }
  assert(error < 1e-12);
  console.log({ normalized, count, hits, flatHits, edge, error });
}

// Independent optimum from the derivative. Only the ticks bracketing
// the continuous minimum can win. Compare their squared peaks exactly.
function expectedBest(X, Y, normalized) {
  if (Y === 0) return { k: 0, peak: X / 20 };
  if (!normalized) return { k: 1, peak: (X + Y) / 20 };
  let hi = 1;
  while (hi < 20 && X * hi ** 3 < Y * 20 ** 3) ++hi;
  const lo = hi - 1;
  const numerator = (K) => (K * X + 20 * Y) ** 2 * (400 + K * K);
  const K = lo > 0 && numerator(lo) * hi ** 2 <= numerator(hi) * lo ** 2 ? lo : hi;
  return { k: K / 20, peak: Math.sqrt(numerator(K)) / (400 * K) };
}
function checkBest(normalized) {
  let count = 0,
    overLimit = 0;
  for (let X = -25; X <= 25; X++)
    for (let Y = -25; Y <= 25; Y++) {
      const { k, peak } = bestSlope(X / 10, Y / 10, normalized);
      const expected = expectedBest(Math.abs(X), Math.abs(Y), normalized);
      assert.equal(k, expected.k, JSON.stringify({ X, Y, normalized }));
      close(peak, expected.peak);
      const negative = reach(-k, X / 10, Y / 10, normalized);
      close(peak, Math.max(Math.abs(negative.a), Math.abs(negative.b)));
      ++count;
      if (peak > 1 + 1e-10) ++overLimit;
    }
  console.log({ normalized, bestSlopeChecks: count, overLimit });
}
for (const normalized of [false, true]) {
  checkGrid(normalized);
  checkBest(normalized);
}
assert.deepEqual(bestSlope(1.2, 0.4), { k: 1, peak: 0.8 });
assert.equal(bestSlope(1.2, 0.4, true).k, 0.7);
// Rounding the continuous optimum (0.374756...) to 0.35 loses to 0.4.
assert.equal(bestSlope(1.9, 0.1, true).k, 0.4);
assert.equal(reach(0.5, 1.2, 0.4).ok, true);
assert.equal(reach(0.5, 1.2, 0.4, true).ok, false);
assert.deepEqual(reach(0, 1.2, 0, true), reach(0, 1.2, 0));
const edge = reach(0.75, 1.2, 0.3, true);
assert(edge.ok);
close(edge.a, 0.5);
close(edge.b, 1);
const near = reach(0.65, 0.6, 0.7, true);
assert(!near.ok);
assert.equal(near.b.toFixed(5), '1.00002');
assert.equal(near.demand.toFixed(5), '2.00004');
