# Where can two bounded inputs take you?

[中文说明](README.md) · [Download the source ZIP](https://github.com/spikeyang1030-maker/two-step-reachability/archive/refs/heads/main.zip)

For a classroom copy, [download the single HTML file](https://github.com/spikeyang1030-maker/two-step-reachability/releases/download/v1.0.0/two-step-reachability.html). The [Lean 4 proofs](proofs/) are optional.

Extract the ZIP and open `index.html` in a browser. The interface is in Chinese. It runs entirely offline with no installation. Use the three sliders for the slope **k** and target coordinates **x**, **y**, or drag the orange point. The green diamond includes every target you can reach in exactly two steps.

## Try a prediction

1. Start with the default target (1.2, 0.4) and slope 0.5. The required inputs are 0.2 and 1. The target lies on the edge of the diamond.
2. Select **输入向量归一化** to make the input vector a unit vector. Its direction stays fixed. The old boundary is dashed. The new area is 3.2, down from 4. The second input now needs to be about 1.118 and exceeds its limit.
3. Click **试试最省力的斜率** to minimize the largest absolute input across the slider ticks. Even the best tick, 0.70, needs about 1.0812. Try slope 1. The diamond has its largest area here, but that does not minimize the effort for this particular target.
4. Click **恰好到达** for a reachable boundary case under normalization. Reverse the sign of the slope to swap the inputs. Click **重置** to reset.

## Check the calculation

Start at the origin. Each step reflects the state across the horizontal axis and adds an input along the vector (1, k) / d. Each input can vary independently from −1 to 1. Set d = 1 by default, or d = √(1 + k²) for normalization.

After two steps, d(x, y) = u₀(1, −k) + u₁(1, k). The blue arrows show these two unit-input contributions to the **final** state. For nonzero k the solution is unique.

    u₀ = d(x − y/k)/2
    u₁ = d(x + y/k)/2
    max(|u₀|, |u₁|) = d(|x| + |y/k|)/2

The target is reachable precisely when that maximum is at most 1. At k = 0 the diamond collapses to a horizontal segment from −2 to 2. Splitting the input evenly minimizes the peak on that segment.

For normalized inputs and nonzero y, put s = |k|. The derivative of the peak has the sign of |x|s³ − |y|. When 0 < |y| < |x|, the continuous optimum is the cube root of |y/x|. Compare the ticks on both sides. For (1.9, 0.1), rounding the continuous optimum gives 0.35, but 0.40 needs less force.

## Why a finer slider cannot rescue the first target

Let s = |k|. Swap the two inputs for a negative slope and call the resulting second input v. The equations for the target (6/5, 2/5) imply (3s + 1)d = 5sv. With normalization and |v| ≤ 1, the left side below must be nonpositive.

    4[(3s + 1)²(1 + s²) − 25s²] = (6s² − 1)² + 24s(s − 1)² + 3

The right side is at least 3. This rules out every finite slope, even outside the slider range. The proof avoids division by s and includes zero.

## Reproduce or share

Node.js is only needed for development. Run `node check.cjs` to verify 213,282 slider combinations against an integer calculation and 5,202 optimal-slope queries against an independent minimizer. Run `node pack.cjs` for a standalone classroom copy in `dist/two-step-reachability.html`.

[MIT license](LICENSE). Implementation, derivations and checks by OpenAI Codex with authorization from the account owner.
