# Checking the two-step model in Lean

[中文实验与推导](../README.md) · [English walkthrough](../README.en.md)

With Lean 4.38.0-rc2 and Lake available, run **from this directory**

```sh
lake build --wfail
```

The project imports only Lean's `Init` and the two local modules. It has no external Lake packages. The first run through Elan may download the pinned toolchain. The interactive page runs without Lean.

## Read the proofs

| Statement | What it checks |
| --- | --- |
| [`two_steps`, `diamond`, `segment`](TwoStep/Reachability.lean) | The recurrence from the origin gives the endpoint equations for d ≠ 0. Bounded inputs exist exactly inside the closed diamond when k ≠ 0. When k = 0 and d = 1 the reachable set is the segment from −2 to 2. |
| [`equal_split`, `peak_formula`](TwoStep/Reachability.lean) | Equal inputs minimize peak effort on the segment. At a nonzero slope the pair solving the equations has peak d(\|x\| + \|y/k\|)/2 for d > 0. |
| [`default_example`, `normalized_example`](TwoStep/Reachability.lean) | The target (6/5, 2/5) is reachable at k = 1/2 with d = 1. No finite k works once d² = 1 + k². |
| [`area_ceiling`](TwoStep/Reachability.lean) | Given the diagonal-based area formula, the normalized area is at most 4, with equality exactly at \|k\| = 1. |
| [`normalized_score`](TwoStep.lean) | The scalar score compared by the optimization proof equals four times the squared peak for inputs satisfying the normalized endpoint equations. |
| [`cube_root_min`, `endpoint`, `horizontal`](TwoStep/Optimum.lean) | With a = \|x\| and b = \|y\|, the best positive normalized slope magnitude is the cube root of b/a for 0 < b < a. For b ≥ a and b > 0, the best magnitude in (0, 1] is 1. For a horizontal target the separate zero-slope solution applies. |
| [`outside_bracket`, `increasing`, `decreasing`](TwoStep/Optimum.lean) | When two adjacent positive ticks bracket the minimum, every positive tick outside the bracket loses to at least one of them. If the root is below the first positive tick, use monotonicity on its right. |

## Scope

These are algebraic statements over a linearly ordered field. Root-based comparisons assume the indicated positive roots and their defining equations. The files do not construct the real numbers or prove the existence of roots in every field. The slope comparison is about its magnitude. Reversing the sign exchanges the two inputs.

The [JavaScript checks](../check.cjs) separately exercise the grid and the optimizer. Lean does not verify browser behavior, floating-point tolerance or tie-breaking in the JavaScript loop.

中文读者可以从 `normalized_example` 入手。它直接排除了目标 (6/5, 2/5) 的所有归一化斜率，包含零和负数。`cube_root_min` 对给定的正立方根验证最优性。几何面积公式作为 `area_ceiling` 的前提。程序运行时的浮点数、取整和并列选择另用数值测试检查。
