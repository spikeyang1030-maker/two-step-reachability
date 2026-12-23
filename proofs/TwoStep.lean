import TwoStep.Reachability
import TwoStep.Optimum

/-!
The scalar score compared in the slope optimization is exactly four times
the squared peak of the two inputs in the normalized system.
-/

namespace TwoStep
open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLT R]

theorem normalized_score (k d x y a b : R) (hk : k ≠ 0) (hd : 0 < d)
    (unit : d^2 = 1 + k^2) (hx : a + b = d * x) (hy : k * (b - a) = d * y) :
    Optimum.score (magnitude x) (magnitude y) (magnitude k) = 4 * (peak a b)^2 := by
  have norm : d^2 = 1 + (magnitude k)^2 := by unfold magnitude; grind
  rw [peak_formula k d x y a b hk hd hx hy]
  exact Optimum.score_eq_four_peak_sq _ _ _ d norm

end TwoStep
