import Init

/-!
# Least peak thrust in two steps

Write a = |x|, b = |y| and s = |k|. For s > 0 the normalized peak is
F(s) = d (a + b/s) / 2, where d > 0 and d² = 1 + s². We compare 4 F(s)²
to avoid square roots. The argument works in any linearly ordered field.
When a root is needed, the caller supplies it and its defining equation.

For b > 0 a zero slope cannot reach the target. For b = 0 the value at
zero comes separately from equal thrusts, giving peak a/2.
-/

open Std Lean.Grind Lean.Grind.OrderedRing

namespace TwoStep.Optimum

variable {R : Type u} [Field R] {a b s t : R}

def score (a b s : R) : R := (1 + s^2) * (a + b / s)^2

theorem origin (s : R) : score 0 0 s = 0 := by
  unfold score
  rw [Field.div_eq_mul_inv, Semiring.zero_mul]
  grind

/-- For a horizontal target the unnormalized peak equals the equal split at zero. -/
theorem unnormalized_horizontal (a s : R) : (a + 0 / s) / 2 = a / 2 := by
  rw [Field.div_eq_mul_inv (a := 0), Semiring.zero_mul]
  grind

private theorem clearDenominator (a b : R) (hs : s ≠ 0) :
    score a b s * s^2 = (a * s + b)^2 * (1 + s^2) := by
  unfold score
  have := Field.div_mul_cancel (x := b) hs
  grind

/-- The last term vanishes at a cubic root and also controls both sides of it. -/
theorem gap (a b : R) (hs : s ≠ 0) (ht : t ≠ 0) :
    (score a b s - score a b t) * (s^2 * t^2) =
      (s - t)^2 * ((a * s * t)^2 + b^2 + 2 * s * a * t^2 * (a * t + b)) +
      2 * s * (a * t + b) * ((s - t) * (a * t^3 - b)) := by
  have := clearDenominator a b hs
  have := clearDenominator a b ht
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- At distinct positive slopes the first term in the gap is strictly positive. -/
theorem score_lt_of_sign (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) (h : 0 ≤ (s - t) * (a * t^3 - b)) :
    score a b t < score a b s := by
  have hs2 := sq_pos (Preorder.ne_of_gt hs)
  have ht2 := sq_pos (Preorder.ne_of_gt ht)
  rw [← OrderedAdd.sub_pos_iff, ← Field.IsOrdered.mul_lt_mul_iff_of_pos_right (mul_pos hs2 ht2),
      Semiring.zero_mul, gap a b (Preorder.ne_of_gt hs) (Preorder.ne_of_gt ht)]
  have hdiff : 0 < (s - t)^2 := sq_pos (by grind)
  have hbase : 0 < (a * s * t)^2 + b^2 := by
    have := sq_nonneg (a := a * s * t)
    have := sq_pos (Preorder.ne_of_gt hb)
    grind
  have hp : 0 ≤ a * t + b := by
    have := mul_nonneg ha (Preorder.le_of_lt ht)
    grind
  have hc : 0 ≤ 2 * s := by grind
  have haux := mul_nonneg (mul_nonneg (mul_nonneg hc ha) (Preorder.le_of_lt ht2)) hp
  have hpos : 0 < (a * s * t)^2 + b^2 + 2 * s * a * t^2 * (a * t + b) := by grind
  have h₁ := mul_pos hdiff hpos
  have h₂ := mul_nonneg (mul_nonneg hc hp) h
  grind

/-- A positive cube root of b/a lies below 1 and uniquely minimizes the score. -/
theorem cube_root_min (hb : 0 < b) (hba : b < a) (ht : 0 < t) (heq : t^3 = b / a) :
    t < 1 ∧ ∀ s, 0 < s → s ≠ t → score a b t < score a b s := by
  have ha := Preorder.lt_trans hb hba
  have h : a * t^3 = b := by
    rw [CommRing.mul_comm, heq, Field.div_mul_cancel (Preorder.ne_of_gt ha)]
  constructor
  · -- If t ≥ 1 then a (t³ - 1) ≥ 0, contradicting b < a.
    apply Classical.byContradiction
    intro hx
    have h₁ : 0 ≤ t - 1 := by grind
    have h₂ : 0 ≤ t^2 + t + 1 := by
      have := sq_nonneg (a := t)
      grind
    have := mul_nonneg (Preorder.le_of_lt ha) (mul_nonneg h₁ h₂)
    grind
  · intro s hs hne
    apply score_lt_of_sign (Preorder.le_of_lt ha) hb hs ht hne
    rw [h]
    grind

theorem decreasing (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) (hst : s < t)
    (h : a * t^3 ≤ b) : score a b t < score a b s := by
  apply score_lt_of_sign ha hb hs (Preorder.lt_trans hs hst) (Preorder.ne_of_lt hst)
  exact mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

theorem increasing (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) (hts : t < s)
    (h : b ≤ a * t^3) : score a b t < score a b s := by
  apply score_lt_of_sign ha hb (Preorder.lt_trans ht hts) ht (Preorder.ne_of_gt hts)
  exact mul_nonneg (by grind) (by grind)

/-- When b ≥ a and b > 0 the unique optimum on (0, 1] is 1. -/
theorem endpoint (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) (hs : 0 < s) (h1 : s < 1) :
    score a b 1 < score a b s := by
  apply decreasing ha hb hs h1
  rw [Semiring.one_pow, Semiring.mul_one]
  exact h

/-- For adjacent positive ticks bracketing the root, every other tick loses
to at least one of them. Their two scores still need to be compared. -/
theorem outside_bracket {l r : R} (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s)
    (hl : 0 < l) (hlr : l < r) (hlo : a * l^3 ≤ b) (hhi : b ≤ a * r^3)
    (hout : s < l ∨ r < s) :
    score a b l < score a b s ∨ score a b r < score a b s := by
  rcases hout with hs' | hs'
  · exact .inl (decreasing ha hb hs hs' hlo)
  · exact .inr (increasing ha hb (Preorder.lt_trans hl hlr) hs' hhi)

/-- With a nonzero horizontal target, zero slope beats every positive slope. -/
theorem horizontal (ha : 0 < a) (hs : 0 < s) : a^2 < score a 0 s := by
  have := mul_pos (sq_pos (Preorder.ne_of_gt ha)) (sq_pos (Preorder.ne_of_gt hs))
  unfold score
  rw [Field.div_eq_mul_inv, Semiring.zero_mul]
  grind

theorem score_eq_four_peak_sq (a b s d : R) (hd : d^2 = 1 + s^2) :
    score a b s = 4 * (d * (a + b / s) / 2)^2 := by
  unfold score
  have h2 : (2 : R) ≠ 0 := by grind
  have := Field.div_mul_cancel (x := d * (a + b / s)) h2
  grind

/-- A strict score comparison gives a strict peak comparison.
Only the larger peak needs a sign assumption. -/
theorem peak_lt_of_score_lt {d e : R} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t)
    (he : 0 < e) (hd2 : d^2 = 1 + s^2) (he2 : e^2 = 1 + t^2)
    (h : score a b s < score a b t) :
    d * (a + b / s) / 2 < e * (a + b / t) / 2 := by
  rw [score_eq_four_peak_sq a b s d hd2, score_eq_four_peak_sq a b t e he2] at h
  have hsum : 0 < a + b / t := by
    rw [Field.div_eq_mul_inv]
    have := mul_pos hb (Field.IsOrdered.inv_pos_iff.mpr ht)
    grind
  have hpos : 0 < e * (a + b / t) / 2 := by
    rw [Field.div_eq_mul_inv]
    exact mul_pos (mul_pos he hsum) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
  apply Classical.byContradiction
  intro hle
  have := mul_nonneg (a := d * (a + b / s) / 2 - e * (a + b / t) / 2)
    (b := d * (a + b / s) / 2 + e * (a + b / t) / 2) (by grind) (by grind)
  grind

/-- Without normalization, every increase in positive slope reduces the peak. -/
theorem unnormalized (a : R) (hb : 0 < b) (hs : 0 < s) (hst : s < t) :
    (a + b / t) / 2 < (a + b / s) / 2 := by
  have ht := Preorder.lt_trans hs hst
  have h2 : (0 : R) < 2 := by grind
  simp only [Field.div_eq_mul_inv]
  apply mul_lt_mul_of_pos_right _ (Field.IsOrdered.inv_pos_iff.mpr h2)
  apply OrderedAdd.add_lt_right
  apply mul_lt_mul_of_pos_left _ hb
  rw [← Semiring.one_mul (t⁻¹), Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ ht,
      CommRing.mul_comm, Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hs, Semiring.one_mul]
  exact hst

end TwoStep.Optimum
