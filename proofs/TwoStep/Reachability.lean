import Init

/-!
# Bounded inputs, a diamond and a target that cannot be reached

The two-step map is equivalent to a pair of linear equations. They give a
diamond for nonzero slopes and a segment at zero. The final example uses
a sum of squares to rule out (6/5, 2/5) under normalization at every slope.
-/

namespace TwoStep
open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Reflect across the horizontal axis and then push with scalar input u. -/
def step (k d : R) (z : R × R) (u : R) : R × R :=
  (z.1 + u / d, -z.2 + k * u / d)

/-- Endpoint equations after two steps with input vector (1, k) / d. -/
def Reachable (k d x y : R) : Prop :=
  ∃ a b : R, (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧
    a + b = d * x ∧ k * (b - a) = d * y

theorem two_steps (k d x y : R) (hd : d ≠ 0) :
    Reachable k d x y ↔
    ∃ a b : R, (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧
      step k d (step k d (0, 0) a) b = (x, y) := by
  have cancel (z : R) : z / d * d = z := Field.div_mul_cancel hd
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    refine ⟨a, b, ha, hb, ?_⟩
    simp only [step, Prod.mk.injEq]
    grind
  · rintro ⟨a, b, ha, hb, eq⟩
    simp only [step, Prod.mk.injEq] at eq
    exact ⟨a, b, ha, hb, by grind⟩

section
variable [DecidableLT R]

def magnitude (x : R) : R := if x < 0 then -x else x

private theorem mag_mul (a b : R) :
    magnitude (a * b) = magnitude a * magnitude b := by
  unfold magnitude
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have := OrderedRing.mul_nonneg_of_nonpos_of_nonpos
      (Preorder.le_of_lt ha) (Preorder.le_of_lt hb)
    grind
  · have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
      (Preorder.le_of_lt ha) (show 0 ≤ b by grind)
    grind
  · have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ a by grind) (Preorder.le_of_lt hb)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ b by grind)
    grind

def peak (a b : R) : R :=
  if magnitude a < magnitude b then magnitude b else magnitude a

theorem peak_identity (a b : R) :
    2 * peak a b = magnitude (a + b) + magnitude (b - a) := by
  unfold peak magnitude
  grind

/-- At slope zero the inputs need only sum to x. Splitting evenly minimizes the peak. -/
theorem equal_split (x : R) :
    2 * peak (x / 2) (x / 2) = magnitude x ∧
    ∀ a b, a + b = x → peak (x / 2) (x / 2) ≤ peak a b := by
  have half : x / 2 * 2 = x := Field.div_mul_cancel (by grind)
  have h : 2 * peak (x / 2) (x / 2) = magnitude x := by
    rw [peak_identity]
    unfold magnitude
    grind
  refine ⟨h, ?_⟩
  intro a b sum
  have hab := peak_identity a b
  have nonneg : 0 ≤ magnitude (b - a) := by unfold magnitude; grind
  grind

/-- Relate the actual input pair to the scalar objective used by the optimizer. -/
theorem peak_formula (k d x y a b : R) (hk : k ≠ 0) (hd : 0 < d)
    (hx : a + b = d * x) (hy : k * (b - a) = d * y) :
    peak a b = d * (magnitude x + magnitude y / magnitude k) / 2 := by
  have hd' : magnitude d = d := by unfold magnitude; grind
  have hk' : magnitude k ≠ 0 := by unfold magnitude; grind
  have sum := peak_identity a b
  rw [hx, mag_mul, hd'] at sum
  have diff := congrArg magnitude hy
  rw [mag_mul, mag_mul, hd'] at diff
  have := Field.div_mul_cancel (x := magnitude y) hk'
  have := Field.div_mul_cancel (x := d * (magnitude x + magnitude y / magnitude k))
    (show (2 : R) ≠ 0 by grind)
  grind

/-- The diamond test is equivalent to the existence of two admissible inputs. -/
theorem diamond (k d x y : R) (hk : k ≠ 0) :
    Reachable k d x y ↔ magnitude (d * x) + magnitude (d * y / k) ≤ 2 := by
  have hdiv : d * y / k * k = d * y := Field.div_mul_cancel hk
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    have diff : d * y / k = b - a := by grind
    rw [← hx, diff]
    unfold magnitude
    split <;> split <;> grind
  · intro h
    let a := (d * x - d * y / k) / 2
    let b := (d * x + d * y / k) / 2
    have two : (2 : R) ≠ 0 := by grind
    have ha : a * 2 = d * x - d * y / k := Field.div_mul_cancel two
    have hb : b * 2 = d * x + d * y / k := Field.div_mul_cancel two
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩
    · unfold magnitude at h
      grind
    · unfold magnitude at h
      grind
    · grind
    · have diff : b - a = d * y / k := by grind
      rw [diff]
      grind

/-- When k is zero and d is one, only a segment remains. -/
theorem segment (x y : R) :
    Reachable 0 1 x y ↔ y = 0 ∧ magnitude x ≤ 2 := by
  unfold magnitude
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    grind
  · intro h
    have half : x / 2 * 2 = x := Field.div_mul_cancel (by grind)
    exact ⟨x / 2, x / 2, by grind, by grind, by grind, by grind⟩

/-- With normalized inputs, the area formula attains its maximum at |k| = 1. -/
theorem area_ceiling (k d area : R) (hd : d^2 = 1 + k^2)
    (harea : area * d^2 = 8 * magnitude k) :
    area ≤ 4 ∧ (area = 4 ↔ magnitude k = 1) := by
  have hdpos : 0 < d^2 := by
    have := OrderedRing.sq_nonneg (a := k)
    grind
  have gap : (4 - area) * d^2 = 4 * (magnitude k - 1)^2 := by
    unfold magnitude at *
    grind
  constructor
  · rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hdpos]
    have := OrderedRing.sq_nonneg (a := magnitude k - 1)
    grind
  · constructor
    · intro he
      by_cases heq : magnitude k = 1
      · exact heq
      · have := OrderedRing.sq_pos (a := magnitude k - 1) (by grind)
        grind
    · grind

end

theorem default_example : Reachable (1 / 2 : R) 1 (6 / 5) (2 / 5) := by
  have h₅ : (5 : R) ≠ 0 := by grind
  have h₁ : (1 : R) / 5 * 5 = 1 := Field.div_mul_cancel h₅
  have hx : (6 : R) / 5 * 5 = 6 := Field.div_mul_cancel h₅
  have hy : (2 : R) / 5 * 5 = 2 := Field.div_mul_cancel h₅
  have hk : (1 : R) / 2 * 2 = 1 := Field.div_mul_cancel (by grind)
  exact ⟨1 / 5, 1, by grind⟩

private theorem impossible_nonneg (s d a b : R) (hs : 0 ≤ s)
    (hd : d^2 = 1 + s^2) (hb : -1 ≤ b ∧ b ≤ 1)
    (hx : 5 * (a + b) = 6 * d) (hy : 5 * s * (b - a) = 2 * d) : False := by
  have peak : (3 * s + 1) * d = 5 * s * b := by
    have := congrArg (fun z => s * z) hx
    grind
  have key : (3 * s + 1)^2 * (1 + s^2) = 25 * s^2 * b^2 := by
    rw [← hd]
    have := congrArg (fun z => z^2) peak
    grind
  have box : 0 ≤ (1 - b) * (1 + b) := OrderedRing.mul_nonneg (by grind) (by grind)
  have slack := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := s)) box
  have h₁ := OrderedRing.sq_nonneg (a := 6 * s^2 - 1)
  have h₂ := OrderedRing.mul_nonneg hs (OrderedRing.sq_nonneg (a := s - 1))
  -- 4 ((3s + 1)² (1 + s²) - 25s²) = (6s² - 1)² + 24s(s - 1)² + 3.
  -- The left side cannot be positive under the input bound.
  grind

/-- Clearing the factor 5 avoids any rounding of the target coordinates. -/
theorem normalized_unreachable (k d u v : R) (hd : d^2 = 1 + k^2)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    ¬ (5 * (u + v) = 6 * d ∧ 5 * k * (v - u) = 2 * d) := by
  rintro ⟨hx, hy⟩
  by_cases hk : 0 ≤ k
  · exact impossible_nonneg k d u v hk hd hv hx hy
  · exact impossible_nonneg (-k) d v u (by grind) (by grind) hu (by grind) (by grind)

theorem normalized_example (k d : R) (hd : d^2 = 1 + k^2) :
    ¬ Reachable k d (6 / 5) (2 / 5) := by
  rintro ⟨u, v, hu, hv, hx, hy⟩
  have h₅ : (5 : R) ≠ 0 := by grind
  have hx' : (6 : R) / 5 * 5 = 6 := Field.div_mul_cancel h₅
  have hy' : (2 : R) / 5 * 5 = 2 := Field.div_mul_cancel h₅
  exact normalized_unreachable k d u v hd hu hv ⟨by grind, by grind⟩

end TwoStep
