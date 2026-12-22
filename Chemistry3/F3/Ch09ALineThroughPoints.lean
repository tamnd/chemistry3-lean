/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F3 Chapter 9: A Line Through Points

This module states and proves the Lean boxes of Chapter 9 of the volume F3.

* The sum of squares of any line is that of the best line plus two squares.
* The line of least squares is the only best line.
* The scatter of its slope and of its constant, when the `y` scatter alike and the `x` do not.

The points are any finite list of pairs of real numbers whose `x` are not all equal. For the
line itself nothing is assumed about where the points come from. For its scatter, the `y` are random
variables with the same standard deviation, and no two of them depend on each other.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F3

open Finset MeasureTheory ProbabilityTheory Real

variable {ι : Type*} [Fintype ι]

/-- The mean of the numbers `z i`. -/
noncomputable def average (z : ι → ℝ) : ℝ := (∑ i, z i) / Fintype.card ι

/-- The distance of the number `z i` from the mean. -/
noncomputable def fromMean (z : ι → ℝ) (i : ι) : ℝ := z i - average z

/-- The sum of the squared distances of the points from the line `y = A + B x`. -/
def sumOfSquares (x y : ι → ℝ) (A B : ℝ) : ℝ := ∑ i, (y i - (A + B * x i)) ^ 2

/-- The slope of the line of least squares. -/
noncomputable def bestSlope (x y : ι → ℝ) : ℝ :=
  (∑ i, fromMean x i * y i) / ∑ i, fromMean x i ^ 2

/-- The constant of the line of least squares. -/
noncomputable def bestConstant (x y : ι → ℝ) : ℝ := average y - bestSlope x y * average x

/-- The distances from the mean add up to zero. -/
theorem sum_fromMean [Nonempty ι] (z : ι → ℝ) : ∑ i, fromMean z i = 0 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [fromMean, average, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem sum_sq_fromMean_pos {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) : 0 < ∑ i, fromMean x i ^ 2 := by
  refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) fun h => ?_
  obtain ⟨i, j, hij⟩ := hx
  have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (fromMean x i)).mp h.symm
  have hi : fromMean x i = 0 := pow_eq_zero_iff two_ne_zero |>.mp (h0 i (mem_univ i))
  have hj : fromMean x j = 0 := pow_eq_zero_iff two_ne_zero |>.mp (h0 j (mem_univ j))
  rw [fromMean] at hi hj
  exact hij (by linarith)

/-- **Derivation (the best line).** Take any line $y = A + Bx$. Its sum of squares is that of the
line of least squares and two squares more. The first is $N$ times the square of the distance of the
two lines at $\bar{x}$, and the second is $S_{xx}$ times the square of the difference of the
slopes. -/
@[book "der:fit-line"]
theorem sumOfSquares_eq {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (A B : ℝ) :
    sumOfSquares x y A B = sumOfSquares x y (bestConstant x y) (bestSlope x y) +
      Fintype.card ι * (A + B * average x - average y) ^ 2 +
      (∑ i, fromMean x i ^ 2) * (B - bestSlope x y) ^ 2 := by
  have hne : Nonempty ι := ⟨hx.choose⟩
  have hS := (sum_sq_fromMean_pos hx).ne'
  have hb : bestSlope x y * ∑ i, fromMean x i ^ 2 = ∑ i, fromMean x i * y i :=
    div_mul_cancel₀ _ hS
  have e (i : ι) : (y i - (A + B * x i)) ^ 2 =
      (y i - (bestConstant x y + bestSlope x y * x i)) ^ 2 +
        (A + B * average x - average y) ^ 2 +
        (B - bestSlope x y) * (B + bestSlope x y) * fromMean x i ^ 2 +
        2 * (B * (A + B * average x - average y) + (B - bestSlope x y) * average y) *
          fromMean x i -
        2 * (A + B * average x - average y) * fromMean y i -
        2 * (B - bestSlope x y) * (fromMean x i * y i) := by
    rw [bestConstant, fromMean, fromMean]
    ring
  rw [sumOfSquares, sum_congr rfl fun i _ => e i, sum_sub_distrib, sum_sub_distrib,
    sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_fromMean, sum_fromMean, ← hb, sum_const, card_univ, nsmul_eq_mul, sumOfSquares]
  ring

/-- **Theorem (the line of least squares).** The $x$ of the points are not all equal. Then a line
$y = A + Bx$ has the smallest sum of squares exactly when $B = S_{xy}/S_{xx}$ and
$A = \bar{y} - B\bar{x}$. So there is one best line, and only one. -/
@[book "thm:fit-line"]
theorem least_squares {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (A B : ℝ) :
    (∀ A' B', sumOfSquares x y A B ≤ sumOfSquares x y A' B') ↔
      B = (∑ i, fromMean x i * y i) / ∑ i, fromMean x i ^ 2 ∧
        A = average y - B * average x := by
  have hne : Nonempty ι := ⟨hx.choose⟩
  have hS := sum_sq_fromMean_pos hx
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h
    have h1 := h (bestConstant x y) (bestSlope x y)
    rw [sumOfSquares_eq hx y A B] at h1
    have h2 := mul_nonneg hN.le (sq_nonneg (A + B * average x - average y))
    have h3 := mul_nonneg hS.le (sq_nonneg (B - bestSlope x y))
    have h4 : (B - bestSlope x y) ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm (by linarith) h3)).resolve_left hS.ne'
    have h5 : (A + B * average x - average y) ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm (by linarith) h2)).resolve_left hN.ne'
    exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4),
      by linear_combination pow_eq_zero_iff two_ne_zero |>.mp h5⟩
  · rintro ⟨hB, hA⟩ A' B'
    have hB' : B = bestSlope x y := hB
    have hA' : A = bestConstant x y := by rw [hA, hB', bestConstant]
    rw [hA', hB', sumOfSquares_eq hx y A' B']
    have h2 := mul_nonneg hN.le (sq_nonneg (A' + B' * average x - average y))
    have h3 := mul_nonneg hS.le (sq_nonneg (B' - bestSlope x y))
    linarith

/-! ### The scatter of the line -/

section Scatter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {Y : ι → Ω → ℝ} {u : ℝ}

/-- Each reading reaches the result with its vote `c i`, and the squares of the pieces add. -/
theorem variance_votes (h2 : ∀ i, MemLp (Y i) 2 μ) (hind : Pairwise fun i j => Y i ⟂ᵢ[μ] Y j)
    (hu : ∀ i, Var[Y i; μ] = u ^ 2) (c : ι → ℝ) :
    Var[fun ω => ∑ i, c i * Y i ω; μ] = u ^ 2 * ∑ i, c i ^ 2 := by
  have e : (fun ω => ∑ i, c i * Y i ω) = ∑ i, fun ω => c i * Y i ω := by
    funext ω
    rw [Finset.sum_apply]
  rw [e, IndepFun.variance_sum (fun i _ => (h2 i).const_mul (c i)) fun i _ j _ hij =>
    (hind hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_const_mul, hu]
  ring

/-- **Derivation (the uncertainty of the slope).** The $y$ have the same standard uncertainty $u$,
no two of them depend on each other, and the $x$ are exact. Then the slope of the line of least
squares has the standard uncertainty $u/\sqrt{S_{xx}}$. -/
@[book "der:fit-slope-error"]
theorem slope_scatter (h2 : ∀ i, MemLp (Y i) 2 μ) (hind : Pairwise fun i j => Y i ⟂ᵢ[μ] Y j)
    (h0 : 0 ≤ u) (hu : ∀ i, Var[Y i; μ] = u ^ 2) {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) :
    √Var[fun ω => bestSlope x fun i => Y i ω; μ] = u / √(∑ i, fromMean x i ^ 2) := by
  have hS := sum_sq_fromMean_pos hx
  have e : (fun ω => bestSlope x fun i => Y i ω) =
      fun ω => ∑ i, fromMean x i / (∑ j, fromMean x j ^ 2) * Y i ω := by
    funext ω
    rw [bestSlope, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have e2 : u ^ 2 * ∑ i, (fromMean x i / ∑ j, fromMean x j ^ 2) ^ 2 =
      u ^ 2 / ∑ i, fromMean x i ^ 2 := by
    simp only [div_pow, ← sum_div]
    field_simp
  rw [e, variance_votes h2 hind hu, e2, sqrt_div (sq_nonneg u), sqrt_sq h0]

/-- **Derivation (the uncertainty of the constant).** Under the same conditions the square of the
standard uncertainty of the constant is $u^2\left(\frac{1}{N} + \frac{\bar{x}^2}{S_{xx}}\right)$.
-/
@[book "der:fit-constant-error"]
theorem constant_scatter (h2 : ∀ i, MemLp (Y i) 2 μ) (hind : Pairwise fun i j => Y i ⟂ᵢ[μ] Y j)
    (hu : ∀ i, Var[Y i; μ] = u ^ 2) {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) :
    Var[fun ω => bestConstant x fun i => Y i ω; μ] =
      u ^ 2 * (1 / Fintype.card ι + average x ^ 2 / ∑ i, fromMean x i ^ 2) := by
  have hne : Nonempty ι := ⟨hx.choose⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS := (sum_sq_fromMean_pos hx).ne'
  have h0 := sum_fromMean x
  generalize hSd : ∑ i, fromMean x i ^ 2 = S at hS
  generalize hNd : (Fintype.card ι : ℝ) = N at hN
  have e : (fun ω => bestConstant x fun i => Y i ω) =
      fun ω => ∑ i, (1 / N - average x / S * fromMean x i) * Y i ω := by
    funext ω
    have h1 : average (fun i => Y i ω) = ∑ i, 1 / N * Y i ω := by
      rw [average, hNd, ← mul_sum]
      ring
    have h3 : bestSlope x (fun i => Y i ω) * average x =
        ∑ i, average x / S * fromMean x i * Y i ω := by
      rw [bestSlope, hSd, div_mul_eq_mul_div, sum_mul, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [bestConstant, h1, h3, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 (i : ι) : (1 / N - average x / S * fromMean x i) ^ 2 =
      1 / N ^ 2 - 2 * (1 / N) * (average x / S) * fromMean x i +
        (average x / S) ^ 2 * fromMean x i ^ 2 := by
    ring
  rw [e, variance_votes h2 hind hu]
  simp only [e2]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h0, hSd, sum_const, card_univ,
    nsmul_eq_mul, hNd]
  field_simp
  ring

end Scatter

end Chemistry3.F3
