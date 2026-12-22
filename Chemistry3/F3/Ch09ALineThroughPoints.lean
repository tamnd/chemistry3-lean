/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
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

The points are any finite list of pairs of real numbers whose `x` are not all equal. Nothing is
assumed about where they come from, so nothing is said about what the line is worth.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F3

open Finset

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

end Chemistry3.F3
