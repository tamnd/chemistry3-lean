/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F1 Chapter 4: Slopes

This module states and proves the Lean boxes of Chapter 4 of the volume F1.

* The slope of the logarithm of a concentration is the relative rate, and the unit of the
  concentration drops out.
* The top of a parabola from three readings at equal distances.

The rules for sums, products, chains, the exponential function and the logarithm are in Mathlib,
and this module does not prove them again.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Real

/-- **Derivation (the relative rate).** A concentration $c$ has the slope $c'$ at the time $t$, and
it is positive there. Divide it by any positive unit $u$ and take the logarithm. The slope of this
logarithm is $c'/c$, and the unit is gone. -/
@[book "der:slo-relative"]
theorem relative_rate {c : ℝ → ℝ} {c' t u : ℝ} (hc : HasDerivAt c c' t) (hpos : 0 < c t)
    (hu : 0 < u) : HasDerivAt (fun s => log (c s / u)) (c' / c t) t := by
  have h := (hc.div_const u).log (div_pos hpos hu).ne'
  have e : c' / u / (c t / u) = c' / c t := by field_simp
  rwa [e] at h

/-- The place of the top from three readings: `l` on the left, `m` in the middle at `x₀` and `r` on
the right, all at the distance `h`. -/
noncomputable def topOfThree (x₀ h l m r : ℝ) : ℝ := x₀ - h * ((r - l) / (2 * (r - 2 * m + l)))

/-- **Derivation (the top of a parabola through three points).** The curve is a parabola that opens
downward. Three readings at the equal distances $h$ give the place
$x_0 - h\,\frac{y_+ - y_-}{2(y_+ - 2y_0 + y_-)}$, and at any other place the curve is lower. -/
@[book "der:slo-parabola"]
theorem parabola_top {a b c x₀ h x : ℝ} {y : ℝ → ℝ} (ha : a < 0) (hh : h ≠ 0)
    (hy : ∀ x, y x = a * x ^ 2 + b * x + c)
    (hx : x ≠ topOfThree x₀ h (y (x₀ - h)) (y x₀) (y (x₀ + h))) :
    y x < y (topOfThree x₀ h (y (x₀ - h)) (y x₀) (y (x₀ + h))) := by
  have e : topOfThree x₀ h (y (x₀ - h)) (y x₀) (y (x₀ + h)) = -b / (2 * a) := by
    have h1 : y (x₀ + h) - y (x₀ - h) = 2 * h * (2 * a * x₀ + b) := by
      rw [hy, hy]
      ring
    have h2 : 2 * (y (x₀ + h) - 2 * y x₀ + y (x₀ - h)) = 4 * a * h ^ 2 := by
      rw [hy, hy, hy]
      ring
    have ha' : a ≠ 0 := ha.ne
    rw [topOfThree, h1, h2]
    field_simp
    ring
  rw [e] at hx ⊢
  have h3 : y (-b / (2 * a)) - y x = -a * (x - -b / (2 * a)) ^ 2 := by
    have ha' : a ≠ 0 := ha.ne
    rw [hy, hy]
    field_simp
    ring
  have h4 : 0 < (x - -b / (2 * a)) ^ 2 := by
    have := sub_ne_zero.mpr hx
    positivity
  have h5 : 0 < -a * (x - -b / (2 * a)) ^ 2 := mul_pos (neg_pos.mpr ha) h4
  linarith

end Chemistry3.F1
