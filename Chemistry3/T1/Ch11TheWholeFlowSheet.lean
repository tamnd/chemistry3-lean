/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# T1 Chapter 11: The Whole Flow Sheet

The rule of a plant takes a guess for a stream and gives back what the plant makes of it. The jump
uses two rounds and a straight line. Lean checks where this line crosses the line of equal numbers,
and that the jump is exact for a rule that is a straight line.
-/

namespace Chemistry3.T1

variable {x₀ x₁ g₀ g₁ q a b : ℝ}

/-- **Theorem (the jump), the crossing.** Two different guesses came back as $g_0$ and $g_1$, and
the slope $q$ between the two points is not 1. The line through the points has the value $g_0$ at
$x_0$, and it meets the line of equal numbers at $x^*$ and nowhere else. -/
@[book "thm:wfs-jump"]
theorem jump_crosses (hx : x₀ ≠ x₁) (hq : q = (g₁ - g₀) / (x₁ - x₀)) (hq1 : q ≠ 1) :
    g₁ + q * (x₀ - x₁) = g₀ ∧
      ∀ x, g₁ + q * (x - x₁) = x ↔ x = x₁ + (g₁ - x₁) / (1 - q) := by
  have h1 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  constructor
  · have e : q * (x₁ - x₀) = g₁ - g₀ := by rw [hq, div_mul_cancel₀ _ h1]
    linear_combination -e
  · intro x
    rw [← sub_eq_iff_eq_add', eq_div_iff h2]
    constructor <;> intro e <;> linear_combination -e

/-- **Theorem (the jump), exact for a straight line.** The rule of the plant is the straight line
$a + bx$ with a slope $b$ that is not 1. Then two different guesses give the slope $b$, and the
jump lands on the fixed point of the rule. There is no other fixed point. -/
@[book "thm:wfs-jump"]
theorem jump_is_exact (hx : x₀ ≠ x₁) (hb : b ≠ 1) (h0 : g₀ = a + b * x₀) (h1 : g₁ = a + b * x₁) :
    (g₁ - g₀) / (x₁ - x₀) = b ∧
      ∀ x, a + b * x = x ↔ x = x₁ + (g₁ - x₁) / (1 - (g₁ - g₀) / (x₁ - x₀)) := by
  have e : (g₁ - g₀) / (x₁ - x₀) = b := by
    rw [div_eq_iff (sub_ne_zero.mpr hx.symm), h0, h1]
    ring
  refine ⟨e, fun x => ?_⟩
  rw [← (jump_crosses hx rfl (by rwa [e])).2 x, e, h1]
  constructor <;> intro h <;> linear_combination h

end Chemistry3.T1
