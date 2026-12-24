/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# A1 Chapter 11: Calibration

This module states and proves the Lean boxes of Chapter 11 of the volume A1, on the method of
standard additions.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.A1

/-- **Derivation (why the slope does not matter).** The signal of a portion with the addition `x`
is $k(c_0 + x)$. For each slope `k` that is not zero, the line meets the axis at $-c_0$ and at no
other place. -/
@[book "der:cal-crossing"]
theorem additions_axis {k : ℝ} (hk : k ≠ 0) (c₀ x : ℝ) : k * (c₀ + x) = 0 ↔ x = -c₀ := by
  rw [mul_eq_zero, or_iff_right hk]
  constructor <;> intro h <;> linarith

/-- **Derivation (why the slope does not matter), from two portions.** Two different additions give
two signals. The height of the line at zero, divided by its slope, is the amount in the sample. The
slope `k` is not needed. -/
@[book "der:cal-crossing"]
theorem amount_from_two_portions {k c₀ x₁ x₂ S₁ S₂ : ℝ} (hk : k ≠ 0) (hx : x₁ ≠ x₂)
    (h₁ : S₁ = k * (c₀ + x₁)) (h₂ : S₂ = k * (c₀ + x₂)) :
    c₀ = S₁ * (x₂ - x₁) / (S₂ - S₁) - x₁ := by
  have hd : S₂ - S₁ = k * (x₂ - x₁) := by
    rw [h₁, h₂]
    ring
  have hx' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [hd, h₁]
  field_simp
  ring

end Chemistry3.A1
