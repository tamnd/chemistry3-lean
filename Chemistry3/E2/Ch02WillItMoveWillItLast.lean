/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Chemistry3.Core

/-!
# E2 Chapter 2: Will It Move, Will It Last?

This module states and proves the Lean boxes of Chapter 2 of the volume E2: how a substance shares
itself out between air, water and soil.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.E2

/-- **Derivation (where is it?), the share of the air.** The concentration `c` in the water is not
zero. It falls out of the share of the air. -/
@[book "der:mvl-three-boxes"]
theorem air_share {Kaw Va Vw Kd Ms c : ℝ} (hc : c ≠ 0) :
    Kaw * Va * c / (Kaw * Va * c + Vw * c + Kd * Ms * c) =
      Kaw * Va / (Kaw * Va + Vw + Kd * Ms) := by
  rw [← add_mul, ← add_mul, mul_div_mul_right _ _ hc]

/-- **Derivation (where is it?), any number of boxes.** The box `i` holds as much as the volume
`w i` of water. When the total `M` is not zero, the share of the box `i` is `w i` over the sum of
all `w`. The total and the concentration `c` are not in it. -/
@[book "der:mvl-three-boxes"]
theorem box_share {ι : Type*} [Fintype ι] {w : ι → ℝ} {c M : ℝ} (hM : M ≠ 0)
    (h : ∑ i, w i * c = M) (i : ι) : w i * c / M = w i / ∑ j, w j := by
  rw [← Finset.sum_mul] at h
  have hc : c ≠ 0 := by
    rintro rfl
    exact hM (by rw [← h, mul_zero])
  rw [← h, mul_div_mul_right _ _ hc]

/-- **Derivation (where is it?), the sum.** The shares of all boxes add up to one. -/
@[book "der:mvl-three-boxes"]
theorem box_shares_sum {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ∑ i, w i / ∑ j, w j = 1 := by
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty).ne']

end Chemistry3.E2
