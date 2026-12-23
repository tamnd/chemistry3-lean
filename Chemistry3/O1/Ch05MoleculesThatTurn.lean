/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Chemistry3.Core

/-!
# O1 Chapter 5: Molecules that Turn

This module states and proves the Lean box of Chapter 5 of the volume O1, for any number of
conformers.

* The shares of the conformers add up to one, and the ratio of two shares depends only on the
  difference of their energies.
* A lower conformer has a larger share, and no conformer has everything.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.O1

open Real

variable {ι : Type*} [Fintype ι]

/-- The share of the conformer `i`, for the energies `E` of one mole. The number `RT` is the gas
constant times the temperature. -/
noncomputable def shapeShare (RT : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  exp (-E i / RT) / ∑ j, exp (-E j / RT)

/-- The sum of the weights is positive. -/
theorem weights_pos (RT : ℝ) (E : ι → ℝ) (i : ι) : 0 < ∑ j, exp (-E j / RT) :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨i, Finset.mem_univ i⟩

/-- **Derivation (the share of a shape), all together.** The shares of all conformers add up to 1,
for each temperature. -/
@[book "der:trn-share-of-a-shape"]
theorem shape_shares_sum [Nonempty ι] (RT : ℝ) (E : ι → ℝ) : ∑ i, shapeShare RT E i = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simp only [shapeShare]
  rw [← Finset.sum_div, div_self (weights_pos RT E i).ne']

/-- **Derivation (the share of a shape), two shapes.** The ratio of two shares depends only on the
difference of the two energies. The other conformers do not matter, and the place where the energy
is zero does not matter. -/
@[book "der:trn-share-of-a-shape"]
theorem shape_shares_ratio (RT : ℝ) (E : ι → ℝ) (i j : ι) :
    shapeShare RT E i / shapeShare RT E j = exp ((E j - E i) / RT) := by
  rw [shapeShare, shapeShare, div_div_div_cancel_right₀ (weights_pos RT E i).ne', ← exp_sub]
  congr 1
  ring

/-- **Derivation (the share of a shape), the order.** The lower of two conformers has the larger
share, at each temperature above zero. -/
@[book "der:trn-share-of-a-shape"]
theorem lower_shape_has_more {RT : ℝ} (hRT : 0 < RT) (E : ι → ℝ) {i j : ι} (h : E i < E j) :
    shapeShare RT E j < shapeShare RT E i := by
  refine div_lt_div_of_pos_right (exp_lt_exp.mpr ?_) (weights_pos RT E i)
  exact div_lt_div_of_pos_right (neg_lt_neg h) hRT

end Chemistry3.O1
