/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Chemistry3.Core

/-!
# E2 Chapter 4: The Ozone Layer

A helper goes round, and it is not in the sum of the round. Lean checks the bookkeeping: what the
steps use and make in all. It says nothing about how fast a step is, or that it happens at all.
An amount of molecules is an element of a commutative group `A`, for example a list of whole
numbers, one for each kind of molecule. What a step makes counts plus, what it uses counts minus.
-/

namespace Chemistry3.E2

open Finset

variable {A : Type*} [AddCommGroup A]

/-- **Derivation (the helper drops out of the sum).** The first step is X + O3 -> XO + O2, and the
second is XO + O -> X + O2. Whatever X and XO are, the two steps together make two O2 out of one O3
and one O. -/
@[book "der:ozn-catalyst-comes-back"]
theorem helper_drops_out (O O₂ O₃ X XO : A) :
    (XO + O₂ - (X + O₃)) + (X + O₂ - (XO + O)) = 2 • O₂ - (O₃ + O) := by
  abel

/-- **Derivation (the helper drops out of the sum), a round of any length.** A helper goes through
the forms `h 0`, `h 1`, up to `h n`. The step number `i` turns `h i` into `h (i + 1)`, and the rest
of what it makes and uses is `e i`. Then the helper drops out of the sum of the `n` steps when, and
only when, the last form is the first one. -/
@[book "der:ozn-catalyst-comes-back"]
theorem round_closes_iff (h e : ℕ → A) (n : ℕ) :
    ∑ i ∈ range n, (h (i + 1) - h i + e i) = ∑ i ∈ range n, e i ↔ h n = h 0 := by
  rw [sum_add_distrib, sum_range_sub, add_eq_right, sub_eq_zero]

end Chemistry3.E2
