/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Chemistry3.Core

/-!
# P1 Chapter 3: Who Runs Out First?

This module states and proves the Lean box of Chapter 3 of the volume P1: the smallest quotient of
amount and coefficient ends the reaction.

A reaction uses `a i` of the reactant `i` each time it runs, and there is `n i` of it at the start.
There can be any number of reactants. Lean finds the largest run that takes no amount below zero.
It does not say that a real reaction goes that far.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Finset

variable {R : Type*} [Fintype R] [Nonempty R]

/-- When the reaction has run as often as the smallest quotient says, at least one reactant is used
up. That one is the limiting reactant. -/
@[book "der:lim-smallest-quotient"]
theorem limiting_used_up {a : R → ℝ} (n : R → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ i, n i - a i * univ.inf' univ_nonempty (fun j => n j / a j) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := R)) (fun j => n j / a j)
  refine ⟨i, ?_⟩
  rw [hi, mul_div_cancel₀ _ (ha i).ne', sub_self]

/-- **Derivation (the smallest quotient ends the reaction).** A reaction uses the amount
$a_i\,x$ of each reactant when it runs $x$ times, and there is $n_i$ of it at the start. Then the
largest $x$ for which no amount falls below zero is the smallest of the quotients $n_i/a_i$. -/
@[book "der:lim-smallest-quotient"]
theorem largest_run {a n : R → ℝ} (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 ≤ n i) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ i, 0 ≤ n i - a i * x}
      (univ.inf' univ_nonempty fun i => n i / a i) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun x hx => ?_⟩
  · exact (le_inf'_iff _ _).mpr fun i _ => div_nonneg (hn i) (ha i).le
  · have h := inf'_le (fun j => n j / a j) (mem_univ i)
    exact sub_nonneg.mpr ((le_div_iff₀' (ha i)).mp h)
  · exact (le_inf'_iff _ _).mpr fun i _ =>
      (le_div_iff₀' (ha i)).mpr (sub_nonneg.mp (hx.2 i))

end Chemistry3.P1
