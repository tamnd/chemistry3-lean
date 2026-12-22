/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P2 Chapter 3: Where Does the Heat Come From?

This module states and proves the Lean box of Chapter 3 of the volume P2: the enthalpy of a
reaction is the price of all reactants minus the price of all products, when each price is the
enthalpy that takes the substance apart into free atoms.

The chemistry is in the assumptions. The enthalpy of the reaction is a sum over the table of
enthalpies of formation (Hess's law), and the equation is balanced. Lean checks that the enthalpies
of the free atoms drop out, whatever they are.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P2

open Matrix

variable {E S : Type*} [Fintype E] [Fintype S]

/-- **Derivation (old bonds cost, new bonds pay).** A particle of the substance $s$ holds $N_{es}$
atoms of the element $e$. The table gives the enthalpy of formation of each substance and of each
free atom, and `atomization s` is what it costs to take the substance $s$ apart into free atoms.
When the numbers $\nu$ balance the equation, $N\nu = 0$, the sum over the table is minus the sum of
the enthalpies of atomization. The enthalpies of the free atoms make no difference. -/
@[book "der:hea-atoms-route"]
theorem atoms_route (N : Matrix E S ℤ) (ν : S → ℤ) (balanced : N *ᵥ ν = 0)
    {freeAtom : E → ℝ} {formation atomization : S → ℝ}
    (h : ∀ s, atomization s = ∑ e, N e s * freeAtom e - formation s) :
    ∑ s, ν s * formation s = -∑ s, ν s * atomization s := by
  have key : ∑ s, (ν s : ℝ) * ∑ e, (N e s : ℝ) * freeAtom e = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have he : ∑ s, (N e s : ℝ) * (ν s : ℝ) = 0 := by
      have h0 : ∑ s, N e s * ν s = 0 := congrFun balanced e
      exact_mod_cast h0
    calc ∑ s, (ν s : ℝ) * ((N e s : ℝ) * freeAtom e)
        = (∑ s, (N e s : ℝ) * (ν s : ℝ)) * freeAtom e := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [he, zero_mul]
  simp_rw [h, mul_sub, Finset.sum_sub_distrib]
  rw [key, zero_sub, neg_neg]

end Chemistry3.P2
