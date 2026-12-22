/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.NormNum
import Chemistry3.Core

/-!
# F4 Chapter 7: Arrows

This module states and proves the Lean box of Chapter 7 of the volume F4.

* The count: in each step with curved arrows the number of electrons and the total charge stay the
  same.

A drawing gives each outer electron a place. The place is a pair of atoms: two different atoms for
an electron in a bond between them, and the same atom twice for an electron that belongs to one
atom. An arrow picks some electrons and gives them one new place: two electrons for a full arrow,
one for a hook. So the number of electrons cannot change in this model, and that is what an arrow
means. The charge is counted in another way, from the formal charges of the atoms. That it stays the
same is the result.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F4

open Finset

variable {A E : Type*} [DecidableEq A]

/-- The part of an electron at the place `q` that counts for the atom `i`. An electron in a bond
counts one half for each of the two atoms, and an electron of one atom counts one for it. -/
def share (i : A) (q : Sym2 A) : ℚ :=
  Sym2.lift ⟨fun a b => (if a = i then 1 / 2 else 0) + if b = i then 1 / 2 else 0,
    fun _ _ => add_comm _ _⟩ q

/-- The formal charge of the atom `i`: the outer electrons of the free atom, minus the electrons
that count for it in the drawing. -/
def formalCharge [Fintype E] (outer : A → ℕ) (place : E → Sym2 A) (i : A) : ℚ :=
  outer i - ∑ e, share i (place e)

/-- An arrow. The electrons of `s` go to the place `q`, and all others stay. -/
def arrow [DecidableEq E] (s : Finset E) (q : Sym2 A) (place : E → Sym2 A) : E → Sym2 A :=
  fun e => if e ∈ s then q else place e

/-- A step: the arrows of the list, one after the other. -/
def step [DecidableEq E] (arrows : List (Finset E × Sym2 A)) (place : E → Sym2 A) : E → Sym2 A :=
  arrows.foldl (fun p a => arrow a.1 a.2 p) place

variable [Fintype A]

theorem sum_share (q : Sym2 A) : ∑ i, share i q = 1 := by
  induction q with
  | _ a b =>
    simp only [share, Sym2.lift_mk, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    norm_num

variable [Fintype E]

/-- **Law (the charge of a drawing).** The formal charges of all atoms of a drawing add up to the
number of outer electrons that the free atoms bring, minus the number of electrons in the drawing.
The places of the electrons make no difference. -/
@[book "law:arr-count"]
theorem sum_formalCharge (outer : A → ℕ) (place : E → Sym2 A) :
    ∑ i, formalCharge outer place i = ∑ i, (outer i : ℚ) - Fintype.card E := by
  simp only [formalCharge, sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [sum_share, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- **Law (the count).** Draw any arrows, full ones or hooks. Before and after the step the
electrons at all places together have the same number, and the formal charges of all atoms have the
same sum. So if your two sides do not agree, an arrow is wrong or a charge is missing. -/
@[book "law:arr-count"]
theorem step_keeps_count [DecidableEq E] (outer : A → ℕ) (arrows : List (Finset E × Sym2 A))
    (place : E → Sym2 A) :
    ∑ q, #{e | step arrows place e = q} = ∑ q, #{e | place e = q} ∧
      ∑ i, formalCharge outer (step arrows place) i = ∑ i, formalCharge outer place i := by
  constructor
  · rw [← card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _),
      ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)]
  · rw [sum_formalCharge, sum_formalCharge]

end Chemistry3.F4
