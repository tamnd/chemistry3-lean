/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Chemistry3.Core

/-!
# F7 Chapter 14: Fluxional Molecules

Counting forms. A shape has `n` places, and the atoms have numbers. A way is a movement of the `n`
numbers onto the places. The turns of the shape are a group `H` of movements of the places. Which
turns a shape has goes in as it is.
-/

namespace Chemistry3.F7

open MulAction

variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))

/-- **Derivation (counting forms), a heap is full.** A turn that leaves every number at its place is
the turn that does nothing. So the pictures of one way under the turns are all different, and their
number is the number of the turns. -/
@[book "der:flx-count-of-forms"]
theorem heap_is_full (x : Equiv.Perm (Fin n)) :
    (∀ t : H, t • x = x → t = 1) ∧ Nat.card (orbit H x) = Nat.card H := by
  have h : ∀ s t : H, s • x = t • x → s = t := by
    intro s t e
    have e' : (s : Equiv.Perm (Fin n)) * x = t * x := e
    exact Subtype.ext (mul_right_cancel e')
  exact ⟨fun t e => h t 1 (e.trans (one_smul H x).symm),
    Nat.card_range_of_injective fun s t => h s t⟩

/-- **Derivation (counting forms), the number.** Two ways are one form when a turn brings the one to
the other. The number of forms times the number of turns is $n!$, so the number of forms is
$n!/t$. -/
@[book "der:flx-count-of-forms"]
theorem forms_times_turns :
    Nat.card (orbitRel.Quotient H (Equiv.Perm (Fin n))) * Nat.card H = n.factorial ∧
      Nat.card (orbitRel.Quotient H (Equiv.Perm (Fin n))) = n.factorial / Nat.card H := by
  have inj : ∀ x : Equiv.Perm (Fin n), Function.Injective fun s : H => s • x := by
    intro x s t e
    have e' : (s : Equiv.Perm (Fin n)) * x = t * x := e
    exact Subtype.ext (mul_right_cancel e')
  let e : Equiv.Perm (Fin n) ≃ orbitRel.Quotient H (Equiv.Perm (Fin n)) × H :=
    (selfEquivSigmaOrbits H _).trans ((Equiv.sigmaCongrRight
      fun ω : orbitRel.Quotient H (Equiv.Perm (Fin n)) =>
      (Equiv.ofInjective _ (inj ω.out)).symm).trans (Equiv.sigmaEquivProd _ _))
  have h : Nat.card (orbitRel.Quotient H (Equiv.Perm (Fin n))) * Nat.card H = n.factorial := by
    rw [← Nat.card_prod, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  exact ⟨h, (Nat.div_eq_of_eq_mul_left Nat.card_pos h.symm).symm⟩

/-- Five atoms on five places with six turns have 20 forms. Ten atoms on ten places with three turns
have 1 209 600 forms. -/
theorem forms_in_numbers (H₅ : Subgroup (Equiv.Perm (Fin 5))) (H₁₀ : Subgroup (Equiv.Perm (Fin 10)))
    (h5 : Nat.card H₅ = 6) (h10 : Nat.card H₁₀ = 3) :
    Nat.card (orbitRel.Quotient H₅ (Equiv.Perm (Fin 5))) = 20 ∧
      Nat.card (orbitRel.Quotient H₁₀ (Equiv.Perm (Fin 10))) = 1209600 := by
  rw [(forms_times_turns H₅).2, (forms_times_turns H₁₀).2, h5, h10]
  constructor <;> norm_num [Nat.factorial]

end Chemistry3.F7
