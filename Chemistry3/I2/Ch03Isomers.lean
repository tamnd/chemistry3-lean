/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Chemistry3.Core

/-!
# I2 Chapter 3: Isomers

Forms of a complex are counted with the turns of its shape. The six corners of an octahedron stand
on three lines through the metal. A turn is a matrix with the determinant 1 that brings the corners
onto corners. Lean checks the rule of counting for each finite group, and then the numbers for the
octahedron and for the flat hexagon.
-/

namespace Chemistry3.I2

open Equiv MulAction Finset

/-! ### The rule of counting -/

/-- **Derivation (forms from turns), the claim.** A finite group of turns acts on a finite set of
arrangements. Two arrangements are one form when a turn brings the one to the other. Count for each
turn the arrangements that it leaves unchanged, and add these numbers up. The sum is the number of
forms times the number of turns. -/
@[book "der:cis-count-of-forms"]
theorem forms_from_turns (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [DecidableEq X] [Fintype (orbitRel.Quotient G X)] :
    ∑ g : G, #{x : X | g • x = x} = Fintype.card (orbitRel.Quotient G X) * Fintype.card G := by
  classical
  rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group G X]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.card_subtype]
  rfl

/-! ### The turns of the octahedron -/

/-- The six corners of the octahedron, seen from the metal: right, left, front, behind, above,
below. -/
def corner : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

theorem corner_injective : Function.Injective corner := by decide

/-- The turns of the octahedron, as movements of its six corners: a matrix with the determinant 1
brings each corner to its new place. A mirror has the determinant -1, so it is no turn. -/
def turns : Subgroup (Perm (Fin 6)) where
  carrier := {σ | ∃ M : Matrix (Fin 3) (Fin 3) ℤ, M.det = 1 ∧
    ∀ c, M.mulVec (corner c) = corner (σ c)}
  one_mem' := ⟨1, Matrix.det_one, fun c => Matrix.one_mulVec _⟩
  mul_mem' := by
    rintro σ τ ⟨M, hM, h⟩ ⟨N, hN, k⟩
    refine ⟨M * N, by rw [Matrix.det_mul, hM, hN, one_mul], fun c => ?_⟩
    rw [← Matrix.mulVec_mulVec, k, h]
    rfl
  inv_mem' := by
    rintro σ ⟨M, hM, h⟩
    refine ⟨M.adjugate, by rw [Matrix.det_adjugate, hM, one_pow], fun c => ?_⟩
    have e : M.mulVec (corner (σ⁻¹ c)) = corner c :=
      (h (σ⁻¹ c)).trans (congrArg corner (σ.apply_symm_apply c))
    rw [← e, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hM, one_smul, Matrix.one_mulVec]

/-- The matrix of a movement of the corners, column by column: the places where right, front and
above go. -/
def matrixOf (σ : Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => corner (σ (![0, 2, 4] j)) i

/-- A movement of the corners is a turn when, and only when, its own matrix has the determinant 1
and brings each corner to its new place. This can be computed. -/
theorem mem_turns_iff (σ : Perm (Fin 6)) :
    σ ∈ turns ↔ (matrixOf σ).det = 1 ∧ ∀ c, (matrixOf σ).mulVec (corner c) = corner (σ c) := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨M, hM, h⟩
  have e : matrixOf σ = M := by
    ext i j
    rw [matrixOf, ← h]
    fin_cases j <;> simp [corner, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [e]
  exact ⟨hM, h⟩

instance : DecidablePred (· ∈ turns) := fun σ => decidable_of_iff' _ (mem_turns_iff σ)

/-- The octahedron has 24 turns. -/
@[book "der:cis-count-of-forms"]
theorem card_turns : Fintype.card turns = 24 := by decide +kernel

/-! ### The turns of the hexagon -/

/-- The turns of a flat hexagon, as movements of its corners: neighbours stay neighbours. The turns
that lay the hexagon on its other face are among them. -/
def hexagonTurns : Subgroup (Perm (Fin 6)) where
  carrier := {σ | ∀ i j, (i = j + 1 ∨ j = i + 1) ↔ (σ i = σ j + 1 ∨ σ j = σ i + 1)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun h k i j => (k i j).trans (h _ _)
  inv_mem' := by
    intro σ h i j
    have a : ∀ k, σ (σ⁻¹ k) = k := fun k => σ.apply_symm_apply k
    have := h (σ⁻¹ i) (σ⁻¹ j)
    simp only [a] at this
    exact this.symm

instance : DecidablePred (· ∈ hexagonTurns) := fun σ =>
  inferInstanceAs (Decidable (∀ i j, (i = j + 1 ∨ j = i + 1) ↔ (σ i = σ j + 1 ∨ σ j = σ i + 1)))

/-- The hexagon has 12 turns. -/
@[book "der:cis-count-of-forms"]
theorem card_hexagonTurns : Fintype.card hexagonTurns = 12 := by decide +kernel

/-! ### Four A and two B -/

/-- An arrangement of four A and two B on six corners: the set of the two corners with B. -/
abbrev Pairs : Type := {s : Finset (Fin 6) // #s = 2}

instance : MulAction (Perm (Fin 6)) Pairs where
  smul σ s := ⟨s.1.map σ.toEmbedding, by rw [card_map, s.2]⟩
  one_smul s := Subtype.ext (by
    change s.1.map (1 : Perm (Fin 6)).toEmbedding = s.1
    exact map_refl)
  mul_smul σ τ s := Subtype.ext (by
    change s.1.map (σ * τ).toEmbedding = (s.1.map τ.toEmbedding).map σ.toEmbedding
    rw [map_map]
    rfl)

theorem sum_octahedron : ∑ g : turns, #{x : Pairs | g • x = x} = 48 := by decide +kernel

theorem sum_hexagon : ∑ g : hexagonTurns, #{x : Pairs | g • x = x} = 36 := by decide +kernel

/-- **Derivation (forms from turns), four A and two B.** There are 15 arrangements. On the
octahedron they are 2 forms, and on the flat hexagon they are 3. -/
@[book "der:cis-count-of-forms"]
theorem forms_of_four_and_two :
    Fintype.card Pairs = 15 ∧ Nat.card (orbitRel.Quotient turns Pairs) = 2 ∧
      Nat.card (orbitRel.Quotient hexagonTurns Pairs) = 3 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · cases nonempty_fintype (orbitRel.Quotient turns Pairs)
    have h := forms_from_turns turns Pairs
    rw [sum_octahedron, card_turns] at h
    rw [Nat.card_eq_fintype_card]
    omega
  · cases nonempty_fintype (orbitRel.Quotient hexagonTurns Pairs)
    have h := forms_from_turns hexagonTurns Pairs
    rw [sum_hexagon, card_hexagonTurns] at h
    rw [Nat.card_eq_fintype_card]
    omega

/-! ### Six different ligands -/

/-- **Derivation (forms from turns), six different ligands.** An arrangement says for each ligand
on which corner it sits. There are 720 of them. Only the turn that does nothing leaves one of them
unchanged, and they are 30 forms. -/
@[book "der:cis-count-of-forms"]
theorem forms_of_six_different :
    Fintype.card (Perm (Fin 6)) = 720 ∧
      (∀ (g : turns) (x : Perm (Fin 6)), g • x = x → g = 1) ∧
      Fintype.card (orbitRel.Quotient turns (Perm (Fin 6))) = 30 := by
  have h1 : Fintype.card (Perm (Fin 6)) = 720 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  have h2 : ∀ (g : turns) (x : Perm (Fin 6)), g • x = x → g = 1 := by
    intro g x h
    have e : (g : Perm (Fin 6)) * x = x := h
    exact Subtype.ext (mul_eq_right.mp e)
  refine ⟨h1, h2, ?_⟩
  have h := forms_from_turns turns (Perm (Fin 6))
  rw [card_turns, sum_eq_single (1 : turns)] at h
  · simp only [one_smul, filter_true, card_univ, h1] at h
    omega
  · intro g _ hg
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x _ hx => hg (h2 g x hx)
  · exact fun h => absurd (mem_univ _) h

end Chemistry3.I2
