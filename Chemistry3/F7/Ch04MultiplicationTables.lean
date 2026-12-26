/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Chemistry3.Core

/-!
# F7 Chapter 4: Multiplication Tables

This module states and proves the Lean boxes of Chapter 4 of the volume F7, for any finite group.
The product `P * S` is the move `S` first and the move `P` after it, as in the book.

* The rows that a subgroup makes: all have the same length, two rows are equal or have no move in
  common, and so the order of the subgroup divides the order of the group.
* The size of a class: the order of the group over the number of the moves that change places.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F7

variable {G : Type*} [Group G]

/-- The row of the move `P`: the moves of the subgroup `H`, and `P` after each of them. -/
def row (H : Subgroup G) (P : G) : Set G := {Q | ∃ S ∈ H, Q = P * S}

/-- **Derivation (the order of a subgroup divides the order of the group), one row.** Each row has
as many moves as the subgroup. -/
@[book "der:mtb-lagrange"]
theorem row_length (H : Subgroup G) (P : G) : (row H P).ncard = Nat.card H := by
  have h : row H P = (fun S => P * S) '' (H : Set G) := by
    ext Q
    simp only [row, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, eq_comm]
  rw [h, Set.ncard_image_of_injective _ (mul_right_injective P)]
  rfl

/-- **Derivation (the order of a subgroup divides the order of the group), two rows.** Two rows
that have one move in common are the same row. -/
@[book "der:mtb-lagrange"]
theorem rows_same_of_common {H : Subgroup G} {P Q R : G} (hP : R ∈ row H P) (hQ : R ∈ row H Q) :
    row H P = row H Q := by
  obtain ⟨S, hS, rfl⟩ := hP
  obtain ⟨T, hT, h⟩ := hQ
  have h1 : P = Q * (T * S⁻¹) := by rw [← mul_assoc, ← h, mul_inv_cancel_right]
  ext X
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨T * S⁻¹ * U, H.mul_mem (H.mul_mem hT (H.inv_mem hS)) hU, by rw [h1, mul_assoc]⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨S * T⁻¹ * U, H.mul_mem (H.mul_mem hS (H.inv_mem hT)) hU, ?_⟩
    rw [h1]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

/-- **Derivation (the order of a subgroup divides the order of the group).** The order of the group
is the order of the subgroup times a whole number. -/
@[book "der:mtb-lagrange"]
theorem order_divides (H : Subgroup G) : ∃ m : ℕ, Nat.card G = m * Nat.card H :=
  ⟨H.index, H.index_mul_card.symm⟩

/-- The class of the move `R`: all moves that `R` becomes when one looks at it from the side of
another move `Q` of the group. -/
def moveClass (R : G) : Set G := {S | ∃ Q, S = Q * R * Q⁻¹}

/-- **Derivation (the size of a class divides the order of the group).** The size of the class of
`R`, times the number of the moves that change places with `R`, is the order of the group. -/
@[book "der:mtb-class-size"]
theorem class_size (R : G) : (moveClass R).ncard * {Q : G | Q * R = R * Q}.ncard = Nat.card G := by
  have h1 : MulAction.orbit (ConjAct G) R = moveClass R := by
    ext S
    simp only [MulAction.mem_orbit_iff, moveClass, Set.mem_ofPred_eq, ConjAct.smul_def]
    exact ⟨fun ⟨Q, hQ⟩ => ⟨ConjAct.ofConjAct Q, hQ.symm⟩,
      fun ⟨Q, hQ⟩ => ⟨ConjAct.toConjAct Q, hQ.symm⟩⟩
  have h2 : Nat.card (MulAction.stabilizer (ConjAct G) R) = {Q : G | Q * R = R * Q}.ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (ConjAct.ofConjAct.toEquiv.subtypeEquiv fun Q => ?_)
    rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
    rfl
  have h3 : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  rw [← h1, ← h2, ← MulAction.index_stabilizer, Subgroup.index_mul_card, h3]

/-- **Derivation (the size of a class divides the order of the group), the last line.** -/
@[book "der:mtb-class-size"]
theorem class_size_divides (R : G) : (moveClass R).ncard ∣ Nat.card G :=
  ⟨_, (class_size R).symm⟩

/-- **Proposition (each move once).** In the row of `P` each move `Q` stands exactly once, and in
the column of `P` as well. This holds for each group. -/
@[book "prop:mtb-each-once"]
theorem each_once (P Q : G) : (∃! R, P * R = Q) ∧ ∃! R, R * P = Q :=
  ⟨⟨P⁻¹ * Q, mul_inv_cancel_left P Q, fun R h => by rw [← h, inv_mul_cancel_left]⟩,
    ⟨Q * P⁻¹, inv_mul_cancel_right Q P, fun R h => by rw [← h, mul_inv_cancel_right]⟩⟩

end Chemistry3.F7
