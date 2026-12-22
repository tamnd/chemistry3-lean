/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P1 Chapter 10: Dots That Predict

This module states and proves the Lean boxes of Chapter 10 of the volume P1.

* When each atom of a drawing has its full count, the number of shared pairs is half of the places
  minus the electrons.
* The formal charges in a drawing add up to the charge of the molecule or ion.

Both follow from one fact: a shared pair lies between two atoms, so it is counted twice. Lean counts
dots and lines. It does not say which drawing is the right one, or that a molecule obeys the octet
rule.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Finset

variable {A P : Type*} [Fintype A] [DecidableEq A] [Fintype P]

/-- **Model (dots and lines).** A drawing of a molecule has a finite set `A` of atoms and a finite
set `P` of shared pairs. Each atom has a number of electrons in lone pairs. Each shared pair lies
between two atoms, and these two are not the same atom. A double bond is two shared pairs between
the same two atoms. -/
@[book "mod:lew-lewis"]
structure Drawing (A P : Type*) where
  /-- The number of electrons in the lone pairs of an atom. -/
  lone : A → ℕ
  /-- The first of the two atoms of a shared pair. -/
  one : P → A
  /-- The second of the two atoms of a shared pair. -/
  other : P → A
  /-- The two atoms of a shared pair are different. -/
  apart : ∀ p, one p ≠ other p

namespace Drawing

/-- The number of shared pairs at an atom. -/
def pairsAt (D : Drawing A P) (i : A) : ℕ :=
  #{p | D.one p = i ∨ D.other p = i}

/-- The number of electrons in a drawing: all lone ones, and two for each shared pair. -/
def electrons (D : Drawing A P) : ℕ :=
  ∑ i, D.lone i + 2 * Fintype.card P

/-- The formal charge of an atom: the outer electrons of the free atom, minus its lone electrons,
minus one electron for each shared pair at the atom. -/
def formalCharge (D : Drawing A P) (outer : A → ℕ) (i : A) : ℤ :=
  outer i - D.lone i - D.pairsAt i

/-- Each shared pair is counted at two atoms. -/
theorem sum_pairsAt (D : Drawing A P) : ∑ i, D.pairsAt i = 2 * Fintype.card P := by
  have two : ∀ p, #{i | D.one p = i ∨ D.other p = i} = 2 := fun p => by
    have e : ({i | D.one p = i ∨ D.other p = i} : Finset A) = {D.one p, D.other p} := by
      ext i
      simp [eq_comm]
    rw [e, card_pair (D.apart p)]
  simp only [pairsAt, card_filter]
  rw [sum_comm]
  simp only [← card_filter, two]
  simp [mul_comm]

/-- **Derivation (the number of shared pairs).** Let each atom have its full count: its lone
electrons and two for each shared pair at it fill its places, two for hydrogen and eight for most
other atoms. Then the number of shared pairs is half of the difference between all places and the
electrons. The proof takes any number of places for each atom. -/
@[book "der:lew-bond-count"]
theorem bond_count (D : Drawing A P) {places : A → ℕ}
    (full : ∀ i, D.lone i + 2 * D.pairsAt i = places i) :
    (Fintype.card P : ℚ) = ((∑ i, places i : ℕ) - (D.electrons : ℚ)) / 2 := by
  have h : ∑ i, places i = D.electrons + 2 * Fintype.card P := by
    simp only [← full, sum_add_distrib, ← mul_sum, D.sum_pairsAt, electrons]
    ring
  rw [h]
  push_cast
  ring

/-- **Derivation (the formal charges add up).** Let the free atoms together have `outer` electrons,
and let the molecule or ion have the charge $q$, so $q$ electrons fewer are in the drawing. Then
the formal charges of all atoms add up to $q$, however the dots and lines are drawn. -/
@[book "der:lew-charge-sum"]
theorem formalCharge_sum (D : Drawing A P) {outer : A → ℕ} {q : ℤ}
    (count : (D.electrons : ℤ) = ∑ i, (outer i : ℤ) - q) :
    ∑ i, D.formalCharge outer i = q := by
  have h : ∑ i, (D.pairsAt i : ℤ) = 2 * Fintype.card P := by exact_mod_cast D.sum_pairsAt
  simp only [electrons] at count
  push_cast at count
  simp only [formalCharge, sum_sub_distrib, h]
  linarith

end Drawing

end Chemistry3.P1
