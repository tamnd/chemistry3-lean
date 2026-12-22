/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P1 Chapter 12: The Magnet and the Liquid Oxygen

This module states and proves the Lean boxes of Chapter 12 of the volume P1.

* Two equal levels with a coupling part into two, one higher and one lower, and there is no third.
* Four electrons in the two levels gain nothing, and with an overlap of the waves they lose.
* Four equal levels with the same coupling between each two part into one and three.

The equations for the orbitals are a model of a molecule. Lean finds what follows from them. It
does not say that a molecule obeys them.

All energies are pure numbers in one unit. Each declaration that carries a statement of the book has
the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Chemistry3.P1

/-- **Derivation (two equal levels part).** An orbital has the part $c_1$ of the left wave and $c_2$
of the right one, and not both are zero. An electron that stays with one atom has the energy
$\alpha$, and the coupling $\beta$ is not zero. Then the orbital has a fixed energy $E$ in exactly
two cases: it is the sum of the waves with $E = \alpha + \beta$, or it is the difference with
$E = \alpha - \beta$. -/
@[book "der:mag-two-levels"]
theorem two_levels {α β E c₁ c₂ : ℝ} (hβ : β ≠ 0) (hc : ¬(c₁ = 0 ∧ c₂ = 0)) :
    (α * c₁ + β * c₂ = E * c₁ ∧ β * c₁ + α * c₂ = E * c₂) ↔
      (E = α + β ∧ c₂ = c₁) ∨ (E = α - β ∧ c₂ = -c₁) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hp : (α + β - E) * (c₁ + c₂) = 0 := by linear_combination h1 + h2
    have hm : (α - β - E) * (c₁ - c₂) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp hp with hE | hs
    · rcases mul_eq_zero.mp hm with hE' | hd
      · exact absurd (by linarith) hβ
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rcases mul_eq_zero.mp hm with hE' | hd
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact absurd ⟨by linarith, by linarith⟩ hc
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring

/-- Two electrons in the lower level and two in the upper one have the energy of four electrons in
separate atoms. The coupling drops out. -/
@[book "der:mag-no-helium-molecule"]
theorem four_electrons_gain_nothing (α β : ℝ) : 2 * (α + β) + 2 * (α - β) = 4 * α := by
  ring

/-- **Derivation (why four electrons gain nothing).** Count the energy from the level of a separate
atom, and let the waves have an overlap $S$ between 0 and 1. The coupling $\beta$ is below zero. The
two levels are $\beta/(1 + S)$ and $-\beta/(1 - S)$. Then four electrons have the energy
$-4\beta S/(1 - S^2)$, and this is above zero: the two atoms push each other away. -/
@[book "der:mag-no-helium-molecule"]
theorem four_electrons_push {β S : ℝ} (hβ : β < 0) (hS : 0 < S) (hS' : S < 1) :
    2 * (β / (1 + S)) + 2 * (-β / (1 - S)) = -4 * β * S / (1 - S ^ 2) ∧
      0 < -4 * β * S / (1 - S ^ 2) := by
  have h1 : 0 < 1 + S := by linarith
  have h2 : 0 < 1 - S := by linarith
  have h3 : 1 - S ^ 2 = (1 + S) * (1 - S) := by ring
  have h4 : 0 < -β := neg_pos.mpr hβ
  constructor
  · rw [h3]
    field_simp
    ring
  · rw [h3]
    have h5 : -4 * β * S = 4 * (-β) * S := by ring
    rw [h5]
    positivity

/-- The three orbitals of the text, $(1, 1, -1, -1)$, $(1, -1, 1, -1)$ and $(1, -1, -1, 1)$, are
all that is needed: each choice of four amounts that add up to zero is a sum of multiples of them,
in one way only. So this level has three orbitals. -/
@[book "der:mag-four-bonds"]
theorem three_orbitals {c₁ c₂ c₃ c₄ : ℝ} (hs : c₁ + c₂ + c₃ + c₄ = 0) (x y z : ℝ) :
    (c₁ = x + y + z ∧ c₂ = x - y - z ∧ c₃ = -x + y - z ∧ c₄ = -x - y + z) ↔
      x = (c₁ + c₂) / 2 ∧ y = (c₁ + c₃) / 2 ∧ z = (c₁ + c₄) / 2 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Derivation (four equal levels part into one and three).** Four bonds have the energy $\alpha$
each, and each two of them have the coupling $\beta$, which is not zero. An orbital has the amounts
$c_1$ to $c_4$ of the four, not all zero. It has a fixed energy $E$ in exactly two cases: all four
amounts are equal and $E = \alpha + 3\beta$, or they add up to zero and $E = \alpha - \beta$. -/
@[book "der:mag-four-bonds"]
theorem four_levels {α β E : ℝ} {c : Fin 4 → ℝ} (hβ : β ≠ 0) (hc : ∃ i, c i ≠ 0) :
    (∀ i, α * c i + β * (∑ j, c j - c i) = E * c i) ↔
      (E = α + 3 * β ∧ ∀ i j, c i = c j) ∨ (E = α - β ∧ ∑ j, c j = 0) := by
  constructor
  · intro h
    have key (i : Fin 4) : (α - β - E) * c i = -β * ∑ j, c j := by linear_combination h i
    by_cases hE : α - β - E = 0
    · right
      have h0 := key 0
      rw [hE, zero_mul] at h0
      exact ⟨by linarith, (mul_eq_zero.mp h0.symm).resolve_left (neg_ne_zero.mpr hβ)⟩
    · left
      have hall (i j : Fin 4) : c i = c j := mul_left_cancel₀ hE ((key i).trans (key j).symm)
      obtain ⟨i, hi⟩ := hc
      have hsum : ∑ j, c j = 4 * c i := by
        rw [Fin.sum_univ_four, hall 0 i, hall 1 i, hall 2 i, hall 3 i]
        ring
      have h1 : (α + 3 * β - E) * c i = 0 := by
        have h2 := key i
        rw [hsum] at h2
        linear_combination h2
      exact ⟨by linarith [(mul_eq_zero.mp h1).resolve_right hi], hall⟩
  · rintro (⟨rfl, hall⟩ | ⟨rfl, hs⟩) i
    · rw [Fin.sum_univ_four, hall 0 i, hall 1 i, hall 2 i, hall 3 i]
      ring
    · rw [hs]
      ring

end Chemistry3.P1
