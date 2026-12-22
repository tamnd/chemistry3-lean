/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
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

The two equations for the orbital are a model of a molecule. Lean finds what follows from them. It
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

end Chemistry3.P1
