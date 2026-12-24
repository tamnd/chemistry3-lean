/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Chemistry3.Core
import Chemistry3.P2.Ch06HowFast

/-!
# E2 Chapter 1: Where It Goes

This module states and proves the Lean boxes of Chapter 1 of the volume E2: a store with a steady
source, from which each part leaves with the same chance.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.E2

open Real Set

/-- The law of the store `m`: at each time from the start on it changes by the source `S` minus
the loss `m / τ`. -/
def StoreLaw (S τ : ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt m (S - m t / τ) (Ici 0) t

/-- **Derivation (the way to the new steady state).** The source `S` and the residence time `τ` do
not change from the start on, and the store begins at $m_0$. It obeys the law of the store when, and
only when, $m(t) = m_\infty + (m_0 - m_\infty)\,e^{-t/\tau}$ at each later time, with the steady
state $m_\infty = S\tau$. -/
@[book "der:wdg-approach"]
theorem store_iff {S τ m₀ : ℝ} {m : ℝ → ℝ} (hτ : 0 < τ) :
    (StoreLaw S τ m ∧ m 0 = m₀) ↔
      ∀ t, 0 ≤ t → m t = S * τ + (m₀ - S * τ) * exp (-t / τ) := by
  have h1 (t : ℝ) : S - m t / τ = -(1 / τ * (m t - S * τ) ^ 1) := by
    have := hτ.ne'
    field_simp
    ring
  have h2 : StoreLaw S τ m ↔ P2.OrderLaw (1 / τ) 1 (Ici 0) fun t => m t - S * τ := by
    refine forall₂_congr fun t _ => ?_
    rw [h1, hasDerivWithinAt_sub_const_iff]
  have h3 : m 0 = m₀ ↔ m 0 - S * τ = m₀ - S * τ := sub_left_inj.symm
  rw [h2, h3, P2.firstOrder_iff]
  refine forall₂_congr fun t _ => ?_
  have h4 : -(1 / τ) * t = -t / τ := by ring
  rw [h4, sub_eq_iff_eq_add']

/-- **Derivation (the way to the new steady state), rest.** The store stands still when, and only
when, it holds $S\tau$. -/
@[book "der:wdg-approach"]
theorem store_rests_iff {S τ m : ℝ} (hτ : 0 < τ) : S - m / τ = 0 ↔ m = S * τ := by
  rw [sub_eq_zero, eq_div_iff hτ.ne', eq_comm]

end Chemistry3.E2
