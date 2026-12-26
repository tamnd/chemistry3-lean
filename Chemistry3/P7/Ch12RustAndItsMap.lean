/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P7 Chapter 12: Rust and Its Map

Two reactions share one piece of metal. The two lines are measured, and they go in as they are.
Lean checks the crossing.
-/

namespace Chemistry3.P7

open Real

/-- **Derivation (the current of rust from two lines).** The potential of the metal rises by $b_1$
for each factor of ten in its current, and the potential of the taker falls by $b_2$. Both numbers
and the unit $j^*$ of the current are above zero. A current $j > 0$ lies on both lines at one
potential when, and only when, $\lg(j/j^*) = (A_2 - A_1)/(b_1 + b_2)$. -/
@[book "der:pou-corrosion-current"]
theorem lines_cross_iff {A₁ A₂ b₁ b₂ j j₀ : ℝ} (h1 : 0 < b₁) (h2 : 0 < b₂) :
    (∃ E, E = A₁ + b₁ * logb 10 (j / j₀) ∧ E = A₂ - b₂ * logb 10 (j / j₀)) ↔
      logb 10 (j / j₀) = (A₂ - A₁) / (b₁ + b₂) := by
  rw [eq_div_iff (add_pos h1 h2).ne']
  constructor
  · rintro ⟨E, e1, e2⟩
    linear_combination e2 - e1
  · intro h
    exact ⟨_, rfl, by linear_combination h⟩

/-- **Derivation (the current of rust from two lines), one current.** There is exactly one current
above zero that lies on both lines. -/
@[book "der:pou-corrosion-current"]
theorem one_rust_current {A₁ A₂ b₁ b₂ j₀ : ℝ} (h1 : 0 < b₁) (h2 : 0 < b₂) (h0 : 0 < j₀) :
    ∃! j, 0 < j ∧ ∃ E, E = A₁ + b₁ * logb 10 (j / j₀) ∧ E = A₂ - b₂ * logb 10 (j / j₀) := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h10' : (10 : ℝ) ≠ 1 := by norm_num
  simp only [lines_cross_iff h1 h2]
  refine ⟨j₀ * 10 ^ ((A₂ - A₁) / (b₁ + b₂)), ⟨by positivity, ?_⟩, ?_⟩
  · rw [mul_div_cancel_left₀ _ h0.ne', logb_rpow h10 h10']
  · rintro j ⟨hj, e⟩
    rw [← e, rpow_logb h10 h10' (div_pos hj h0), mul_div_cancel₀ _ h0.ne']

/-- **Derivation (the current of rust from two lines), a taker of any shape.** The current of the
metal grows with the potential. The current of the taker does not grow with it, for example at its
ceiling. Then the two currents are equal at one potential at most. -/
@[book "der:pou-corrosion-current"]
theorem one_potential {a c : ℝ → ℝ} (ha : StrictMono a) (hc : Antitone c) {E F : ℝ}
    (hE : a E = c E) (hF : a F = c F) : E = F := by
  rcases lt_trichotomy E F with h | h | h
  · linarith [ha h, hc h.le]
  · exact h
  · linarith [ha h, hc h.le]

end Chemistry3.P7
