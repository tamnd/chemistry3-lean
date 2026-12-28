/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Chemistry3.Core

/-!
# E2 Chapter 12: Waste and Repair

The retardation factor. That holding and letting go are fast, so that each molecule is in the water
for the share of the time that the balance gives, is an input here.
-/

namespace Chemistry3.E2

/-- **Law (the retardation factor).** One litre of ground has `ε` litres of water and `ρ` kilograms
of dry soil. With `c` in each litre of water there is $K_d c$ at each kilogram of soil. A molecule
goes with the speed `v` of the water while it is in the water, and it stands still at a grain. So
the speed `u` of the substance is `v` times the share that is in the water. Then
$v/u = 1 + ρK_d/ε$, and this is 1 exactly for a substance that is never held. The numbers `ε`, `ρ`,
`c` and `v` are above zero, and $K_d$ is not below zero. -/
@[book "law:wst-retardation"]
theorem retardation {ε ρ Kd c v u : ℝ} (he : 0 < ε) (hr : 0 < ρ) (hK : 0 ≤ Kd) (hc : 0 < c)
    (hv : 0 < v) (hu : u = v * (ε * c / (ε * c + ρ * (Kd * c)))) :
    v / u = 1 + ρ * Kd / ε ∧ (v / u = 1 ↔ Kd = 0) := by
  have hs : 0 < ε * c + ρ * (Kd * c) := by positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have e : v / u = 1 + ρ * Kd / ε := by
    rw [div_eq_iff hu0.ne', hu]
    field_simp
  refine ⟨e, ?_⟩
  rw [e, add_eq_left, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hr.ne'
    · exact h
    · exact absurd h he.ne'
  · exact fun h => Or.inl (Or.inr h)

end Chemistry3.E2
