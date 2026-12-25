/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Chemistry3.Core

/-!
# P7 Chapter 9: The Way to the Electrode

Two waits in a row, and the steady stream to a small ball. That a stream is proportional to the
slope of the concentration is Fick's law. It is the input here.
-/

namespace Chemistry3.P7

open Real Set Filter Topology

/-- **Derivation (two waits add up).** Here `x` is the concentration at the metal as a part of the
full one. The crossing carries the current $j_k x$, and the way carries $j_{lim}(1 - x)$. A current
$j > 0$ goes through both, with some `x`, when, and only when, $1/j = 1/j_k + 1/j_{lim}$. Both
$j_k$ and $j_{lim}$ are above zero. -/
@[book "der:way-two-waits"]
theorem two_waits_iff {j jk jl : ℝ} (hj : 0 < j) (hk : 0 < jk) (hl : 0 < jl) :
    (∃ x, j = jk * x ∧ j = jl * (1 - x)) ↔ 1 / j = 1 / jk + 1 / jl := by
  have e : 1 / j = 1 / jk + 1 / jl ↔ jk * jl = j * (jk + jl) := by
    have hj' := hj.ne'
    have hk' := hk.ne'
    have hl' := hl.ne'
    rw [div_add_div _ _ hk' hl', div_eq_div_iff hj' (mul_ne_zero hk' hl')]
    constructor <;> intro h <;> linear_combination h
  rw [e]
  constructor
  · rintro ⟨x, h1, h2⟩
    linear_combination (-jl) * h1 - jk * h2
  · intro h
    refine ⟨j / jk, (mul_div_cancel₀ j hk.ne').symm, ?_⟩
    rw [one_sub_div hk.ne', ← mul_div_assoc, eq_div_iff hk.ne']
    linear_combination -h

/-- **Derivation (the steady stream to a ball).** The ball has the radius $r_0 > 0$, and nothing is
left at its surface. Through each shell passes the same stream `S`, by Fick's law. Far away the
concentration goes to `c₀`. All this holds when, and only when, $S = 4πD r_0 c_0$ and
$c(r) = c_0 (1 - r_0/r)$ from the surface on. The diffusion coefficient `D` is above zero. -/
@[book "der:way-sphere"]
theorem ball_iff {D S r₀ c₀ : ℝ} {c : ℝ → ℝ} (hD : 0 < D) (hr : 0 < r₀) :
    ((∃ c' : ℝ → ℝ, ∀ r ∈ Ici r₀, HasDerivWithinAt c (c' r) (Ici r₀) r ∧
        S = 4 * π * r ^ 2 * D * c' r) ∧ c r₀ = 0 ∧ Tendsto c atTop (𝓝 c₀)) ↔
      S = 4 * π * D * r₀ * c₀ ∧ ∀ r ∈ Ici r₀, c r = c₀ * (1 - r₀ / r) := by
  have hπ := pi_pos
  have hr0 : r₀ ≠ 0 := hr.ne'
  have hfar : ∀ A B : ℝ, Tendsto (fun r => A * (1 - B / r)) atTop (𝓝 A) := by
    intro A B
    have := ((tendsto_const_nhds (x := B)).div_atTop tendsto_id).const_sub 1 |>.const_mul A
    simpa using this
  constructor
  · rintro ⟨⟨c', h⟩, h0, hc⟩
    set k : ℝ := S / (4 * π * D) with hk
    have hS : S = 4 * π * D * k := by rw [hk]; field_simp
    have hd : ∀ r ∈ Ici r₀, HasDerivWithinAt (fun r => c r + k * r⁻¹) 0 (Ici r₀) r := by
      intro r hr1
      have r1 : r ≠ 0 := (hr.trans_le hr1).ne'
      obtain ⟨h1, h2⟩ := h r hr1
      refine (h1.add (((hasDerivAt_inv r1).const_mul k).hasDerivWithinAt)).congr_deriv ?_
      have e : r ^ 2 * c' r = k := by
        refine mul_left_cancel₀ (by positivity : 4 * π * D ≠ 0) ?_
        linear_combination hS - h2
      rw [← e]
      field_simp
      ring
    have hw : ∀ r ∈ Ici r₀, c r = k / r₀ * (1 - r₀ / r) := by
      intro r hr1
      have r1 : r ≠ 0 := (hr.trans_le hr1).ne'
      have e := constant_of_has_deriv_right_zero
        (fun x hx => ((hd x hx.1).continuousWithinAt).mono Icc_subset_Ici_self)
        (fun x hx => (hd x hx.1).mono (Ici_subset_Ici.mpr hx.1)) r (right_mem_Icc.mpr hr1)
      simp only [h0, zero_add] at e
      have e2 : c r = k * r₀⁻¹ - k * r⁻¹ := by linear_combination e
      rw [e2]
      field_simp
    have hlim : c₀ = k / r₀ := by
      refine tendsto_nhds_unique hc ((hfar (k / r₀) r₀).congr' ?_)
      filter_upwards [eventually_ge_atTop r₀] with r hr1
      exact (hw r hr1).symm
    refine ⟨?_, fun r hr1 => by rw [hlim]; exact hw r hr1⟩
    rw [hlim, hS]
    field_simp
  · rintro ⟨hS, hw⟩
    refine ⟨⟨fun r => c₀ * r₀ / r ^ 2, fun r hr1 => ?_⟩, ?_, ?_⟩
    · have r1 : r ≠ 0 := (hr.trans_le hr1).ne'
      constructor
      · have e : HasDerivAt (fun r => c₀ * (1 - r₀ * r⁻¹)) (c₀ * r₀ / r ^ 2) r := by
          refine ((((hasDerivAt_inv r1).const_mul r₀).const_sub 1).const_mul c₀).congr_deriv ?_
          field_simp
        refine e.hasDerivWithinAt.congr (fun x hx => ?_) ?_
        · rw [hw x hx, div_eq_mul_inv]
        · rw [hw r hr1, div_eq_mul_inv]
      · rw [hS]
        field_simp
    · rw [hw r₀ self_mem_Ici, div_self hr0, sub_self, mul_zero]
    · refine (hfar c₀ r₀).congr' ?_
      filter_upwards [eventually_ge_atTop r₀] with r hr1
      exact (hw r hr1).symm

end Chemistry3.P7
