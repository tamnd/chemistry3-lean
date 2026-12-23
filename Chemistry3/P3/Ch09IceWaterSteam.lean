/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.F1.Ch06ManyVariables

/-!
# P3 Chapter 9: Ice, Water, Steam

This module states and proves the Lean boxes of Chapter 9 of the volume P3.

* The slope of a border between two phases.
* The vapour pressure at two temperatures, for an ideal gas over a liquid without volume.
* The phase rule, as a count of the small steps that keep all phases in balance.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Filter Module Real Set Topology

/-! ### The slope of a border -/

/-- **Derivation (the equation of Clapeyron).** The two potentials are functions of $T$ and $p$ with
the slopes $-S$ and $V$. Along the border $p(T)$ they are equal. Then
$(V_\beta - V_\alpha)\,\frac{\mathrm{d}p}{\mathrm{d}T} = S_\beta - S_\alpha$. -/
@[book "der:ice-clapeyron"]
theorem border_slope {μ₁ μ₂ : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {S₁ S₂ V₁ V₂ T p' : ℝ}
    (h₁ : F1.HasSlopes μ₁ (-S₁) V₁ (T, p T)) (h₂ : F1.HasSlopes μ₂ (-S₂) V₂ (T, p T))
    (hp : HasDerivAt p p' T) (hline : ∀ᶠ t in 𝓝 T, μ₁ (t, p t) = μ₂ (t, p t)) :
    (V₂ - V₁) * p' = S₂ - S₁ := by
  have h3 := h₁.along (hasDerivAt_id' T) hp rfl rfl
  have h4 := h₂.along (hasDerivAt_id' T) hp rfl rfl
  have h5 := h3.unique (h4.congr_of_eventuallyEq hline)
  linear_combination -h5

/-- **Derivation (the equation of Clapeyron), with the heat.** On the border the two phases have the
same $H - TS$. When the volumes differ, the slope of the border is
$\frac{\Delta H}{T\,\Delta V}$. -/
@[book "der:ice-clapeyron"]
theorem clapeyron {H₁ H₂ S₁ S₂ V₁ V₂ T p' : ℝ} (hT : T ≠ 0) (hV : V₂ ≠ V₁)
    (hslope : (V₂ - V₁) * p' = S₂ - S₁) (hG : H₁ - T * S₁ = H₂ - T * S₂) :
    p' = (H₂ - H₁) / (T * (V₂ - V₁)) := by
  rw [eq_div_iff (mul_ne_zero hT (sub_ne_zero.mpr hV))]
  linear_combination T * hslope + hG

/-! ### The vapour line -/

/-- **Derivation (the equation of Clausius and Clapeyron).** The volume of the liquid is left out,
the vapour is an ideal gas, and the heat $L$ for one mole does not change. So the slope of the line
is $\frac{pL}{RT^2}$ at each temperature between the two. Then
$\ln\frac{p_2}{p_1} = -\frac{L}{R}\left(\frac{1}{T_2} - \frac{1}{T_1}\right)$. -/
@[book "der:ice-clausius-clapeyron"]
theorem vapour_line {p : ℝ → ℝ} {L R T₁ T₂ : ℝ} (hR : R ≠ 0) (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (hpos : ∀ T ∈ uIcc T₁ T₂, 0 < p T)
    (hp : ∀ T ∈ uIcc T₁ T₂, HasDerivAt p (p T * L / (R * T ^ 2)) T) :
    log (p T₂ / p T₁) = -(L / R) * (1 / T₂ - 1 / T₁) := by
  have hd : ∀ T ∈ uIcc T₁ T₂, HasDerivAt (fun T => log (p T) + L / R * T⁻¹) 0 T := by
    intro T hT
    have hT0 : T ≠ 0 := ((lt_min h₁ h₂).trans_le hT.1).ne'
    have hp0 := (hpos T hT).ne'
    refine (((hp T hT).log hp0).add ((hasDerivAt_inv hT0).const_mul (L / R))).congr_deriv ?_
    field_simp
    ring
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ)) hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h4
  rw [log_div (hpos T₂ right_mem_uIcc).ne' (hpos T₁ left_mem_uIcc).ne']
  linear_combination -h4

/-! ### Count the freedoms -/

/-- The unknowns of `q + 1` phases with `c + 1` components: the temperature and the pressure, and in
each phase the `c` mole fractions that are free. -/
abbrev Unknowns (c q : ℕ) := (Fin 2 → ℝ) × (Fin (q + 1) → Fin c → ℝ)

/-- The conditions: for each of the `c + 1` components there are `q` signs of equality. -/
abbrev Conditions (c q : ℕ) := Fin (c + 1) → Fin q → ℝ

/-- **Derivation (the phase rule), the count.** A small step of the unknowns changes the differences
of the potentials by the linear map `L`. The steps that keep the balance are those with the change
zero, and the freedoms are the dimension of this space. When the conditions are independent of each
other, the freedoms and the phases together are the components plus 2. Here $C = c + 1$ and
$P = q + 1$. -/
@[book "der:ice-phase-rule"]
theorem phase_rule {c q : ℕ} (L : Unknowns c q →ₗ[ℝ] Conditions c q)
    (hL : Function.Surjective L) :
    finrank ℝ (LinearMap.ker L) + (q + 1) = (c + 1) + 2 := by
  have h1 := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at h1
  simp only [Unknowns, Conditions, finrank_prod, finrank_pi_fintype, finrank_self, mul_one,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  linarith

/-- **Derivation (the phase rule), when some conditions say the same.** Without the assumption that
the conditions are independent, there can be more freedoms than the rule says, and never fewer. -/
@[book "der:ice-phase-rule"]
theorem at_least_phase_rule {c q : ℕ} (L : Unknowns c q →ₗ[ℝ] Conditions c q) :
    (c + 1) + 2 ≤ finrank ℝ (LinearMap.ker L) + (q + 1) := by
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range L)
  simp only [Unknowns, Conditions, finrank_prod, finrank_pi_fintype, finrank_self, mul_one,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1 h2
  linarith

/-- **Derivation (the phase rule), too many phases.** With independent conditions there are never
more phases than the components plus 2. So four phases of one pure substance are not in balance. -/
@[book "der:ice-phase-rule"]
theorem not_too_many_phases {c q : ℕ} (L : Unknowns c q →ₗ[ℝ] Conditions c q)
    (hL : Function.Surjective L) : q + 1 ≤ (c + 1) + 2 := by
  have := phase_rule L hL
  omega

end Chemistry3.P3
