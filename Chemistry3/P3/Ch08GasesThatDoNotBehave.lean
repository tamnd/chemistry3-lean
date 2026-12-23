/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P3 Chapter 8: Gases that Do Not Behave

This module states and proves the Lean boxes of Chapter 8 of the volume P3, for the equation of
van der Waals.

* The slope and the bend of a curve of one temperature, and the one point where both are zero.
* Above the critical temperature each curve falls all the way, so it has no loop.
* The rule of the two equal areas.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Set

/-- The pressure of van der Waals for one mole. The number `RT` is the gas constant times the
temperature. -/
noncomputable def waalsPressure (RT a b V : ℝ) : ℝ := RT / (V - b) - a / V ^ 2

/-! ### The critical point -/

/-- The slope of a curve of one temperature. -/
theorem waals_slope {RT a b V : ℝ} (hV : V ≠ 0) (hb : V - b ≠ 0) :
    HasDerivAt (waalsPressure RT a b) (-(RT / (V - b) ^ 2) + 2 * a / V ^ 3) V := by
  have h1 := (((hasDerivAt_id' V).sub_const b).fun_inv hb).const_mul RT
  have h2 := ((hasDerivAt_pow 2 V).fun_inv (pow_ne_zero 2 hV)).const_mul a
  have h3 : waalsPressure RT a b = fun v => RT * (v - b)⁻¹ - a * (v ^ 2)⁻¹ := by
    funext v
    rw [waalsPressure, div_eq_mul_inv, div_eq_mul_inv]
  rw [h3]
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

/-- The bend of a curve of one temperature: the slope of its slope. -/
theorem waals_bend {RT a b V : ℝ} (hV : V ≠ 0) (hb : V - b ≠ 0) :
    HasDerivAt (fun v => -(RT / (v - b) ^ 2) + 2 * a / v ^ 3)
      (2 * RT / (V - b) ^ 3 - 6 * a / V ^ 4) V := by
  have h1 := ((((hasDerivAt_id' V).sub_const b).fun_pow 2).fun_inv (pow_ne_zero 2 hb)).const_mul
    (-RT)
  have h2 := ((hasDerivAt_pow 3 V).fun_inv (pow_ne_zero 3 hV)).const_mul (2 * a)
  have h3 : (fun v => -(RT / (v - b) ^ 2) + 2 * a / v ^ 3) =
      fun v => -RT * ((v - b) ^ 2)⁻¹ + 2 * a * (v ^ 3)⁻¹ := by
    funext v
    ring
  rw [h3]
  refine (h1.add h2).congr_deriv ?_
  field_simp
  ring

/-- **Derivation (the critical point of van der Waals).** Ask for a volume and a temperature where
the curve is level and does not bend. There is one such pair and no other:
$V_\mathrm{c} = 3b$ and $RT_\mathrm{c} = \frac{8a}{27b}$. -/
@[book "der:fug-critical-constants"]
theorem vdw_critical {RT a b V : ℝ} (ha : 0 < a) (hb : 0 < b) (hV : b < V) :
    deriv (waalsPressure RT a b) V = 0 ∧ deriv (deriv (waalsPressure RT a b)) V = 0 ↔
      V = 3 * b ∧ RT = 8 * a / (27 * b) := by
  have hV0 : 0 < V := hb.trans hV
  have hVb : 0 < V - b := sub_pos.mpr hV
  have hslope : deriv (waalsPressure RT a b) =ᶠ[nhds V]
      fun v => -(RT / (v - b) ^ 2) + 2 * a / v ^ 3 := by
    filter_upwards [Ioi_mem_nhds hV] with v hv
    exact (waals_slope (hb.trans hv).ne' (sub_pos.mpr hv).ne').deriv
  rw [hslope.deriv_eq, hslope.eq_of_nhds, (waals_bend hV0.ne' hVb.ne').deriv]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : RT * V ^ 3 = 2 * a * (V - b) ^ 2 := by
      field_simp at h1
      linarith
    have h4 : RT * V ^ 4 = 3 * a * (V - b) ^ 3 := by
      field_simp at h2
      linarith
    have h5 : V = 3 * b := by
      have h6 : a * (V - b) ^ 2 * (V - 3 * b) = 0 := by linear_combination V * h3 - h4
      have h7 : a * (V - b) ^ 2 ≠ 0 := (mul_pos ha (pow_pos hVb 2)).ne'
      linarith [(mul_eq_zero.mp h6).resolve_left h7]
    refine ⟨h5, ?_⟩
    subst h5
    rw [eq_div_iff (by positivity)]
    refine mul_right_cancel₀ (pow_pos hb 2).ne' ?_
    linear_combination h3
  · rintro ⟨rfl, rfl⟩
    have h8 : 3 * b - b = 2 * b := by ring
    rw [h8]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- **Derivation (the critical point of van der Waals), the pressure.** The pressure at the critical
point is $\frac{a}{27b^2}$, and $\frac{pV}{RT}$ is $\frac{3}{8}$ there for every gas. -/
@[book "der:fug-critical-constants"]
theorem critical_pressure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    waalsPressure (8 * a / (27 * b)) a b (3 * b) = a / (27 * b ^ 2) ∧
      a / (27 * b ^ 2) * (3 * b) / (8 * a / (27 * b)) = 3 / 8 := by
  constructor
  · rw [waalsPressure, show 3 * b - b = 2 * b by ring]
    field_simp
    ring
  · field_simp

/-- **Derivation (the critical point of van der Waals), above it.** At a higher temperature the
curve falls at every volume. So it has no loop. -/
@[book "der:fug-critical-constants"]
theorem no_loop_above {RT a b V : ℝ} (ha : 0 < a) (hb : 0 < b) (hRT : 8 * a / (27 * b) < RT)
    (hV : b < V) : deriv (waalsPressure RT a b) V < 0 := by
  have hV0 : 0 < V := hb.trans hV
  have hVb : 0 < V - b := sub_pos.mpr hV
  rw [(waals_slope hV0.ne' hVb.ne').deriv, neg_add_lt_iff_lt_add, add_zero,
    div_lt_div_iff₀ (pow_pos hV0 3) (pow_pos hVb 2)]
  rw [div_lt_iff₀ (by positivity)] at hRT
  -- the square of the way to the critical volume decides
  have h1 : 0 ≤ (V - 3 * b) ^ 2 * (4 * V - 3 * b) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ a * ((V - 3 * b) ^ 2 * (4 * V - 3 * b)) := mul_nonneg ha.le h1
  have h3 : 8 * a * V ^ 3 < RT * (27 * b) * V ^ 3 := mul_lt_mul_of_pos_right hRT (pow_pos hV0 3)
  have h4 : 27 * b * (2 * a * (V - b) ^ 2) < 27 * b * (RT * V ^ 3) := by
    have h5 : 27 * b * (2 * a * (V - b) ^ 2) =
        8 * a * V ^ 3 - 2 * (a * ((V - 3 * b) ^ 2 * (4 * V - 3 * b))) := by ring
    rw [h5]
    linarith
  exact lt_of_mul_lt_mul_left h4 (by positivity)

/-! ### Two equal areas -/

/-- **Derivation (two equal areas).** At one temperature the chemical potential changes with the
volume by $V\,\mathrm{d}p$, along the whole curve. Both ends have the pressure $p_\mathrm{s}$. Then
the chemical potentials of the ends are equal exactly when the rectangle under the flat line and the
area under the curve are equal. The curve can be any one with a slope, not only that of van der
Waals. -/
@[book "der:fug-equal-areas"]
theorem equal_areas {p p' μ : ℝ → ℝ} {Vl Vg ps : ℝ}
    (hp : ∀ V ∈ uIcc Vl Vg, HasDerivAt p (p' V) V)
    (hμ : ∀ V ∈ uIcc Vl Vg, HasDerivAt μ (V * p' V) V) (hl : p Vl = ps) (hg : p Vg = ps) :
    μ Vl = μ Vg ↔ ps * (Vg - Vl) = ∫ V in Vl..Vg, p V := by
  have h1 : ∀ V ∈ uIcc Vl Vg, HasDerivAt (fun V => V * p V - μ V) (p V) V := fun V hV =>
    (((hasDerivAt_id' V).mul (hp V hV)).sub (hμ V hV)).congr_deriv (by ring)
  have h2 : ContinuousOn p (uIcc Vl Vg) := fun V hV => (hp V hV).continuousAt.continuousWithinAt
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2.intervalIntegrable
  rw [h3, hl, hg]
  constructor <;> intro h <;> linarith

end Chemistry3.P3
