/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P7 Chapter 11: Listening to an Electrode

The half circle. A resistance and a layer stand side by side, and the resistance of the liquid
stands in front of them. How such parts add up goes in as it is. That an electrode behaves like
these three parts is not in these proofs.
-/

namespace Chemistry3.P7

open Complex Filter Topology

/-- The impedance of the liquid `Rs` in a row with a resistance `R` and a layer `C` side by side,
for the angular frequency `ω`. Side by side the values one over the impedance add up. -/
noncomputable def cellImpedance (Rs R C ω : ℝ) : ℂ :=
  Rs + 1 / (1 / (R : ℂ) + I * ω * C)

variable {Rs R C ω : ℝ}

/-- **Derivation (the half circle), its two shadows.** With $x = ωRC$ and a resistance `R` that is
not zero, the real part is $R_s + R/(1 + x^2)$, and minus the imaginary part is $Rx/(1 + x^2)$. -/
@[book "der:imp-half-circle"]
theorem two_shadows (hR : R ≠ 0) :
    (cellImpedance Rs R C ω).re = Rs + R / (1 + (ω * R * C) ^ 2) ∧
      -(cellImpedance Rs R C ω).im = R * (ω * R * C) / (1 + (ω * R * C) ^ 2) := by
  have hd : 1 + (ω * R * C) ^ 2 ≠ 0 := by positivity
  have hw : 1 / (R : ℂ) + I * ω * C = Complex.mk (1 / R) (ω * C) := by
    rw [show 1 / (R : ℂ) = ((1 / R : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext <;> simp
  have h : Complex.mk (R / (1 + (ω * R * C) ^ 2)) (-(R * (ω * R * C) / (1 + (ω * R * C) ^ 2))) *
      Complex.mk (1 / R) (ω * C) = 1 := by
    apply Complex.ext
    · rw [mul_re, one_re]
      field_simp
      ring
    · rw [mul_im, one_im]
      field_simp
      ring
  have e : 1 / (1 / (R : ℂ) + I * ω * C) =
      Complex.mk (R / (1 + (ω * R * C) ^ 2)) (-(R * (ω * R * C) / (1 + (ω * R * C) ^ 2))) := by
    rw [hw]
    exact ((eq_div_iff (right_ne_zero_of_mul_eq_one h)).mpr h).symm
  rw [cellImpedance, e]
  constructor <;> simp

/-- **Derivation (the half circle), it is a circle.** The resistance `R` is not zero. Each point has
the distance $R/2$ from the middle of the base, which lies at $R_s + R/2$. With `R`, `C` and the
frequency not below zero, the point does not lie below the base. -/
@[book "der:imp-half-circle"]
theorem on_the_circle (hR : R ≠ 0) :
    ((cellImpedance Rs R C ω).re - (Rs + R / 2)) ^ 2 + (cellImpedance Rs R C ω).im ^ 2 =
        (R / 2) ^ 2 ∧
      (0 ≤ R → 0 ≤ C → 0 ≤ ω → 0 ≤ -(cellImpedance Rs R C ω).im) := by
  obtain ⟨h1, h2⟩ := two_shadows (Rs := Rs) (C := C) (ω := ω) hR
  have hd : 1 + (ω * R * C) ^ 2 ≠ 0 := by positivity
  refine ⟨?_, fun a b c => ?_⟩
  · rw [← neg_sq (cellImpedance Rs R C ω).im, h1, h2]
    field_simp
    ring
  · rw [h2]
    positivity

/-- **Derivation (the half circle), its top.** For a resistance above zero no point is higher than
$R/2$, and the height is $R/2$ when, and only when, $ωRC = 1$. -/
@[book "der:imp-half-circle"]
theorem top_of_circle (hR : 0 < R) :
    -(cellImpedance Rs R C ω).im ≤ R / 2 ∧
      (-(cellImpedance Rs R C ω).im = R / 2 ↔ ω * R * C = 1) := by
  rw [(two_shadows hR.ne').2]
  generalize ω * R * C = x
  have hd : 0 < 1 + x ^ 2 := by positivity
  constructor
  · rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hR.le (sq_nonneg (x - 1))]
  · rw [div_eq_iff hd.ne']
    constructor
    · intro h
      have h1 : R * (x - 1) ^ 2 = 0 := by linear_combination -2 * h
      have h2 := (mul_eq_zero.mp h1).resolve_left hR.ne'
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
    · rintro rfl
      ring

/-- **Derivation (the half circle), its two ends.** At the frequency zero the point is at
$R_s + R$. For a frequency that grows without end the point goes to $R_s$. Here `R` and `C` are
above zero. -/
@[book "der:imp-half-circle"]
theorem two_ends (hR : 0 < R) (hC : 0 < C) :
    cellImpedance Rs R C 0 = Rs + R ∧
      Tendsto (fun ω => (cellImpedance Rs R C ω).re) atTop (𝓝 Rs) ∧
      Tendsto (fun ω => (cellImpedance Rs R C ω).im) atTop (𝓝 0) := by
  have hx : Tendsto (fun ω : ℝ => ω * R * C) atTop atTop :=
    (tendsto_id.atTop_mul_const hR).atTop_mul_const hC
  have hq : Tendsto (fun ω : ℝ => 1 + (ω * R * C) ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp hx)
  refine ⟨by simp [cellImpedance], ?_, ?_⟩
  · have h : Tendsto (fun ω : ℝ => Rs + R / (1 + (ω * R * C) ^ 2)) atTop (𝓝 (Rs + 0)) :=
      (hq.const_div_atTop R).const_add Rs
    rw [add_zero] at h
    exact h.congr fun ω => ((two_shadows hR.ne').1).symm
  · have h : Tendsto (fun ω : ℝ => R / (ω * R * C)) atTop (𝓝 0) := hx.const_div_atTop R
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hx.eventually_gt_atTop 0] with ω hω
    have hd : 0 < 1 + (ω * R * C) ^ 2 := by positivity
    rw [Real.norm_eq_abs, ← abs_neg, (two_shadows hR.ne').2, abs_of_nonneg (by positivity),
      div_le_div_iff₀ hd hω]
    nlinarith

end Chemistry3.P7
