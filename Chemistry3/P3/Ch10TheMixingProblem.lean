/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P3 Chapter 10: The Mixing Problem

This module states and proves the Lean boxes of Chapter 10 of the volume P3, for two substances.

* From the law of Raoult for A follows the law of Henry for B, and the constant when the range
  reaches pure B.
* The test with two areas.
* The curve of mixing has a hump exactly when `Ω` is larger than `2RT`.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Filter Real Set Topology

/-! ### From Raoult to Henry -/

/-- **Derivation (from Raoult for A to Henry for B).** The number $x$ is the mole fraction of B, and
the range goes from 0 up to $r$. In this range A obeys the law of Raoult,
$p_\mathrm{A} = (1 - x)\,p_\mathrm{A}^*$, and the law of Gibbs and Duhem holds for the logarithms of
the two pressures. Then there is one number $K$ with $p_\mathrm{B} = Kx$ in the whole range. -/
@[book "der:mix-raoult-gives-henry"]
theorem henry_of_raoult {pA pB A' B' : ℝ → ℝ} {P r : ℝ} (hP : 0 < P) (hr : 0 < r) (hr1 : r ≤ 1)
    (hB : ∀ x ∈ Ioo 0 r, 0 < pB x) (hraoult : ∀ x ∈ Ioo 0 r, pA x = (1 - x) * P)
    (hA' : ∀ x ∈ Ioo 0 r, HasDerivAt (fun x => log (pA x)) (A' x) x)
    (hB' : ∀ x ∈ Ioo 0 r, HasDerivAt (fun x => log (pB x)) (B' x) x)
    (hduhem : ∀ x ∈ Ioo 0 r, (1 - x) * A' x + x * B' x = 0) :
    ∃ K, 0 < K ∧ ∀ x ∈ Ioo 0 r, pB x = K * x := by
  -- the slope of the logarithm for A
  have h1 (x : ℝ) (hx : x ∈ Ioo 0 r) : (1 - x) * A' x = -1 := by
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : HasDerivAt (fun y => log ((1 - y) * P)) (-1 * P / ((1 - x) * P)) x :=
      (((hasDerivAt_id' x).const_sub 1).mul_const P).log (mul_pos hx1 hP).ne'
    have h3 := (hA' x hx).unique (h2.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => by
        change log (pA y) = log ((1 - y) * P)
        rw [hraoult y hy]))
    rw [h3]
    field_simp
  -- so `log p_B` and `log x` have the same slope
  have h4 (x : ℝ) (hx : x ∈ Ioo 0 r) : HasDerivAt (fun x => log (pB x) - log x) 0 x := by
    refine ((hB' x hx).sub (hasDerivAt_log hx.1.ne')).congr_deriv ?_
    have h5 : x * B' x = 1 := by linear_combination hduhem x hx - h1 x hx
    rw [sub_eq_zero, eq_comm]
    exact inv_eq_of_eq_inv (eq_inv_of_mul_eq_one_left h5)
  have hm : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  refine ⟨pB (r / 2) / (r / 2), div_pos (hB _ hm) hm.1, fun x hx => ?_⟩
  have hsub : uIcc (r / 2) x ⊆ Ioo 0 r := ordConnected_Ioo.uIcc_subset hm hx
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ))
    (fun y hy => h4 y (hsub hy)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h6
  have h7 : log (pB x) = log (pB (r / 2) / (r / 2) * x) := by
    rw [log_mul (div_pos (hB _ hm) hm.1).ne' hx.1.ne', log_div (hB _ hm).ne' hm.1.ne']
    linarith
  exact log_injOn_pos (hB x hx) (mul_pos (div_pos (hB _ hm) hm.1) hx.1) h7

/-- **Derivation (from Raoult for A to Henry for B), one ideal partner.** The range reaches pure B,
and the pressure of B makes no jump there. Then the constant is the pressure of pure B, so B obeys
the law of Raoult too. -/
@[book "der:mix-raoult-gives-henry"]
theorem ideal_partner {pB : ℝ → ℝ} {K : ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, pB x = K * x)
    (hend : ContinuousWithinAt pB (Iio 1) 1) : K = pB 1 := by
  have h1 : Tendsto (fun x : ℝ => K * x) (𝓝[<] 1) (𝓝 (K * 1)) :=
    ((continuous_const.mul continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : pB =ᶠ[𝓝[<] 1] fun x => K * x :=
    eventually_of_mem (Ioo_mem_nhdsLT one_pos) h
  have h3 := tendsto_nhds_unique (hend.tendsto.congr' h2) h1
  linarith

/-! ### The test with two areas -/

/-- **Derivation (the test with two areas).** The number $x$ is the mole fraction of A, and $f$ and
$g$ are the logarithms of the two activity coefficients. They make no jump from $x = 0$ to $x = 1$,
each is zero for the pure substance, and the law of Gibbs and Duhem holds between the ends. Then the
area under $f - g$ from 0 to 1 is zero. -/
@[book "der:mix-area-test"]
theorem area_test {f g f' g' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) (hA : f 1 = 0) (hB : g 0 = 0)
    (hduhem : ∀ x ∈ Ioo (0 : ℝ) 1, x * f' x + (1 - x) * g' x = 0) :
    ∫ x in (0 : ℝ)..1, (f x - g x) = 0 := by
  have hc : ContinuousOn (fun x => x * f x + (1 - x) * g x) (Icc 0 1) :=
    (continuousOn_id.mul hf).add ((continuousOn_const.sub continuousOn_id).mul hg)
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => x * f x + (1 - x) * g x) (f x - g x) x := by
    intro x hx
    refine (((hasDerivAt_id' x).mul (hf' x hx)).add
      (((hasDerivAt_id' x).const_sub 1).mul (hg' x hx))).congr_deriv ?_
    linear_combination hduhem x hx
  have hi : IntervalIntegrable (fun x => f x - g x) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hf.sub hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi, hA, hB]
  ring

/-! ### When the hump appears -/

/-- The Gibbs energy of mixing for one mole, with the mole fraction `x` of A. The number `RT` is the
gas constant times the temperature. -/
noncomputable def mixingEnergy (RT Ω x : ℝ) : ℝ :=
  RT * (x * log x + (1 - x) * log (1 - x)) + Ω * (x * (1 - x))

/-- The slope of the curve of mixing. -/
theorem mixing_slope {RT Ω x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mixingEnergy RT Ω) (RT * (log x - log (1 - x)) + Ω * (1 - 2 * x)) x := by
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hs := (hasDerivAt_id' x).const_sub 1
  refine (((((hasDerivAt_id' x).mul (hasDerivAt_log h0)).add
    (hs.mul (hs.log h1))).const_mul RT).add
      (((hasDerivAt_id' x).mul hs).const_mul Ω)).congr_deriv ?_
  field_simp
  ring

/-- The bend of the curve of mixing: the slope of its slope. -/
theorem mixing_bend {RT Ω x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => RT * (log x - log (1 - x)) + Ω * (1 - 2 * x))
      (RT / (x * (1 - x)) - 2 * Ω) x := by
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  refine ((((hasDerivAt_log h0).sub (((hasDerivAt_id' x).const_sub 1).log h1)).const_mul RT).add
    ((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul Ω)).congr_deriv ?_
  field_simp
  ring

/-- **Derivation (when does the hump appear?).** The curve of mixing bends upward from one pure
liquid to the other exactly when $\Omega \le 2RT$. So a hump is there exactly when
$\Omega > 2RT$. -/
@[book "der:mix-parting"]
theorem no_hump_iff {RT Ω : ℝ} (hRT : 0 < RT) :
    ConvexOn ℝ (Icc 0 1) (mixingEnergy RT Ω) ↔ Ω ≤ 2 * RT := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hΩ : 0 < Ω := by linarith
    -- a place a little to the right of the middle
    obtain ⟨u, hu0, hu⟩ : ∃ u, 0 < u ∧ u < 1 - 2 * RT / Ω :=
      exists_between (sub_pos.mpr ((div_lt_one hΩ).mpr hlt))
    have hu1 : u < 1 := by linarith [div_pos (mul_pos two_pos hRT) hΩ]
    have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hy : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlt' : (1 / 2 : ℝ) < (1 + u) / 2 := by linarith
    have h1 := (h.le_slope_of_hasDerivAt (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hy) hlt'
      (mixing_slope hm)).trans (h.slope_le_of_hasDerivAt (Ioo_subset_Icc_self hm)
        (Ioo_subset_Icc_self hy) hlt' (mixing_slope hy))
    have h2 : log ((1 + u) / 2) - log (1 - (1 + u) / 2) ≤ 2 * u / (1 - u) := by
      have h3 : (0 : ℝ) < 1 - u := by linarith
      rw [← log_div (by linarith) (by linarith)]
      have h4 := log_le_sub_one_of_pos (div_pos hy.1 (sub_pos.mpr hy.2))
      refine h4.trans (le_of_eq ?_)
      have h5 : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
      rw [h5]
      field_simp
      ring
    have h6 : (0 : ℝ) < 1 - u := by linarith
    have h7 : Ω * u ≤ RT * (2 * u / (1 - u)) := by
      have h8 := mul_le_mul_of_nonneg_left h2 hRT.le
      have h9 : RT * (log (1 / 2) - log (1 - 1 / 2)) + Ω * (1 - 2 * (1 / 2)) = 0 := by norm_num
      rw [h9] at h1
      linarith
    rw [← mul_div_assoc, le_div_iff₀ h6] at h7
    have h10 : Ω * (1 - u) ≤ 2 * RT := le_of_mul_le_mul_left (by linarith) hu0
    have h11 : 2 * RT / Ω < 1 - u := by linarith
    rw [div_lt_iff₀ hΩ] at h11
    linarith
  · intro h
    have hc : Continuous (mixingEnergy RT Ω) := by
      have h1 : Continuous fun x : ℝ => (1 - x) * log (1 - x) :=
        continuous_mul_log.comp (continuous_const.sub continuous_id)
      exact (continuous_const.mul (continuous_mul_log.add h1)).add
        (continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id)))
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hc.continuousOn
      (f' := fun x => RT * (log x - log (1 - x)) + Ω * (1 - 2 * x))
      (f'' := fun x => RT / (x * (1 - x)) - 2 * Ω) ?_ ?_ ?_ <;> rw [interior_Icc] <;> intro x hx
    · exact (mixing_slope hx).hasDerivWithinAt
    · exact (mixing_bend hx).hasDerivWithinAt
    · have h2 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      rw [sub_nonneg, le_div_iff₀ h2]
      -- the product `x (1 - x)` is at most one fourth
      have h3 : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg _
      have h4 : 2 * Ω * (x * (1 - x)) ≤ 4 * RT * (x * (1 - x)) :=
        mul_le_mul_of_nonneg_right (by linarith) h2.le
      have h5 : 0 ≤ RT * (1 - 2 * x) ^ 2 := mul_nonneg hRT.le h3
      linarith

/-- **Derivation (when does the hump appear?), the temperature.** For a pair with a positive
$\Omega$ the hump is there exactly below the temperature $\frac{\Omega}{2R}$. -/
@[book "der:mix-parting"]
theorem hump_iff_cold {R T Ω : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ¬ConvexOn ℝ (Icc 0 1) (mixingEnergy (R * T) Ω) ↔ T < Ω / (2 * R) := by
  rw [no_hump_iff (mul_pos hR hT), not_le, lt_div_iff₀ (mul_pos two_pos hR)]
  constructor <;> intro h <;> linarith

end Chemistry3.P3
