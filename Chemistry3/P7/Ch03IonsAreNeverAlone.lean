/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Chemistry3.Core

/-!
# P7 Chapter 3: Ions Are Never Alone

The potential around an ion in its cloud. The input is the law of the field for thin shells, with
the charge of the cloud proportional to the potential. These are the four physical steps of the
text, and Lean does not check them. What Lean checks is the mathematics after them: the screened
potential solves this law, and with a potential that dies away and a point charge in the middle it
is the only solution.
-/

namespace Chemistry3.P7

open Real Set Filter Topology

/-- The law of the cloud. The potential `φ` depends only on the distance $r > 0$, and `l` is the
Debye length. The flow of the field through a ball, without its constant factor, is $r^2 φ'$. It
grows from shell to shell by $r^2 φ / l^2$. This is Gauss's law for a thin shell, when the charge
in the shell is proportional to the potential. -/
def CloudLaw (l : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ φ' : ℝ → ℝ, (∀ r, 0 < r → HasDerivAt φ (φ' r) r) ∧
    ∀ r, 0 < r → HasDerivAt (fun s => s ^ 2 * φ' s) (r ^ 2 * φ r / l ^ 2) r

variable {l C : ℝ} {φ : ℝ → ℝ}

/-- A function with the slope zero at each distance above zero is constant there. -/
theorem const_of_slope_zero {w : ℝ → ℝ} (h : ∀ r, 0 < r → HasDerivAt w 0 r) :
    ∀ r, 0 < r → w r = w 1 := fun r hr =>
  (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos)

/-- Each solution of the law of the cloud is a sum of a part that dies away and a part that
grows. -/
theorem CloudLaw.two_parts (hl : 0 < l) (h : CloudLaw l φ) :
    ∃ a b : ℝ, ∀ r, 0 < r → r * φ r = a * exp (r / l) + b * exp (-(r / l)) := by
  obtain ⟨φ', h1, h2⟩ := h
  have hl0 : l ≠ 0 := hl.ne'
  -- the slope of the slope
  have h3 : ∀ r, 0 < r → HasDerivAt φ' (φ r / l ^ 2 - 2 * φ' r / r) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have e : (fun s => s ^ 2 * φ' s / s ^ 2) =ᶠ[𝓝 r] φ' := by
      filter_upwards [lt_mem_nhds hr] with s hs
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp
    refine (((h2 r hr).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)).congr_of_eventuallyEq
      e.symm).congr_deriv ?_
    field_simp
    push_cast
    ring
  have he : ∀ s r : ℝ, HasDerivAt (fun x => exp (s * (x / l))) (exp (s * (r / l)) * (s * (1 / l)))
      r := fun s r => (((hasDerivAt_id r).div_const l).const_mul s).exp
  have hu : ∀ r, 0 < r → HasDerivAt (fun x => x * φ x) (1 * φ r + r * φ' r) r :=
    fun r hr => (hasDerivAt_id r).mul (h1 r hr)
  have hv : ∀ r, 0 < r →
      HasDerivAt (fun x => 1 * φ x + x * φ' x) (r * φ r / l ^ 2) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    refine (((h1 r hr).const_mul 1).add ((hasDerivAt_id r).mul (h3 r hr))).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  -- two sums that do not change with the distance
  have hw : ∀ s : ℝ, s ^ 2 = 1 → ∀ r, 0 < r →
      (1 * φ r + r * φ' r + s * (r * φ r) / l) * exp (-s * (r / l)) =
        (1 * φ 1 + 1 * φ' 1 + s * (1 * φ 1) / l) * exp (-s * (1 / l)) := by
    intro s hs
    refine const_of_slope_zero
      (w := fun r => (1 * φ r + r * φ' r + s * (r * φ r) / l) * exp (-s * (r / l))) ?_
    intro r hr
    refine (((hv r hr).add (((hu r hr).const_mul s).div_const l)).mul (he (-s) r)).congr_deriv ?_
    have e : r * φ r / l ^ 2 + s * (1 * φ r + r * φ' r) / l
        + (1 * φ r + r * φ' r + s * (r * φ r) / l) * (-s * (1 / l)) = 0 := by
      field_simp
      linear_combination (-(r * φ r)) * hs
    simp only [Pi.add_apply]
    linear_combination exp (-s * (r / l)) * e
  refine ⟨l / 2 * ((1 * φ 1 + 1 * φ' 1 + 1 * (1 * φ 1) / l) * exp (-1 * (1 / l))),
    -(l / 2) * ((1 * φ 1 + 1 * φ' 1 + -1 * (1 * φ 1) / l) * exp (-(-1) * (1 / l))), ?_⟩
  intro r hr
  rw [← hw 1 (by norm_num) r hr, ← hw (-1) (by norm_num) r hr]
  have e1 : exp (-1 * (r / l)) * exp (r / l) = 1 := by
    rw [← exp_add]; simp
  have e2 : exp (-(-1) * (r / l)) * exp (-(r / l)) = 1 := by
    rw [← exp_add]; simp
  have e3 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
  simp only [div_eq_mul_inv] at e1 e2 ⊢
  linear_combination (-(l * 2⁻¹ * (1 * φ r + r * φ' r + 1 * (r * φ r) * l⁻¹))) * e1
    + (l * 2⁻¹ * (1 * φ r + r * φ' r + -1 * (r * φ r) * l⁻¹)) * e2 - (r * φ r) * e3

/-- The screened potential obeys the law of the cloud. -/
theorem cloud_solves (hl : 0 < l) (h : ∀ r, 0 < r → φ r = C / r * exp (-(r / l))) :
    CloudLaw l φ := by
  have hl0 : l ≠ 0 := hl.ne'
  have he : ∀ r : ℝ, HasDerivAt (fun x => exp (-(x / l))) (exp (-(r / l)) * (-(1 / l))) r :=
    fun r => ((hasDerivAt_id r).div_const l).neg.exp
  refine ⟨fun r => -(C / r ^ 2 + C / (r * l)) * exp (-(r / l)), ?_, ?_⟩
  · intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have e : φ =ᶠ[𝓝 r] fun x => C * x⁻¹ * exp (-(x / l)) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      rw [h s hs, div_eq_mul_inv]
    refine ((((hasDerivAt_inv hr0).const_mul C).mul (he r)).congr_of_eventuallyEq
      e).congr_deriv ?_
    field_simp
    ring
  · intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have e : (fun s => s ^ 2 * (-(C / s ^ 2 + C / (s * l)) * exp (-(s / l)))) =ᶠ[𝓝 r]
        fun s => (-C - C / l * s) * exp (-(s / l)) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp
      ring
    refine (((((hasDerivAt_id r).const_mul (C / l)).const_sub (-C)).mul
      (he r)).congr_of_eventuallyEq e).congr_deriv ?_
    rw [h r hr]
    simp only [id]
    field_simp
    ring

/-- **Law (an ion in its cloud).** The potential obeys the law of the cloud with the Debye length
$l > 0$. It dies away far from the ion. Close to the ion it is the potential $C/r$ of the bare ion,
in the sense that $rφ$ goes to $C$. All this holds when, and only when,
$φ(r) = (C/r)\,e^{-r/l}$ at each distance $r > 0$. In the text
$C = z_B e/(4π ε_r ε_0)$. -/
@[book "law:com-cloud"]
theorem cloud_iff (hl : 0 < l) :
    (CloudLaw l φ ∧ Tendsto φ atTop (𝓝 0) ∧ Tendsto (fun r => r * φ r) (𝓝[>] 0) (𝓝 C)) ↔
      ∀ r, 0 < r → φ r = C / r * exp (-(r / l)) := by
  have hdiv : Tendsto (fun r : ℝ => r / l) atTop atTop := tendsto_id.atTop_div_const hl
  constructor
  · rintro ⟨h, hfar, hnear⟩
    obtain ⟨a, b, hab⟩ := h.two_parts hl
    -- far away: the growing part is absent
    have ha : a = 0 := by
      have t1 : Tendsto (fun r : ℝ => r / l * exp (-(r / l))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
      have t2 : Tendsto (fun r : ℝ => exp (-(r / l))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp hdiv
      have t3 : Tendsto (fun r => l * (r / l * exp (-(r / l))) * φ r
          - b * (exp (-(r / l)) * exp (-(r / l)))) atTop (𝓝 (l * 0 * 0 - b * (0 * 0))) :=
        ((t1.const_mul l).mul hfar).sub ((t2.mul t2).const_mul b)
      have t4 : Tendsto (fun _ : ℝ => a) atTop (𝓝 (l * 0 * 0 - b * (0 * 0))) := by
        refine t3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with r hr
        have e1 : exp (r / l) * exp (-(r / l)) = 1 := by rw [← exp_add]; simp
        have e2 : l * (r / l) = r := mul_div_cancel₀ r hl.ne'
        linear_combination (exp (-(r / l)) * φ r) * e2 + exp (-(r / l)) * hab r hr + a * e1
      simpa using tendsto_nhds_unique tendsto_const_nhds t4
    -- close to the ion: the factor is the one of the bare ion
    have hb : b = C := by
      have t1 : Tendsto (fun r : ℝ => b * exp (-(r / l))) (𝓝[>] 0) (𝓝 b) := by
        have c : Continuous fun r : ℝ => b * exp (-(r / l)) := by fun_prop
        have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine tendsto_nhds_unique t1 (hnear.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hab r hr, ha, zero_mul, zero_add]
    intro r hr
    have h1 := hab r hr
    rw [ha, hb, zero_mul, zero_add] at h1
    rw [div_mul_eq_mul_div, eq_div_iff hr.ne', ← h1, mul_comm]
  · intro h
    refine ⟨cloud_solves hl h, ?_, ?_⟩
    · have t2 : Tendsto (fun r : ℝ => exp (-(r / l))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp hdiv
      have t1 : Tendsto (fun r : ℝ => C / r * exp (-(r / l))) atTop (𝓝 (0 * 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).mul t2
      rw [mul_zero] at t1
      refine t1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      exact (h r hr).symm
    · have t1 : Tendsto (fun r : ℝ => C * exp (-(r / l))) (𝓝[>] 0) (𝓝 C) := by
        have c : Continuous fun r : ℝ => C * exp (-(r / l)) := by fun_prop
        have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine t1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : r ≠ 0 := ne_of_gt hr
      rw [h r hr]
      field_simp

end Chemistry3.P7
