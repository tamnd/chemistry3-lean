/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Chemistry3.Core

/-!
# T1 Chapter 8: Energy in a Flow

A gas is pressed together in small steps, and no heat leaves it. For one small step the text has
$c_p\,dT = v\,dp$ with $v = RT/(Mp)$. This is the input. Lean adds up the steps.
-/

namespace Chemistry3.T1

open Real Set

/-- **Derivation (from small steps to a power).** The temperature `T` of the gas is a function of
the pressure. At each pressure above zero $c_p\,dT/dp = RT/(Mp)$ holds, with constant $c_p$ and $M$
that are not zero. At the pressure $p_1 > 0$ the temperature is $T_1$. This holds when, and only
when, $T = T_1 (p/p_1)^{R/(M c_p)}$ at each pressure above zero. -/
@[book "der:enf-power-law"]
theorem power_law_iff {R M cp p₁ T₁ : ℝ} {T : ℝ → ℝ} (hM : M ≠ 0) (hc : cp ≠ 0) (hp : 0 < p₁) :
    ((∀ p, 0 < p → DifferentiableAt ℝ T p ∧ cp * deriv T p = R * T p / (M * p)) ∧ T p₁ = T₁) ↔
      ∀ p, 0 < p → T p = T₁ * (p / p₁) ^ (R / (M * cp)) := by
  set k : ℝ := R / (M * cp) with hk
  have hpow : ∀ s p : ℝ, 0 < p → HasDerivAt (fun x => (x / p₁) ^ s) (s * (p / p₁) ^ s / p) p := by
    intro s p h
    have hq : 0 < p / p₁ := div_pos h hp
    refine (((hasDerivAt_id p).div_const p₁).rpow_const (Or.inl hq.ne')).congr_deriv ?_
    rw [id, rpow_sub_one hq.ne']
    field_simp
  constructor
  · rintro ⟨h, h1⟩ p h0
    have hw : ∀ x, 0 < x → HasDerivAt (fun x => T x * (x / p₁) ^ (-k)) 0 x := by
      intro x hx
      obtain ⟨d, e⟩ := h x hx
      have e' : deriv T x = k * T x / x := by
        have : deriv T x = R * T x / (M * x) / cp := by rw [← e, mul_div_cancel_left₀ _ hc]
        rw [this, hk]
        field_simp
      refine (d.hasDerivAt.mul (hpow (-k) x hx)).congr_deriv ?_
      rw [e']
      ring
    have c : T p * (p / p₁) ^ (-k) = T p₁ * (p₁ / p₁) ^ (-k) :=
      (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hw x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hw x hx).deriv) (mem_Ioi.mpr h0) (mem_Ioi.mpr hp)
    rw [div_self hp.ne', one_rpow, mul_one, h1] at c
    have hq : 0 < p / p₁ := div_pos h0 hp
    rw [← c, mul_assoc, ← rpow_add hq, neg_add_cancel, rpow_zero, mul_one]
  · intro h
    refine ⟨fun p h0 => ?_, by rw [h p₁ hp, div_self hp.ne', one_rpow, mul_one]⟩
    have hd : HasDerivAt T (T₁ * (k * (p / p₁) ^ k / p)) p := by
      refine ((hpow k p h0).const_mul T₁).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h0] with x hx using h x hx
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, h p h0, hk]
    field_simp

end Chemistry3.T1
