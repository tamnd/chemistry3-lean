/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Chemistry3.F1.Ch07RateEquations
import Chemistry3.Core

/-!
# T1 Chapter 10: Balances in Time

A stirred tank with clean water flowing in, and a box that fills while a fixed share of its content
leaves. The balances are the input. The mathematics is the one of F1 Chapter 7.
-/

namespace Chemistry3.T1

open Real Set Filter Topology

/-- **Theorem (washing out a stirred tank).** The tank has the volume $V$ and the flow $\dot V$
(here `F`), both above zero. The amount $Vc$ changes by $-\dot V c$, and at the start the
concentration is $c_0$. This holds when, and only when, $c = c_0 e^{-t/τ}$ with $τ = V/\dot V$ at
each time from the start on. -/
@[book "thm:tim-washout"]
theorem tank_washes_out {V F c₀ : ℝ} {c : ℝ → ℝ} (hV : 0 < V) (hF : 0 < F) :
    ((∀ t, 0 ≤ t → HasDerivWithinAt (fun s => V * c s) (0 - F * c t) (Ici 0) t) ∧ c 0 = c₀) ↔
      ∀ t, 0 ≤ t → c t = c₀ * exp (-t / (V / F)) := by
  have hV0 : V ≠ 0 := hV.ne'
  have hF0 : F ≠ 0 := hF.ne'
  have e : (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => V * c s) (0 - F * c t) (Ici 0) t) ↔
      F1.FirstOrder (F / V) c := by
    constructor
    · intro h t ht
      refine (((h t ht).const_mul V⁻¹).congr_deriv ?_).congr
        (fun x _ => (inv_mul_cancel_left₀ hV0 (c x)).symm)
        (inv_mul_cancel_left₀ hV0 (c t)).symm
      field_simp
      ring
    · intro h t ht
      refine ((h t ht).const_mul V).congr_deriv ?_
      field_simp
      ring
  rw [e, F1.firstOrder_iff]
  refine forall₂_congr fun t _ => ?_
  rw [show -(F / V) * t = -t / (V / F) by field_simp]

/-- The balance of a box with the steady flow `f` into it. In each unit of time the share $1/τ$ of
the content leaves. -/
def Fills (f τ : ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt m (f - m t / τ) (Ici 0) t

variable {f τ : ℝ} {m : ℝ → ℝ}

theorem fills_iff : Fills f τ m ↔ F1.SteadySupply f (1 / τ) m := by
  refine forall₂_congr fun t _ => ?_
  rw [one_div_mul_eq_div]

/-- **Theorem (a content that comes to rest), the curve.** A box starts empty and has the balance
$dm/dt = \dot m_{in} - m/τ$ (here `f` for the flow), with $τ$ above zero. This holds when, and only
when, $m = \dot m_{in} τ (1 - e^{-t/τ})$ at each time from the start on. -/
@[book "thm:tim-to-rest"]
theorem comes_to_rest (hτ : 0 < τ) :
    (Fills f τ m ∧ m 0 = 0) ↔ ∀ t, 0 ≤ t → m t = f * τ * (1 - exp (-t / τ)) := by
  rw [fills_iff, F1.steadySupply_iff (one_div_pos.mpr hτ).ne']
  refine forall₂_congr fun t _ => ?_
  rw [show -(1 / τ) * t = -t / τ by ring, one_div, div_inv_eq_mul]
  constructor <;> intro e <;> linear_combination e

/-- **Theorem (a content that comes to rest), the end.** The content comes as near to
$\dot m_{in} τ$ as you like. This holds for each start, also for a box that is not empty. -/
@[book "thm:tim-to-rest"]
theorem rest_value (hτ : 0 < τ) (h : Fills f τ m) : Tendsto m atTop (𝓝 (f * τ)) := by
  simpa only [one_div, div_inv_eq_mul] using (fills_iff.mp h).tendsto (one_div_pos.mpr hτ)

/-- **Theorem (a content that comes to rest), three mean times.** From three mean times on, a box
that started empty holds more than 95 percent of the end value, and less than the end value. The
flow `f` and the mean time are above zero. -/
@[book "thm:tim-to-rest"]
theorem three_mean_times (hτ : 0 < τ) (hf : 0 < f) (h : Fills f τ m) (h0 : m 0 = 0) {t : ℝ}
    (ht : 3 * τ ≤ t) : 0.95 * (f * τ) < m t ∧ m t < f * τ := by
  have ht0 : 0 ≤ t := by linarith
  rw [(comes_to_rest hτ).mp ⟨h, h0⟩ t ht0]
  have hm : 0 < f * τ := mul_pos hf hτ
  have e1 : exp (-t / τ) ≤ exp (-3) := by
    refine exp_le_exp.mpr ?_
    rw [div_le_iff₀ hτ]
    linarith
  have e2 : exp (-3) < 0.05 := by
    have h1 : (20 : ℝ) < exp 3 := by
      have h2 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      have h3 : (2.7182 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
      rw [h2]
      calc (20 : ℝ) < 2.7182 ^ 3 := by norm_num
        _ < exp 1 ^ 3 := pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
    rw [exp_neg, inv_lt_comm₀ (exp_pos 3) (by norm_num)]
    norm_num
    exact h1
  have e3 := exp_pos (-t / τ)
  constructor <;> nlinarith

end Chemistry3.T1
