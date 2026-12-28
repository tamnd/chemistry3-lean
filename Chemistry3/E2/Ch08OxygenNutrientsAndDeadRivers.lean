/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Chemistry3.Core
import Chemistry3.P2.Ch06HowFast

/-!
# E2 Chapter 8: Oxygen, Nutrients and Dead Rivers

The oxygen sag. The waste decays with the constant `kd`, and the lack of oxygen grows by what
decays and shrinks by what the air gives, with the constant `kr`. These two laws go in, and the two
constants are above zero and not equal. That a river obeys the two laws is not in these proofs.
-/

namespace Chemistry3.E2

open Real Set

/-- The lack of oxygen after the time `t`, by the formula of the book. `L₀` is the waste at the
start and `D₀` the lack at the start. -/
noncomputable def sag (kd kr L₀ D₀ t : ℝ) : ℝ :=
  kd * L₀ / (kr - kd) * (exp (-kd * t) - exp (-kr * t)) + D₀ * exp (-kr * t)

/-- The time of the lowest oxygen, by the formula of the book. -/
noncomputable def lowTime (kd kr L₀ D₀ : ℝ) : ℝ :=
  1 / (kr - kd) * log (kr / kd * (1 - D₀ * (kr - kd) / (kd * L₀)))

variable {kd kr L₀ D₀ : ℝ}

theorem hasDerivAt_sag (h : kr ≠ kd) (t : ℝ) :
    HasDerivAt (sag kd kr L₀ D₀)
      (kd * (L₀ * exp (-kd * t)) - kr * sag kd kr L₀ D₀ t) t := by
  have e (k : ℝ) : HasDerivAt (fun x => exp (-k * x)) (exp (-k * t) * (-k * 1)) t :=
    ((hasDerivAt_id t).const_mul (-k)).exp
  have hA : kd * L₀ / (kr - kd) * (kr - kd) = kd * L₀ := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ((((e kd).sub (e kr)).const_mul (kd * L₀ / (kr - kd))).add
    ((e kr).const_mul D₀)).congr_deriv ?_
  unfold sag
  linear_combination exp (-kd * t) * hA

/-- **Law (the oxygen sag), the formula.** The waste `L` decays by a law of the first order. The
lack `D` grows by what decays and shrinks by what the air gives. Both constants stay the same, and
they are not equal. This holds from the start on when, and only when, `L` is
$L_0 e^{-k_d t}$ and `D` is the formula of the book. -/
@[book "law:bod-sag"]
theorem sag_iff {L D : ℝ → ℝ} (h : kr ≠ kd) :
    ((P2.OrderLaw kd 1 (Ici 0) L ∧ L 0 = L₀) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt D (kd * L t - kr * D t) (Ici 0) t) ∧ D 0 = D₀) ↔
      ∀ t, 0 ≤ t → L t = L₀ * exp (-kd * t) ∧ D t = sag kd kr L₀ D₀ t := by
  have s0 : sag kd kr L₀ D₀ 0 = D₀ := by simp [sag]
  rw [P2.firstOrder_iff]
  constructor
  · rintro ⟨hL, hD, h0⟩
    have hE : P2.OrderLaw kr 1 (Ici 0) fun t => D t - sag kd kr L₀ D₀ t := by
      intro t ht
      refine ((hD t ht).sub (hasDerivAt_sag h t).hasDerivWithinAt).congr_deriv ?_
      rw [hL t ht]
      ring
    have z := P2.firstOrder_iff.mp ⟨hE, by rw [h0, s0, sub_self]⟩
    refine fun t ht => ⟨hL t ht, ?_⟩
    have := z t ht
    rw [zero_mul] at this
    exact sub_eq_zero.mp this
  · intro H
    refine ⟨fun t ht => (H t ht).1, fun t ht => ?_, by rw [(H 0 le_rfl).2, s0]⟩
    rw [(H t ht).1, (H t ht).2]
    exact (hasDerivAt_sag h t).hasDerivWithinAt.congr (fun x hx => (H x hx).2) (H t ht).2

/-! ### The lowest point -/

theorem exp_gap_pos {δ s t : ℝ} (hδ : δ ≠ 0) (h : t < s) :
    0 < (exp (-δ * t) - exp (-δ * s)) / δ := by
  rcases lt_or_gt_of_ne hδ with n | p
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr (by nlinarith))) n
  · exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith))) p

/-- The speed of the lack: what decays minus what the air gives. -/
noncomputable def sagSpeed (kd kr L₀ D₀ t : ℝ) : ℝ :=
  kd * (L₀ * exp (-kd * t)) - kr * sag kd kr L₀ D₀ t

theorem sagSpeed_eq (h : kr ≠ kd) (t : ℝ) :
    sagSpeed kd kr L₀ D₀ t * (kr - kd) = exp (-kd * t) *
      (kr * (kd * L₀ - D₀ * (kr - kd)) * exp (-(kr - kd) * t) - kd ^ 2 * L₀) := by
  have hA : kd * L₀ / (kr - kd) * (kr - kd) = kd * L₀ := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have e : exp (-kr * t) = exp (-kd * t) * exp (-(kr - kd) * t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold sagSpeed sag
  rw [e]
  linear_combination
    -kr * (exp (-kd * t) - exp (-kd * t) * exp (-(kr - kd) * t)) * hA

theorem exp_lowTime (hd : 0 < kd) (hr : 0 < kr) (h : kr ≠ kd) (hL : 0 < L₀)
    (hc : 0 < kd * L₀ - D₀ * (kr - kd)) :
    kr * (kd * L₀ - D₀ * (kr - kd)) * exp (-(kr - kd) * lowTime kd kr L₀ D₀) = kd ^ 2 * L₀ := by
  have hδ : kr - kd ≠ 0 := sub_ne_zero.mpr h
  have hk : 0 < kd * L₀ := mul_pos hd hL
  have e1 : kr / kd * (1 - D₀ * (kr - kd) / (kd * L₀)) =
      kr * (kd * L₀ - D₀ * (kr - kd)) / (kd ^ 2 * L₀) := by
    have h1 := hd.ne'
    have h2 := hL.ne'
    field_simp
  have p : 0 < kr * (kd * L₀ - D₀ * (kr - kd)) := mul_pos hr hc
  have q : 0 < kd ^ 2 * L₀ := by positivity
  have e2 : -(kr - kd) * lowTime kd kr L₀ D₀ =
      -log (kr * (kd * L₀ - D₀ * (kr - kd)) / (kd ^ 2 * L₀)) := by
    rw [lowTime, e1, ← mul_assoc, mul_one_div, neg_div, div_self hδ, neg_one_mul]
  rw [e2, exp_neg, exp_log (div_pos p q), inv_div, mul_div_cancel₀ _ p.ne']

theorem continuousOn_sag (h : kr ≠ kd) (s : Set ℝ) : ContinuousOn (sag kd kr L₀ D₀) s :=
  fun t _ => (hasDerivAt_sag h t).continuousAt.continuousWithinAt

/-- **Law (the oxygen sag), one lowest point.** The two constants are above zero and not equal.
There is waste at the start, and the lack at the start is not below zero. When the air gives less at
the start than the waste takes, $k_r D_0 < k_d L_0$, the lack grows until the time $t_{low}$ of the
book and shrinks after it. This time is later than the start. -/
@[book "law:bod-sag"]
theorem one_lowest_point (hd : 0 < kd) (hr : 0 < kr) (h : kr ≠ kd) (hL : 0 < L₀) (hD : 0 ≤ D₀)
    (hs : kr * D₀ < kd * L₀) :
    0 < lowTime kd kr L₀ D₀ ∧
      StrictMonoOn (sag kd kr L₀ D₀) (Icc 0 (lowTime kd kr L₀ D₀)) ∧
      StrictAntiOn (sag kd kr L₀ D₀) (Ici (lowTime kd kr L₀ D₀)) := by
  have hδ : kr - kd ≠ 0 := sub_ne_zero.mpr h
  have hc : 0 < kd * L₀ - D₀ * (kr - kd) := by nlinarith [mul_nonneg hd.le hD]
  have p : 0 < kr * (kd * L₀ - D₀ * (kr - kd)) := mul_pos hr hc
  set tl := lowTime kd kr L₀ D₀ with htl
  have key (t : ℝ) : sagSpeed kd kr L₀ D₀ t = exp (-kd * t) *
      (kr * (kd * L₀ - D₀ * (kr - kd))) *
        ((exp (-(kr - kd) * t) - exp (-(kr - kd) * tl)) / (kr - kd)) := by
    rw [← mul_div_assoc, eq_div_iff hδ, sagSpeed_eq h, ← exp_lowTime hd hr h hL hc]
    ring
  have up (t : ℝ) (ht : t < tl) : 0 < sagSpeed kd kr L₀ D₀ t := by
    rw [key]
    exact mul_pos (mul_pos (exp_pos _) p) (exp_gap_pos hδ ht)
  have down (t : ℝ) (ht : tl < t) : sagSpeed kd kr L₀ D₀ t < 0 := by
    rw [key]
    refine mul_neg_of_pos_of_neg (mul_pos (exp_pos _) p) ?_
    have := exp_gap_pos hδ ht
    rw [← neg_sub, neg_div]
    exact neg_neg_of_pos this
  have h0 : sagSpeed kd kr L₀ D₀ 0 = kd * L₀ - kr * D₀ := by simp [sagSpeed, sag]
  refine ⟨?_, ?_, ?_⟩
  · by_contra n
    rcases (not_lt.mp n).lt_or_eq with n | n
    · linarith [down 0 n]
    · have := key 0
      rw [h0, n, sub_self, zero_div, mul_zero] at this
      linarith
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_sag h _) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sag h t).deriv]
    exact up t ht.2
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuousOn_sag h _) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_sag h t).deriv]
    exact down t ht

/-- **Law (the oxygen sag), no lowest point after the start.** The constant $k_d$ is above zero, the
two constants are not equal, and there is waste at the start. When the air gives at the start at
least as much as the waste takes, $k_r D_0 ≥ k_d L_0$, the lack shrinks from the start on, so the
oxygen rises from the start on. -/
@[book "law:bod-sag"]
theorem no_lowest_point (hd : 0 < kd) (h : kr ≠ kd) (hL : 0 < L₀) (hs : kd * L₀ ≤ kr * D₀) :
    StrictAntiOn (sag kd kr L₀ D₀) (Ici 0) := by
  have hδ : kr - kd ≠ 0 := sub_ne_zero.mpr h
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuousOn_sag h _) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_sag h t).deriv]
  change sagSpeed kd kr L₀ D₀ t < 0
  have g := exp_gap_pos hδ (mem_Ioi.mp ht)
  rw [mul_zero, exp_zero] at g
  have key : sagSpeed kd kr L₀ D₀ t = exp (-kd * t) *
      ((kd * L₀ - kr * D₀) * exp (-(kr - kd) * t) -
        kd ^ 2 * L₀ * ((1 - exp (-(kr - kd) * t)) / (kr - kd))) := by
    have e := sagSpeed_eq (L₀ := L₀) (D₀ := D₀) h t
    have g' : (1 - exp (-(kr - kd) * t)) / (kr - kd) * (kr - kd) = 1 - exp (-(kr - kd) * t) :=
      div_mul_cancel₀ _ hδ
    refine mul_right_cancel₀ hδ (e.trans ?_)
    linear_combination exp (-kd * t) * (kd ^ 2 * L₀) * g'
  rw [key]
  refine mul_neg_of_pos_of_neg (exp_pos _) ?_
  have a : (kd * L₀ - kr * D₀) * exp (-(kr - kd) * t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
  have b : 0 < kd ^ 2 * L₀ * ((1 - exp (-(kr - kd) * t)) / (kr - kd)) :=
    mul_pos (by positivity) g
  linarith

end Chemistry3.E2
