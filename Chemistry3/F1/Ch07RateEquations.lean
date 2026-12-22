/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Chemistry3.Core

/-!
# F1 Chapter 7: Rate Equations

This module states and proves the Lean boxes of Chapter 7 of the volume F1.

* First order: the rule `c' = -k c` and a start have one curve, `c₀ exp(-k t)`, and no other.
* Second order: the same for `c' = -k c²` and the curve `c₀ / (1 + k c₀ t)`.
* A steady supply and a loss, `y' = a - b y`: the distance from the resting value `a / b` dies away
  as in first order. A reaction that also runs back and a stirred tank with a flow are two cases.
* Two steps in a row, A → B → C: the curve of B, and the time when there is most of B, for two
  different constants and for two equal ones. The rate at which C forms stays the same when the two
  constants change places.

A rule for the slope holds from the start on. At the start itself the slope looks only at later
times. The rule is the assumption in each statement, with constants that do not change. Lean checks
what follows from the rule. It does not check that a reaction obeys it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Filter Real Set Topology

variable {a b c₀ k k₁ k₂ t : ℝ} {y z A B : ℝ → ℝ}

/-! ### Two tools -/

/-- A quantity whose slope is zero at all times from the start on keeps its first value. -/
theorem eq_start_of_slope_zero {q : ℝ → ℝ}
    (h : ∀ s, 0 ≤ s → HasDerivWithinAt q 0 (Ici 0) s) (ht : 0 ≤ t) : q t = q 0 :=
  constant_of_has_deriv_right_zero
    (fun s hs => (h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (h s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

/-- Two quantities with the same slope at all times and the same start are equal. -/
theorem eq_of_slope_eq {f g f' : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici 0) s)
    (hg : ∀ s, 0 ≤ s → HasDerivWithinAt g (f' s) (Ici 0) s) (h0 : f 0 = g 0) (ht : 0 ≤ t) :
    f t = g t := by
  have h : f t - g t = f 0 - g 0 :=
    eq_start_of_slope_zero (q := fun s => f s - g s)
      (fun s hs => ((hf s hs).sub (hg s hs)).congr_deriv (sub_self _)) ht
  linarith

/-- The slope of `exp (b t)` is `b exp (b t)`. -/
theorem hasDerivAt_exp_mul (b t : ℝ) :
    HasDerivAt (fun s => exp (b * s)) (b * exp (b * t)) t :=
  ((hasDerivAt_id t).const_mul b).exp.congr_deriv (by simp only [id]; ring)

/-! ### First order -/

/-- The rule of the first order: from the start on, the slope of `y` is `-k y`. -/
def FirstOrder (k : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt y (-(k * y t)) (Ici 0) t

/-- The quantity `y exp (k t)` keeps its first value, when `y` obeys the rule of the first order. -/
theorem FirstOrder.mul_exp (h : FirstOrder k y) (ht : 0 ≤ t) : y t * exp (k * t) = y 0 := by
  have hq : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => y s * exp (k * s)) 0 (Ici 0) s :=
    fun s hs => ((h s hs).mul (hasDerivAt_exp_mul k s).hasDerivWithinAt).congr_deriv (by ring)
  have e : y t * exp (k * t) = y 0 * exp (k * 0) := eq_start_of_slope_zero hq ht
  rw [e, mul_zero, exp_zero, mul_one]

/-- **Derivation (first order).** The slope of $c$ is $-k\,c$ at each time from the start on, and
the start is $c_0$. This holds when, and only when, $c = c_0\,e^{-kt}$ at each of these times. -/
@[book "der:req-first"]
theorem firstOrder_iff :
    (FirstOrder k y ∧ y 0 = c₀) ↔ ∀ t, 0 ≤ t → y t = c₀ * exp (-k * t) := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    have e : k * t + -k * t = 0 := by ring
    rw [← h0, ← h.mul_exp ht, mul_assoc, ← exp_add, e, exp_zero, mul_one]
  · intro h
    refine ⟨fun t ht => ?_, by simpa using h 0 le_rfl⟩
    refine HasDerivWithinAt.congr ?_ h (h t ht)
    rw [h t ht]
    exact ((hasDerivAt_exp_mul (-k) t).const_mul c₀).hasDerivWithinAt.congr_deriv (by ring)

/-- **Derivation (the logarithm of a first-order curve).** With a start $c_0 > 0$ the rule of the
first order gives $\ln(c/c_0) = -kt$. -/
@[book "der:req-first"]
theorem FirstOrder.log_eq (h : FirstOrder k y) (h0 : 0 < y 0) (ht : 0 ≤ t) :
    log (y t / y 0) = -k * t := by
  rw [firstOrder_iff.mp ⟨h, rfl⟩ t ht, mul_div_cancel_left₀ _ h0.ne', log_exp]

/-- **Derivation (there is no second curve).** Two quantities obey the rule $y' = -k\,y$ with the
same constant, and they have the same start. Then they are equal at each later time. -/
@[book "der:req-one-solution"]
theorem FirstOrder.unique (hy : FirstOrder k y) (hz : FirstOrder k z) (h0 : y 0 = z 0)
    (ht : 0 ≤ t) : y t = z t := by
  rw [firstOrder_iff.mp ⟨hy, h0⟩ t ht, firstOrder_iff.mp ⟨hz, rfl⟩ t ht]

/-! ### Second order -/

/-- The rule of the second order: from the start on, the slope of `y` is `-k y²`. -/
def SecondOrder (k : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt y (-(k * y t ^ 2)) (Ici 0) t

/-- Two courses of the second order with the same start are equal. The difference `y - z` has a
slope that is at most a constant times `|y - z|`, so it stays zero (Gronwall). -/
theorem SecondOrder.unique (hy : SecondOrder k y) (hz : SecondOrder k z) (h0 : y 0 = z 0)
    (ht : 0 ≤ t) : y t = z t := by
  have cy : ContinuousOn y (Icc 0 t) :=
    fun s hs => (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have cz : ContinuousOn z (Icc 0 t) :=
    fun s hs => (hz s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  let q : ℝ → ℝ := fun s => -(k * (y s + z s))
  have cq : ContinuousOn q (Icc 0 t) := (continuousOn_const.mul (cy.add cz)).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  refine sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => y s - z s) (f' := fun s => q s * (y s - z s)) (K := K)
    (cy.sub cz) (fun s hs => ?_) (sub_eq_zero.mpr h0) (fun s hs => ?_) t ⟨ht, le_rfl⟩)
  · refine (((hy s hs.1).sub (hz s hs.1)).mono (Ici_subset_Ici.mpr hs.1)).congr_deriv ?_
    change -(k * y s ^ 2) - -(k * z s ^ 2) = -(k * (y s + z s)) * (y s - z s)
    ring
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)

/-- The curve `c₀ / (1 + k c₀ t)` obeys the rule of the second order. -/
theorem secondOrder_solution (hk : 0 ≤ k) (hc : 0 ≤ c₀) :
    SecondOrder k fun t => c₀ / (1 + k * c₀ * t) := by
  intro t ht
  have hd : 1 + k * c₀ * t ≠ 0 := by positivity
  refine (((hasDerivAt_const t c₀).fun_div
    (((hasDerivAt_id t).const_mul (k * c₀)).const_add 1) hd).congr_deriv ?_).hasDerivWithinAt
  simp only [id, div_pow]
  ring

/-- **Derivation (second order).** The slope of $c$ is $-k\,c^2$ at each time from the start on, and
the start is $c_0$, with $k \ge 0$ and $c_0 \ge 0$. This holds when, and only when,
$c = c_0/(1 + k\,c_0\,t)$ at each of these times. -/
@[book "der:req-second"]
theorem secondOrder_iff (hk : 0 ≤ k) (hc : 0 ≤ c₀) :
    (SecondOrder k y ∧ y 0 = c₀) ↔ ∀ t, 0 ≤ t → y t = c₀ / (1 + k * c₀ * t) := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    exact h.unique (secondOrder_solution hk hc) (by simp [h0]) ht
  · intro h
    refine ⟨fun t ht => ?_, by simpa using h 0 le_rfl⟩
    refine HasDerivWithinAt.congr ?_ h (h t ht)
    rw [h t ht]
    exact secondOrder_solution hk hc t ht

/-- **Derivation (the straight line of the second order).** With $k \ge 0$ and a start $c_0 > 0$ the
rule of the second order gives $1/c - 1/c_0 = k\,t$. -/
@[book "der:req-second"]
theorem SecondOrder.inv_sub_inv (h : SecondOrder k y) (hk : 0 ≤ k) (h0 : 0 < y 0) (ht : 0 ≤ t) :
    1 / y t - 1 / y 0 = k * t := by
  rw [(secondOrder_iff hk h0.le).mp ⟨h, rfl⟩ t ht, one_div_div, ← sub_div, div_eq_iff h0.ne']
  ring

/-! ### Something comes and something goes -/

/-- A steady supply `a`, and a loss of the share `b` per unit of time: the slope of `y` is
`a - b y`. -/
def SteadySupply (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt y (a - b * y t) (Ici 0) t

/-- The curve for a steady supply, with the resting value `r`, where the supply `a` is equal to the
loss `b r`. -/
theorem steadySupply_iff_of_rest {r y₀ : ℝ} (hr : a = b * r) :
    (SteadySupply a b y ∧ y 0 = y₀) ↔ ∀ t, 0 ≤ t → y t = r + (y₀ - r) * exp (-b * t) := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    have hd : FirstOrder b fun s => y s - r := by
      intro s hs
      refine ((h s hs).sub_const r).congr_deriv ?_
      change a - b * y s = -(b * (y s - r))
      rw [hr]
      ring
    have e : y t - r = (y 0 - r) * exp (-b * t) := firstOrder_iff.mp ⟨hd, rfl⟩ t ht
    rw [← h0]
    linarith
  · intro h
    refine ⟨fun t ht => ?_, by simpa using h 0 le_rfl⟩
    refine HasDerivWithinAt.congr ?_ h (h t ht)
    rw [h t ht, hr]
    exact (((hasDerivAt_exp_mul (-b) t).const_mul (y₀ - r)).const_add
      r).hasDerivWithinAt.congr_deriv (by ring)

/-- After a long time a quantity with a steady supply is as near to its resting value as you
like. -/
theorem SteadySupply.tendsto_of_rest {r : ℝ} (h : SteadySupply a b y) (hb : 0 < b)
    (hr : a = b * r) : Tendsto y atTop (𝓝 r) := by
  have h1 : Tendsto (fun s : ℝ => -b * s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb)
  have h2 : Tendsto (fun s => r + (y 0 - r) * exp (-b * s)) atTop (𝓝 (r + (y 0 - r) * 0)) :=
    ((tendsto_exp_atBot.comp h1).const_mul (y 0 - r)).const_add r
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact ((steadySupply_iff_of_rest hr).mp ⟨h, rfl⟩ s hs).symm

/-- **Derivation (something comes and something goes).** The slope of $y$ is $a - b\,y$ with
$b \ne 0$, and the start is $y_0$. This holds when, and only when,
$y = y_\infty + (y_0 - y_\infty)\,e^{-bt}$ with $y_\infty = a/b$. -/
@[book "der:req-distance"]
theorem steadySupply_iff {y₀ : ℝ} (hb : b ≠ 0) :
    (SteadySupply a b y ∧ y 0 = y₀) ↔
      ∀ t, 0 ≤ t → y t = a / b + (y₀ - a / b) * exp (-b * t) :=
  steadySupply_iff_of_rest (mul_div_cancel₀ a hb).symm

/-- **Derivation (where it rests).** When the slope of $y$ is $a - b\,y$ with $b > 0$, then $y$
comes as near to $a/b$ as you like, from each start. -/
@[book "der:req-distance"]
theorem SteadySupply.tendsto (h : SteadySupply a b y) (hb : 0 < b) :
    Tendsto y atTop (𝓝 (a / b)) :=
  h.tendsto_of_rest hb (mul_div_cancel₀ a hb.ne').symm

/-! ### A to B and back -/

/-- A turns into B with the constant `kf`, and B turns back into A with the constant `kr`. -/
structure ThereAndBack (kf kr : ℝ) (A B : ℝ → ℝ) : Prop where
  /-- The slope of A. -/
  slope_A : ∀ t, 0 ≤ t → HasDerivWithinAt A (kr * B t - kf * A t) (Ici 0) t
  /-- The slope of B. -/
  slope_B : ∀ t, 0 ≤ t → HasDerivWithinAt B (kf * A t - kr * B t) (Ici 0) t

variable {kf kr : ℝ}

/-- The sum of A and B does not change. -/
theorem ThereAndBack.sum_eq (h : ThereAndBack kf kr A B) (ht : 0 ≤ t) :
    A t + B t = A 0 + B 0 :=
  eq_start_of_slope_zero (q := fun s => A s + B s)
    (fun s hs => ((h.slope_A s hs).add (h.slope_B s hs)).congr_deriv (by ring)) ht

/-- B has a steady supply `kf c₀` and loses the share `kf + kr`. -/
theorem ThereAndBack.steadySupply (h : ThereAndBack kf kr A B) (h0 : A 0 + B 0 = c₀) :
    SteadySupply (kf * c₀) (kf + kr) B := by
  intro s hs
  have e : A s + B s = c₀ := (h.sum_eq hs).trans h0
  exact (h.slope_B s hs).congr_deriv (by linear_combination kf * e)

/-- **Derivation (A to B and back).** A turns into B with the constant $k_f$ and B turns back with
the constant $k_r$, with $k_f + k_r > 0$, and at the start A and B together are $c_0$. Then the
distance of B from the resting value $k_f\,c_0/(k_f + k_r)$ dies away with the constant $k_f + k_r$,
and B comes as near to this value as you like. -/
@[book "der:req-return"]
theorem ThereAndBack.curve (h : ThereAndBack kf kr A B) (hk : 0 < kf + kr)
    (h0 : A 0 + B 0 = c₀) :
    (∀ t, 0 ≤ t → B t = kf / (kf + kr) * c₀ +
        (B 0 - kf / (kf + kr) * c₀) * exp (-(kf + kr) * t)) ∧
      Tendsto B atTop (𝓝 (kf / (kf + kr) * c₀)) := by
  have hr : kf * c₀ = (kf + kr) * (kf / (kf + kr) * c₀) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hk.ne']
  have hs := h.steadySupply h0
  exact ⟨(steadySupply_iff_of_rest hr).mp ⟨hs, rfl⟩, hs.tendsto_of_rest hk hr⟩

/-! ### A stirred tank with a flow -/

/-- **Derivation (in, out and used).** A tank of the volume $V$ gets the flow $\dot V$ (here `F`)
with the concentration $c_{in}$ and loses the same flow with the concentration $c$ of the tank. In
the tank a reaction of the first order uses up A. The slope of the amount $V c$ is
$\dot V c_{in} - \dot V c - k c V$. Then, with $\tau = V/\dot V$, the distance of $c$ from the
resting value $c_{in}/(1 + k\tau)$ dies away with the constant $1/\tau + k$, and $c$ comes as near
to this value as you like. -/
@[book "der:req-tank"]
theorem tank_curve {V F τ cIn : ℝ} {c : ℝ → ℝ} (hV : 0 < V) (hF : 0 < F) (hk : 0 ≤ k)
    (hτ : τ = V / F)
    (h : ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s => V * c s) (F * cIn - F * c t - k * c t * V) (Ici 0) t) :
    (∀ t, 0 ≤ t → c t = cIn / (1 + k * τ) +
        (c 0 - cIn / (1 + k * τ)) * exp (-(1 / τ + k) * t)) ∧
      Tendsto c atTop (𝓝 (cIn / (1 + k * τ))) := by
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact div_pos hV hF
  have hd : 1 + k * τ ≠ 0 := by positivity
  have hVV : V⁻¹ * V = 1 := inv_mul_cancel₀ hV.ne'
  have hs : SteadySupply (cIn / τ) (1 / τ + k) c := by
    intro s hs
    refine (((h s hs).const_mul V⁻¹).congr_deriv ?_).congr
      (fun x _ => (inv_mul_cancel_left₀ hV.ne' (c x)).symm)
      (inv_mul_cancel_left₀ hV.ne' (c s)).symm
    rw [hτ, one_div_div, div_div_eq_mul_div]
    linear_combination (-(k * c s)) * hVV
  have hr : cIn / τ = (1 / τ + k) * (cIn / (1 + k * τ)) := by
    have e : 1 / τ + k = (1 + k * τ) / τ := by
      rw [add_div, mul_div_cancel_right₀ _ hτ0.ne']
    rw [e, div_mul_div_comm, mul_comm τ, mul_div_mul_left _ _ hd]
  exact ⟨(steadySupply_iff_of_rest hr).mp ⟨hs, rfl⟩, hs.tendsto_of_rest (by positivity) hr⟩

/-! ### Two steps in a row -/

/-- Two steps of the first order in a row, A → B → C, with no B at the start. -/
structure TwoInARow (k₁ k₂ : ℝ) (A B : ℝ → ℝ) : Prop where
  /-- A runs down by the rule of the first order. -/
  first : FirstOrder k₁ A
  /-- B comes from A, and it goes on to C. -/
  slope_B : ∀ t, 0 ≤ t → HasDerivWithinAt B (k₁ * A t - k₂ * B t) (Ici 0) t
  /-- At the start there is no B. -/
  start_B : B 0 = 0

/-- The slope of `u = B exp (k₂ t)` has only the time in it. -/
theorem TwoInARow.slope_u (h : TwoInARow k₁ k₂ A B) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => B s * exp (k₂ * s)) (k₁ * A 0 * exp ((k₂ - k₁) * t)) (Ici 0) t := by
  refine ((h.slope_B t ht).mul (hasDerivAt_exp_mul k₂ t).hasDerivWithinAt).congr_deriv ?_
  have e : exp ((k₂ - k₁) * t) = exp (-k₁ * t) * exp (k₂ * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [firstOrder_iff.mp ⟨h.first, rfl⟩ t ht, e]
  ring

/-- **Derivation (the curve of the middle substance).** A turns into B with the constant $k_1$, and
B goes on to C with the constant $k_2 \ne k_1$. At the start there is no B. Then
$[B] = [A]_0\,\frac{k_1}{k_2 - k_1}(e^{-k_1t} - e^{-k_2t})$ at each time from the start on. -/
@[book "der:req-chain"]
theorem TwoInARow.curve (h : TwoInARow k₁ k₂ A B) (hk : k₁ ≠ k₂) (ht : 0 ≤ t) :
    B t = A 0 * (k₁ / (k₂ - k₁)) * (exp (-k₁ * t) - exp (-k₂ * t)) := by
  have hK : k₁ / (k₂ - k₁) * (k₂ - k₁) = k₁ := div_mul_cancel₀ _ (sub_ne_zero.mpr hk.symm)
  have hu : B t * exp (k₂ * t) = k₁ / (k₂ - k₁) * A 0 * (exp ((k₂ - k₁) * t) - 1) := by
    refine eq_of_slope_eq (f := fun s => B s * exp (k₂ * s))
      (g := fun s => k₁ / (k₂ - k₁) * A 0 * (exp ((k₂ - k₁) * s) - 1))
      (f' := fun s => k₁ * A 0 * exp ((k₂ - k₁) * s)) (fun s hs => h.slope_u hs)
      (fun s _ => ?_) (by simp [h.start_B]) ht
    refine (((hasDerivAt_exp_mul (k₂ - k₁) s).sub_const 1).const_mul
      (k₁ / (k₂ - k₁) * A 0)).hasDerivWithinAt.congr_deriv ?_
    linear_combination (A 0 * exp ((k₂ - k₁) * s)) * hK
  have e1 : exp (k₂ * t) * exp (-k₂ * t) = 1 := by
    rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
  have e2 : exp ((k₂ - k₁) * t) * exp (-k₂ * t) = exp (-k₁ * t) := by
    rw [← exp_add]
    congr 1
    ring
  calc B t = B t * exp (k₂ * t) * exp (-k₂ * t) := by rw [mul_assoc, e1, mul_one]
    _ = A 0 * (k₁ / (k₂ - k₁)) * (exp (-k₁ * t) - exp (-k₂ * t)) := by
      rw [hu]
      linear_combination (k₁ / (k₂ - k₁) * A 0) * e2

/-- The exponential curve bends up, so its chord from 0 lies above it. -/
theorem mul_exp_sub_one_lt {p q s : ℝ} (hp : 0 < p) (hpq : p < q) (hs : s ≠ 0) :
    q * (exp (-p * s) - 1) < p * (exp (-q * s) - 1) := by
  have hq : 0 < q := hp.trans hpq
  have h := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-q * s))
    (mul_ne_zero (neg_ne_zero.mpr hq.ne') hs).symm
    (sub_pos.mpr ((div_lt_one hq).mpr hpq)) (div_pos hp hq) (sub_add_cancel 1 (p / q))
  have e : p / q * (-q * s) = -p * s := by
    rw [neg_mul, mul_neg, ← mul_assoc, div_mul_cancel₀ _ hq.ne', neg_mul]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one,
    e] at h
  have hqp : q * (p / q) = p := mul_div_cancel₀ _ hq.ne'
  have h' := mul_lt_mul_of_pos_left h hq
  have e' : q * (1 - p / q + p / q * exp (-q * s)) = q - p + p * exp (-q * s) := by
    linear_combination (exp (-q * s) - 1) * hqp
  rw [e'] at h'
  linarith

/-- **Derivation (when is there most of B?).** Both constants are positive and different, and at the
start there is some A and no B. Then there is most of B at the time
$t_{max} = \ln(k_2/k_1)/(k_2 - k_1)$. This time is after the start, and at each other time there is
less of B. -/
@[book "der:req-tmax"]
theorem TwoInARow.top (h : TwoInARow k₁ k₂ A B) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk : k₁ ≠ k₂)
    (hA : 0 < A 0) :
    0 < log (k₂ / k₁) / (k₂ - k₁) ∧
      ∀ t, 0 ≤ t → t ≠ log (k₂ / k₁) / (k₂ - k₁) →
        B t < B (log (k₂ / k₁) / (k₂ - k₁)) := by
  have hT : 0 < log (k₂ / k₁) / (k₂ - k₁) := by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact div_pos (log_pos ((one_lt_div hk₁).mpr hlt)) (sub_pos.mpr hlt)
    · exact div_pos_of_neg_of_neg (log_neg (div_pos hk₂ hk₁) ((div_lt_one hk₁).mpr hgt))
        (sub_neg.mpr hgt)
  refine ⟨hT, fun t ht hne => ?_⟩
  have hprod : (k₂ - k₁) * (log (k₂ / k₁) / (k₂ - k₁)) = log (k₂ / k₁) :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr hk.symm)
  generalize log (k₂ / k₁) / (k₂ - k₁) = T at hT hne hprod ⊢
  have split (κ : ℝ) : exp (-κ * t) = exp (-κ * T) * exp (-κ * (t - T)) := by
    rw [← exp_add]
    congr 1
    ring
  -- At the top the two terms of the slope are equal.
  have hPQ : k₁ * exp (-k₁ * T) = k₂ * exp (-k₂ * T) := by
    have e : exp (-k₁ * T) = k₂ / k₁ * exp (-k₂ * T) := by
      rw [← exp_log (div_pos hk₂ hk₁), ← hprod, ← exp_add]
      congr 1
      ring
    rw [e, ← mul_assoc, mul_div_cancel₀ _ hk₁.ne']
  have hs : t - T ≠ 0 := sub_ne_zero.mpr hne
  have hW :
      (k₂ * (exp (-k₁ * (t - T)) - 1) - k₁ * (exp (-k₂ * (t - T)) - 1)) / (k₂ - k₁) < 0 := by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact div_neg_of_neg_of_pos (sub_neg.mpr (mul_exp_sub_one_lt hk₁ hlt hs)) (sub_pos.mpr hlt)
    · exact div_neg_of_pos_of_neg (sub_pos.mpr (mul_exp_sub_one_lt hk₂ hgt hs)) (sub_neg.mpr hgt)
  have hpos : 0 < A 0 * k₁ * exp (-k₁ * T) := by positivity
  have hneg := mul_neg_of_pos_of_neg hpos hW
  have key : k₂ * (B t - B T) = A 0 * k₁ * exp (-k₁ * T) *
      ((k₂ * (exp (-k₁ * (t - T)) - 1) - k₁ * (exp (-k₂ * (t - T)) - 1)) / (k₂ - k₁)) := by
    rw [h.curve hk ht, h.curve hk hT.le, split k₁, split k₂]
    linear_combination (A 0 * k₁ / (k₂ - k₁) * (exp (-k₂ * (t - T)) - 1)) * hPQ
  rw [← key] at hneg
  by_contra hcon
  have := mul_nonneg hk₂.le (sub_nonneg.mpr (not_lt.mp hcon))
  linarith

/-! ### Two equal constants -/

/-- **Derivation (two equal constants).** When both steps have the same constant $k$, the curve of
the middle substance is $[B] = [A]_0\,k\,t\,e^{-kt}$. -/
@[book "der:req-equal"]
theorem TwoInARow.curve_equal (h : TwoInARow k k A B) (ht : 0 ≤ t) :
    B t = A 0 * (k * t) * exp (-k * t) := by
  have hu : B t * exp (k * t) = k * A 0 * t := by
    refine eq_of_slope_eq (f := fun s => B s * exp (k * s)) (g := fun s => k * A 0 * s)
      (f' := fun _ => k * A 0) (fun s hs => (h.slope_u hs).congr_deriv ?_)
      (fun s _ => ?_) (by simp [h.start_B]) ht
    · rw [sub_self, zero_mul, exp_zero, mul_one]
    · exact ((hasDerivAt_id s).const_mul (k * A 0)).hasDerivWithinAt.congr_deriv (mul_one _)
  have e1 : exp (k * t) * exp (-k * t) = 1 := by
    rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
  calc B t = B t * exp (k * t) * exp (-k * t) := by rw [mul_assoc, e1, mul_one]
    _ = A 0 * (k * t) * exp (-k * t) := by
      rw [hu]
      ring

/-- **Derivation (the top for two equal constants).** With the same constant $k > 0$ in both steps,
and some A but no B at the start, there is most of B at the time $1/k$. There $[B]$ is $[A]_0/e$,
and at each other time it is less. -/
@[book "der:req-equal"]
theorem TwoInARow.top_equal (h : TwoInARow k k A B) (hk : 0 < k) (hA : 0 < A 0) :
    B (1 / k) = A 0 / exp 1 ∧ ∀ t, 0 ≤ t → t ≠ 1 / k → B t < A 0 / exp 1 := by
  constructor
  · rw [h.curve_equal (by positivity), neg_mul, mul_one_div_cancel hk.ne', mul_one, exp_neg,
      div_eq_mul_inv]
  · intro t ht hne
    have hne' : k * t - 1 ≠ 0 := by
      intro e
      exact hne (by rw [eq_div_iff hk.ne']; linarith)
    have h1 : k * t < exp (k * t - 1) := by linarith [add_one_lt_exp hne']
    have h2 := mul_lt_mul_of_pos_right h1 (exp_pos (-k * t))
    have e : k * t - 1 + -k * t = -1 := by ring
    rw [← exp_add, e] at h2
    rw [h.curve_equal ht, mul_assoc, div_eq_mul_inv, ← exp_neg]
    exact mul_lt_mul_of_pos_left h2 hA

/-! ### The curve that forgets the order -/

/-- **Derivation (the exchange of the two constants).** Two chains start with the same amount of A
and no B. The first has the constants $k_1$ and $k_2$, and the second has them exchanged. The rate
at which B goes on to C is the constant of the second step times $[B]$. It is the same in both
chains at each time from the start on. So this curve cannot tell which constant comes first. The
statement holds for two equal constants too. -/
@[book "der:req-swap"]
theorem TwoInARow.signal_swap {A' B' : ℝ → ℝ} (h : TwoInARow k₁ k₂ A B)
    (h' : TwoInARow k₂ k₁ A' B') (h0 : A 0 = A' 0) (ht : 0 ≤ t) : k₂ * B t = k₁ * B' t := by
  rcases eq_or_ne k₁ k₂ with rfl | hk
  · rw [h.curve_equal ht, h'.curve_equal ht, h0]
  · rw [h.curve hk ht, h'.curve hk.symm ht, h0, ← neg_sub k₂ k₁, div_neg]
    ring

end Chemistry3.F1
