/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Chemistry3.Core

/-!
# B1 Chapter 8: Michaelis-Menten Kinetics

The share of the full pockets, first without the products and then with them, and the formula for a
whole run. That the pockets are in a steady state, and that a product sits in the pocket with the
strength `a`, is chemistry. It is the input here.
-/

namespace Chemistry3.B1

open Real Set

/-- **Derivation (the law of Michaelis and Menten).** Substrate fills the empty pockets with the
constant `k₁`. It leaves the full ones with `k₂`, backwards, and with `kc`, as product. Filling and
emptying are equal when, and only when, the share `f` of the full pockets is $s/(K + s)$ with
$K = (k_2 + k_c)/k_1$. Here `k₁` and `kc` are above zero, and `k₂` and `s` are not below zero. -/
@[book "der:mmk-law"]
theorem full_share_iff {k₁ k₂ kc s f : ℝ} (h1 : 0 < k₁) (h2 : 0 ≤ k₂) (hc : 0 < kc) (hs : 0 ≤ s) :
    k₁ * s * (1 - f) = (k₂ + kc) * f ↔ f = s / ((k₂ + kc) / k₁ + s) := by
  have hK : 0 < (k₂ + kc) / k₁ := div_pos (by linarith) h1
  have e : k₁ * ((k₂ + kc) / k₁) = k₂ + kc := mul_div_cancel₀ _ h1.ne'
  rw [eq_div_iff (by linarith)]
  constructor
  · intro h
    refine mul_left_cancel₀ h1.ne' ?_
    linear_combination f * e - h
  · intro h
    linear_combination f * e - k₁ * h

/-- **Derivation (the law with a brake).** A pocket is empty, full of substrate, or taken by a
product. For the empty share `e` the other two shares are $es/K$ and $eap$. The three shares add up
to one when, and only when, the share with substrate is $s/(s + K(1 + ap))$. Here `K` is above zero,
and `s`, `a` and `p` are not below zero. -/
@[book "der:mmk-with-products"]
theorem braked_share_iff {K s a p f : ℝ} (hK : 0 < K) (hs : 0 ≤ s) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    (∃ e : ℝ, e + e * s / K + e * a * p = 1 ∧ f = e * s / K) ↔ f = s / (s + K * (1 + a * p)) := by
  have hap : 0 ≤ a * p := mul_nonneg ha hp
  have hD : 0 < s + K * (1 + a * p) := by positivity
  have k : K * K⁻¹ = 1 := mul_inv_cancel₀ hK.ne'
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [eq_div_iff hD.ne']
    simp only [div_eq_mul_inv] at he ⊢
    linear_combination s * he + e * s * (1 + a * p) * k
  · rintro rfl
    refine ⟨K / (s + K * (1 + a * p)), ?_, ?_⟩
    · have d : (s + K * (1 + a * p)) * (s + K * (1 + a * p))⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
      simp only [div_eq_mul_inv]
      linear_combination d + s * (s + K * (1 + a * p))⁻¹ * k
    · simp only [div_eq_mul_inv]
      linear_combination (-(s * (s + K * (1 + a * p))⁻¹)) * k

/-- A run: `P` is the product at each time from the start on, with none at the start. Substrate is
never used up, and the rate is the law with the brake of the products. -/
def BrakedRun (r K a s₀ : ℝ) (P : ℝ → ℝ) : Prop :=
  P 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ P t ∧ P t < s₀) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt P (r * ((s₀ - P t) / (s₀ - P t + K * (1 + a * P t)))) (Ici 0) t

/-- The right side of the formula for a whole run, as a function of the amount of product. -/
noncomputable def runClock (K a s₀ p : ℝ) : ℝ :=
  p * (1 - K * a) + K * (1 + a * s₀) * log (s₀ / (s₀ - p))

variable {r K a s₀ : ℝ} {P : ℝ → ℝ}

/-- **Derivation (the formula for a whole run).** The rate follows the law with the brake of the
products, there is no product at the start, and substrate is always left. `K` is above zero, and `a`
is not below zero. Then the formula holds at each time $t ≥ 0$. -/
@[book "der:mmk-integrated"]
theorem BrakedRun.formula (hK : 0 < K) (ha : 0 ≤ a) (h : BrakedRun r K a s₀ P) (t : ℝ)
    (ht : 0 ≤ t) : r * t = P t * (1 - K * a) + K * (1 + a * s₀) * log (s₀ / (s₀ - P t)) := by
  obtain ⟨h0, hP, hd⟩ := h
  have hs : 0 < s₀ := by have := hP 0 le_rfl; linarith
  have hD : ∀ x, 0 ≤ x → HasDerivWithinAt
      (fun x => P x * (1 - K * a) - K * (1 + a * s₀) * log (s₀ - P x) - r * x) 0 (Ici 0) x := by
    intro x hx
    obtain ⟨p1, p2⟩ := hP x hx
    have q : 0 < s₀ - P x := by linarith
    have q2 : 0 < s₀ - P x + K * (1 + a * P x) := by positivity
    have e1 := (hd x hx).mul_const (1 - K * a)
    have e2 := (((hd x hx).const_sub s₀).log q.ne').const_mul (K * (1 + a * s₀))
    refine ((e1.sub e2).sub ((hasDerivWithinAt_id x (Ici 0)).const_mul r)).congr_deriv ?_
    have q' := q.ne'
    have q2' := q2.ne'
    field_simp
    ring
  have c := constant_of_has_deriv_right_zero
    (fun x hx => ((hD x hx.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun x hx => (hD x hx.1).mono (Ici_subset_Ici.mpr hx.1)) t (right_mem_Icc.mpr ht)
  simp only [h0] at c
  rw [log_div hs.ne' (by linarith [(hP t ht).2])]
  rw [sub_zero] at c
  linear_combination -c

/-- **Derivation (the formula for a whole run), it fixes the product.** The right side of the
formula grows strictly with the amount of product between zero and $[S]_0$. So at each time at most
one amount of product obeys the formula. `K` and $[S]_0$ are above zero, and `a` is not below
zero. -/
@[book "der:mmk-integrated"]
theorem runClock_strictMono (hK : 0 < K) (ha : 0 ≤ a) (hs : 0 < s₀) :
    StrictMonoOn (runClock K a s₀) (Ico 0 s₀) := by
  intro p hp q hq hpq
  have p1 : 0 < s₀ - p := by linarith [hp.2]
  have q1 : 0 < s₀ - q := by linarith [hq.2]
  -- the logarithm grows at least as fast as its straight line
  have h1 : (q - p) / s₀ ≤ log (s₀ / (s₀ - q)) - log (s₀ / (s₀ - p)) := by
    rw [log_div hs.ne' q1.ne', log_div hs.ne' p1.ne']
    have h2 := log_le_sub_one_of_pos (div_pos q1 p1)
    rw [log_div q1.ne' p1.ne'] at h2
    have h3 : (s₀ - q) / (s₀ - p) - 1 = -((q - p) / (s₀ - p)) := by
      field_simp
      ring
    have h4 : (q - p) / s₀ ≤ (q - p) / (s₀ - p) :=
      div_le_div_of_nonneg_left (by linarith) p1 (by linarith [hp.1])
    linarith
  have h5 : 0 < K * (1 + a * s₀) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h1 h5.le
  have h7 : K * (1 + a * s₀) * ((q - p) / s₀) = K * (q - p) / s₀ + K * a * (q - p) := by
    field_simp
  have h8 : 0 < K * (q - p) / s₀ := div_pos (mul_pos hK (by linarith)) hs
  unfold runClock
  linarith

/-- **Derivation (why the empty pockets cancel).** Two substrates `a` and `b` compete for the same
pockets, and `e` is the amount of the empty ones. The balance of each substrate says that its full
pockets are $ea/K_A$ and $eb/K_B$. Then the quotient of the two rates does not depend on `e`. The
empty pockets, both constants $K$, the second constant $k_B$ and `b` are not zero. -/
@[book "der:mmk-two-substrates"]
theorem two_substrates {kA kB KA KB a b e : ℝ} (hKA : KA ≠ 0) (hKB : KB ≠ 0) (hkB : kB ≠ 0)
    (hb : b ≠ 0) (he : e ≠ 0) :
    kA * (e * a / KA) / (kB * (e * b / KB)) = kA / KA / (kB / KB) * (a / b) := by
  field_simp

/-- **Theorem (the law of Michaelis and Menten).** `f` is the share of the full pockets, `e₀` all
the enzyme, and each full enzyme acts `kc` times in a second, so the rate is $r = k_c e_0 f$. In the
steady state the pockets are filled as fast as they are emptied. The constants of filling and of the
reaction are above zero, and the constant of letting go and the substrate are not below zero. Then
the rate is $r_{max}\,s/(K_M + s)$ with $r_{max} = k_c e_0$ and $K_M = (k_2 + k_c)/k_1$. The steady
state goes in as it is. -/
@[book "thm:mmk-law"]
theorem rate_law {k₁ k₂ kc e₀ s f r : ℝ} (h1 : 0 < k₁) (h2 : 0 ≤ k₂) (hc : 0 < kc) (hs : 0 ≤ s)
    (steady : k₁ * s * (1 - f) = (k₂ + kc) * f) (hr : r = kc * e₀ * f) :
    r = kc * e₀ * (s / ((k₂ + kc) / k₁ + s)) := by
  rw [hr, (full_share_iff h1 h2 hc hs).mp steady]

end Chemistry3.B1
