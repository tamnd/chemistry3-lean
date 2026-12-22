/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F1 Chapter 5: Areas

This module states and proves the Lean boxes of Chapter 5 of the volume F1.

* The area under a rising curve lies between the low sum and the high sum of its strips.
* The work of an ideal gas at one temperature.
* The error of the sum of trapezoids for a parabola, and the rule of Simpson for a cubic curve.
* The area under a bell.
* The mean life of something that decays at a fixed rate.

The integral is the integral of Mathlib. That a slope and an area undo each other is in Mathlib, and
this module uses it. That a gas is ideal, or that a peak is a bell, is an assumption.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Finset MeasureTheory Real Set

/-! ### Strips -/

/-- The low sum of a rising curve: `n` strips of the width `d` from `a` on, each as high as the
curve at its left end. -/
def lowSum (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, d * f (a + d * i)

/-- The high sum of a rising curve: each strip is as high as the curve at its right end. -/
def highSum (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, d * f (a + d * (i + 1 : ℕ))

/-- The gap between the two sums, for any curve. -/
@[book "der:are-bounds"]
theorem highSum_sub_lowSum (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) :
    highSum f a d n - lowSum f a d n = d * (f (a + d * n) - f a) := by
  rw [highSum, lowSum, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i : ℕ => d * f (a + d * i)) n]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  ring

/-- **Derivation (the area lies between the two sums).** A curve $f$ rises from $a$ to $b$, and $n$
strips of the same width cut the way. Then the area is not smaller than the low sum and not larger
than the high sum, and these two differ by $\Delta x\,(f(b) - f(a))$. -/
@[book "der:are-bounds"]
theorem area_between_sums {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hn : 0 < n) (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    lowSum f a ((b - a) / n) n ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ highSum f a ((b - a) / n) n ∧
      highSum f a ((b - a) / n) n - lowSum f a ((b - a) / n) n = (b - a) / n * (f b - f a) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn'.le
  have hend : a + (b - a) / n * n = b := by
    field_simp
    ring
  generalize (b - a) / (n : ℝ) = d at hd hend ⊢
  have hg : MonotoneOn (fun x => f (a + d * x)) (Icc (0 : ℝ) (0 + n)) := by
    have mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (0 + n)) : a + d * x ∈ Icc a b := by
      have h1 : 0 ≤ d * x := mul_nonneg hd hx.1
      have h2 : d * x ≤ d * n := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hd
      exact ⟨by linarith, by linarith⟩
    intro x hx y hy hxy
    exact hf (mem hx) (mem hy) (by linarith [mul_le_mul_of_nonneg_left hxy hd])
  have hI : d * ∫ x in (0 : ℝ)..(0 + n), f (a + d * x) = ∫ x in a..b, f x := by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 0 + n) f d a
    rw [smul_eq_mul, mul_zero, add_zero, zero_add, hend] at h
    rw [zero_add]
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hg.sum_le_integral hd
    rw [hI, Finset.mul_sum] at h
    simpa only [lowSum, zero_add] using h
  · have h := mul_le_mul_of_nonneg_left hg.integral_le_sum hd
    rw [hI, Finset.mul_sum] at h
    simpa only [highSum, zero_add] using h
  · rw [highSum_sub_lowSum, hend]

/-! ### The work of a gas -/

/-- **Derivation (the work of a gas at one temperature).** The gas is ideal and stays at one
temperature, so $pV = nRT$ at each volume on the way, and the pressure outside is the pressure of
the gas. Then the work that goes into the gas is $-\int p\,\mathrm{d}V = -nRT\ln\frac{V_2}{V_1}$. -/
@[book "der:are-work"]
theorem isothermal_work {n R T V₁ V₂ : ℝ} {p : ℝ → ℝ} (h₁ : 0 < V₁) (h₂ : 0 < V₂)
    (hp : ∀ V, 0 < V → p V * V = n * R * T) :
    -∫ V in V₁..V₂, p V = -(n * R * T) * log (V₂ / V₁) := by
  have h : ∫ V in V₁..V₂, p V = ∫ V in V₁..V₂, n * R * T * (1 / V) := by
    refine intervalIntegral.integral_congr fun V hV => ?_
    have hV' : 0 < V := (lt_min h₁ h₂).trans_le hV.1
    change p V = n * R * T * (1 / V)
    rw [← hp V hV']
    field_simp
  rw [h, intervalIntegral.integral_const_mul, integral_one_div_of_pos h₁ h₂]
  ring

/-! ### Area from data -/

/-- The area under a cubic curve from its two ends. -/
theorem integral_cubic (α β γ δ a b : ℝ) :
    ∫ x in a..b, (α * x ^ 3 + β * x ^ 2 + γ * x + δ) =
      (α * b ^ 4 / 4 + β * b ^ 3 / 3 + γ * b ^ 2 / 2 + δ * b) -
        (α * a ^ 4 / 4 + β * a ^ 3 / 3 + γ * a ^ 2 / 2 + δ * a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => α * x ^ 4 / 4 + β * x ^ 3 / 3 + γ * x ^ 2 / 2 + δ * x) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h := ((((hasDerivAt_pow 4 x).const_mul α).div_const 4).add
    (((hasDerivAt_pow 3 x).const_mul β).div_const 3)).add
    (((hasDerivAt_pow 2 x).const_mul γ).div_const 2) |>.add ((hasDerivAt_id x).const_mul δ)
  refine h.congr_deriv ?_
  norm_num
  ring

/-- The sum of `n` trapezoids of the width `d` from `a` on. -/
noncomputable def trapezoidSum (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, d * (f (a + d * i) + f (a + d * (i + 1 : ℕ))) / 2

/-- **Derivation (the error of the trapezoids).** For a parabola the error formula is exact. The sum
of $n$ trapezoids of the width $\Delta x$ differs from the area by $\frac{\Delta x^2}{12}$ times the
change of the slope from one end to the other. So strips of half the width have a quarter of the
error. -/
@[book "der:are-trapezoid"]
theorem trapezoid_error (β γ δ a d : ℝ) (n : ℕ) :
    trapezoidSum (fun x => β * x ^ 2 + γ * x + δ) a d n -
        ∫ x in a..a + d * n, (β * x ^ 2 + γ * x + δ) =
      d ^ 2 / 12 * ((2 * β * (a + d * n) + γ) - (2 * β * a + γ)) := by
  have hI := integral_cubic 0 β γ δ a (a + d * n)
  simp only [zero_mul, zero_add, zero_div] at hI
  rw [hI]
  clear hI
  induction n with
  | zero => simp [trapezoidSum]
  | succ n ih =>
    have hs : trapezoidSum (fun x => β * x ^ 2 + γ * x + δ) a d (n + 1) =
        trapezoidSum (fun x => β * x ^ 2 + γ * x + δ) a d n +
          d * ((β * (a + d * n) ^ 2 + γ * (a + d * n) + δ) +
            (β * (a + d * (n + 1 : ℕ)) ^ 2 + γ * (a + d * (n + 1 : ℕ)) + δ)) / 2 :=
      Finset.sum_range_succ _ _
    rw [hs]
    push_cast
    linear_combination ih

/-- **Derivation (from two bad sums to a good one).** Take the sum $S$ of two trapezoids and the sum
$S'$ of one trapezoid of twice the width. Then $S - (S' - S)/3$ is
$\frac{\Delta x}{3}(f_0 + 4f_1 + f_2)$, and for each curve up to the third power this is the exact
area. -/
@[book "der:are-simpson"]
theorem simpson_exact {α β γ δ a d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = α * x ^ 3 + β * x ^ 2 + γ * x + δ) :
    trapezoidSum f a d 2 - (trapezoidSum f a (2 * d) 1 - trapezoidSum f a d 2) / 3 =
        d / 3 * (f a + 4 * f (a + d) + f (a + 2 * d)) ∧
      d / 3 * (f a + 4 * f (a + d) + f (a + 2 * d)) = ∫ x in a..a + 2 * d, f x := by
  constructor
  · simp only [trapezoidSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_add,
      Nat.cast_one, mul_zero, add_zero, mul_one, Nat.reduceAdd, Nat.cast_ofNat, mul_comm d 2]
    ring
  · simp only [hf]
    rw [integral_cubic]
    ring

/-- **Derivation (the area under a bell).** A peak is a bell with the height $h$, the width $\sigma$
and the top at $t_0$. Its whole area is exactly $\sqrt{2\pi}\,h\,\sigma$, wherever the top stands.
-/
@[book "der:are-gauss"]
theorem bell_area (h t₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t, h * exp (-((t - t₀) / σ) ^ 2 / 2) = √(2 * π) * h * σ := by
  have e : (fun t => h * exp (-((t - t₀) / σ) ^ 2 / 2)) =
      fun t => (fun x => h * exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) (t - t₀) := by
    funext t
    have : -((t - t₀) / σ) ^ 2 / 2 = -(1 / (2 * σ ^ 2)) * (t - t₀) ^ 2 := by
      field_simp
    simp only [this]
  have e2 : π / (1 / (2 * σ ^ 2)) = 2 * π * σ ^ 2 := by field_simp
  rw [e, integral_sub_right_eq_self (fun x => h * exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) t₀,
    integral_const_mul, integral_gaussian, e2, sqrt_mul (by positivity), sqrt_sq hσ.le]
  ring

/-- **Derivation (the mean life as a sum over lives).** The part $k\,\mathrm{e}^{-kt}\,\mathrm{d}t$
of the members goes between $t$ and $t + \mathrm{d}t$, and each of them has lived for the time $t$.
The sum of all these lives, from the start to the end of time, is $1/k$. -/
@[book "der:are-mean-life"]
theorem mean_life {k : ℝ} (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), t * (k * exp (-(k * t))) = 1 / k := by
  have e (t : ℝ) : t * (k * exp (-(k * t))) = k * (t ^ ((2 : ℝ) - 1) * exp (-(k * t))) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    ring
  have g : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  simp only [e]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi two_pos hk, g, rpow_two]
  field_simp

end Chemistry3.F1
