/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Chemistry3.Core

/-!
# F1 Chapter 12: Approximation

This module states and proves the Lean boxes of Chapter 12 of the volume F1.

* The exponential of a number below zero lies between two sums of its series that follow each other,
  for every number of terms. The tangent and the sum with three terms are two cases of it.
* The Morse curve and its parabola: which of the two is higher, and by how much at the most.
* The short formula for a weak acid: how far it is too high.
* The steps `x = √(Ka (c - x))`: by which factor one step changes a small error, and when the steps
  come to the answer from any start.
* The answer of the quadratic equation without a subtraction.

Nothing here depends on a measurement. The Morse curve is a model of a bond, and the quadratic
equation is the model of a weak acid that leaves out the ions of the water itself.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Filter Real Topology

open scoped Nat

/-! ### Caught between two sums -/

/-- The climbing argument: a quantity that starts at zero and has a slope above zero is above
zero. -/
theorem pos_of_slope {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < x → 0 < f' x) {u : ℝ} (hu : 0 < u) : 0 < f u := by
  have hm : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => hpos x (by rw [interior_Ici] at hx; exact hx))
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  rwa [h0] at h

/-- The sum of the first `n` terms of the series of `exp (-u)`. -/
noncomputable def expSum (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-u) ^ k / (k ! : ℝ)

theorem expSum_succ (n : ℕ) (u : ℝ) :
    expSum (n + 1) u = expSum n u + (-u) ^ n / (n ! : ℝ) :=
  Finset.sum_range_succ _ _

theorem expSum_zero (u : ℝ) : expSum 0 u = 0 := Finset.sum_range_zero _

theorem expSum_one (u : ℝ) : expSum 1 u = 1 := by
  rw [expSum_succ, expSum_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add]

theorem expSum_two (u : ℝ) : expSum 2 u = 1 - u := by
  rw [expSum_succ, expSum_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, sub_eq_add_neg]

theorem expSum_three (u : ℝ) : expSum 3 u = 1 - u + u ^ 2 / 2 := by
  rw [expSum_succ, expSum_two, Nat.factorial_two, Nat.cast_ofNat, neg_sq]

/-- At `u = 0` only the first term is left. -/
theorem expSum_at_zero (n : ℕ) : expSum (n + 1) 0 = 1 := by
  induction n with
  | zero => exact expSum_one 0
  | succ n ih => rw [expSum_succ, ih, neg_zero, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero]

/-- The slope of a sum is the sum with one term less, with the other sign. -/
theorem hasDerivAt_expSum (n : ℕ) (u : ℝ) : HasDerivAt (expSum (n + 1)) (-expSum n u) u := by
  induction n with
  | zero =>
    have e : expSum (0 + 1) = fun _ => (1 : ℝ) := funext expSum_one
    rw [e, expSum_zero, neg_zero]
    exact hasDerivAt_const u 1
  | succ n ih =>
    have e : expSum (n + 1 + 1) = fun v => expSum (n + 1) v + (-v) ^ (n + 1) / ((n + 1)! : ℝ) :=
      funext (expSum_succ (n + 1))
    have hfac : ((n + 1)! : ℝ) = (n + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    have h : HasDerivAt (fun v : ℝ => (-v) ^ (n + 1) / ((n + 1)! : ℝ))
        (-((-u) ^ n / (n ! : ℝ))) u := by
      refine HasDerivAt.congr_deriv (((hasDerivAt_neg' u).fun_pow (n + 1)).div_const _) ?_
      rw [hfac, Nat.cast_succ, Nat.add_sub_cancel,
        show ((n : ℝ) + 1) * (-u) ^ n * -1 = (n + 1) * -(-u) ^ n by ring,
        mul_div_mul_left _ _ hn', neg_div]
    rw [e, expSum_succ, neg_add]
    exact ih.add h

/-- The miss of the sum with `n` terms, with the sign that makes it positive. -/
theorem hasDerivAt_miss (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v => (-1) ^ (n + 1) * (exp (-v) - expSum (n + 1) v))
      ((-1) ^ n * (exp (-u) - expSum n u)) u :=
  (((hasDerivAt_neg' u).exp.sub (hasDerivAt_expSum n u)).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv
    (by ring)

/-- **Derivation (a bound for three terms), for any number of terms.** Let $u > 0$ and take the
first $n$ terms of the series of $\mathrm{e}^{-u}$. For an even $n$ the sum is too low and for an
odd $n$ it is too high. It misses the true value by less than the first term that was left out,
$u^n/n!$. So the true value is between two sums that follow each other. -/
@[book "der:apx-bound"]
theorem exp_between_sums (n : ℕ) :
    ∀ u : ℝ, 0 < u → 0 < (-1) ^ n * (exp (-u) - expSum n u) ∧
      (-1) ^ n * (exp (-u) - expSum n u) < u ^ n / (n ! : ℝ) := by
  induction n with
  | zero =>
    intro u hu
    rw [expSum_zero, sub_zero, pow_zero, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact ⟨exp_pos _, Real.exp_lt_one (neg_lt_zero.mpr hu)⟩
  | succ n ih =>
    intro u hu
    refine ⟨pos_of_slope (f := fun v => (-1) ^ (n + 1) * (exp (-v) - expSum (n + 1) v))
      ?_ (hasDerivAt_miss n) (fun x hx => (ih x hx).1) hu, ?_⟩
    · simp only [expSum_at_zero, neg_zero, Real.exp_zero, sub_self, mul_zero]
    -- the bound climbs faster than the miss
    have hfac : ((n + 1)! : ℝ) = (n + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    have hp (x : ℝ) : HasDerivAt (fun v : ℝ => v ^ (n + 1) / ((n + 1)! : ℝ))
        (x ^ n / (n ! : ℝ)) x := by
      refine HasDerivAt.congr_deriv ((hasDerivAt_pow (n + 1) x).div_const _) ?_
      rw [hfac, Nat.cast_succ, Nat.add_sub_cancel, mul_div_mul_left _ _ hn']
    have h := pos_of_slope (f := fun v => v ^ (n + 1) / ((n + 1)! : ℝ) -
        (-1) ^ (n + 1) * (exp (-v) - expSum (n + 1) v))
      (by simp only [expSum_at_zero, neg_zero, Real.exp_zero, sub_self, mul_zero,
        zero_pow (Nat.succ_ne_zero n), zero_div])
      (fun x => (hp x).sub (hasDerivAt_miss n x)) (fun x hx => sub_pos.mpr (ih x hx).2) hu
    exact sub_pos.mp h

/-- **Derivation (the gap between the exponential and its tangent).** For $u > 0$ the tangent
$1 - u$ lies below $\mathrm{e}^{-u}$, and the gap is smaller than $u^2/2$. -/
@[book "der:apx-tangent"]
theorem tangent_gap {u : ℝ} (hu : 0 < u) :
    0 < exp (-u) - (1 - u) ∧ exp (-u) - (1 - u) < u ^ 2 / 2 := by
  have h := exp_between_sums 2 u hu
  rwa [expSum_two, neg_one_sq, one_mul, Nat.factorial_two, Nat.cast_ofNat] at h

/-- **Derivation (a bound for three terms).** For $u > 0$ the sum with three terms lies above
$\mathrm{e}^{-u}$, and it misses by less than $u^3/6$. -/
@[book "der:apx-bound"]
theorem three_terms {u : ℝ} (hu : 0 < u) :
    0 < 1 - u + u ^ 2 / 2 - exp (-u) ∧ 1 - u + u ^ 2 / 2 - exp (-u) < u ^ 3 / 6 := by
  have h := exp_between_sums 3 u hu
  have h6 : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [expSum_three, h6] at h
  constructor <;> linarith [h.1, h.2]

/-! ### A valley and its parabola -/

/-- For a stretch, in pure numbers. -/
theorem valley_stretch {u : ℝ} (hu : 0 < u) :
    u ^ 2 * (1 - u) < (1 - exp (-u)) ^ 2 ∧ (1 - exp (-u)) ^ 2 < u ^ 2 := by
  obtain ⟨h1, h2⟩ := tangent_gap hu
  have h3 : 0 < 1 - exp (-u) := sub_pos.mpr (Real.exp_lt_one (neg_lt_zero.mpr hu))
  refine ⟨?_, pow_lt_pow_left₀ (by linarith) h3.le two_ne_zero⟩
  rcases le_or_gt 1 u with h | h
  · have : u ^ 2 * (1 - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith)
    linarith [pow_pos h3 2]
  · have h4 : 0 ≤ u * (1 - u / 2) := mul_nonneg hu.le (by linarith)
    have h5 : (u * (1 - u / 2)) ^ 2 < (1 - exp (-u)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) h4 two_ne_zero
    have h6 : 0 < u ^ 4 := pow_pos hu 4
    linarith [show (u * (1 - u / 2)) ^ 2 = u ^ 2 * (1 - u) + u ^ 4 / 4 by ring]

/-- For a press, in pure numbers. -/
theorem valley_press {u : ℝ} (hu : u < 0) :
    u ^ 2 * (1 - u) < (1 - exp (-u)) ^ 2 ∧ u ^ 2 < (1 - exp (-u)) ^ 2 := by
  have h1 := quadratic_le_exp_of_nonneg (neg_nonneg.mpr hu.le)
  have h2 : 0 ≤ -u * (1 - u / 2) := mul_nonneg (neg_nonneg.mpr hu.le) (by linarith)
  have h3 : (-u * (1 - u / 2)) ^ 2 ≤ (exp (-u) - 1) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
  have h0 : u ≠ 0 := hu.ne
  have h4 : 0 < u ^ 4 := by positivity
  have h5 : 0 < u ^ 2 * (-u) := mul_pos (by positivity) (neg_pos.mpr hu)
  have h6 : (1 - exp (-u)) ^ 2 = (exp (-u) - 1) ^ 2 := by ring
  have h7 : (-u * (1 - u / 2)) ^ 2 = u ^ 2 * (1 - u) + u ^ 4 / 4 := by ring
  constructor
  · linarith
  · linarith [show u ^ 2 * (1 - u) = u ^ 2 + u ^ 2 * (-u) by ring]

/-- **Derivation (a valley and its parabola), a stretch.** Stretch the bond of the Morse curve by
$x > 0$. The true energy is lower than the parabola $Da^2x^2$. But it is higher than
$Da^2x^2(1 - ax)$. So the parabola is too high by less than the share $ax$ of itself. -/
@[book "der:apx-well"]
theorem morse_stretch {D a x : ℝ} (hD : 0 < D) (ha : 0 < a) (hx : 0 < x) :
    D * a ^ 2 * x ^ 2 * (1 - a * x) < D * (1 - exp (-(a * x))) ^ 2 ∧
      D * (1 - exp (-(a * x))) ^ 2 < D * a ^ 2 * x ^ 2 := by
  obtain ⟨h1, h2⟩ := valley_stretch (mul_pos ha hx)
  have h3 := mul_lt_mul_of_pos_left h1 hD
  have h4 := mul_lt_mul_of_pos_left h2 hD
  constructor
  · linarith [show D * a ^ 2 * x ^ 2 * (1 - a * x) = D * ((a * x) ^ 2 * (1 - a * x)) by ring]
  · linarith [show D * a ^ 2 * x ^ 2 = D * (a * x) ^ 2 by ring]

/-- **Derivation (a valley and its parabola), a press.** Press the bond together, so that $x < 0$.
Then the true energy is higher than the parabola, and higher than $Da^2x^2(1 - ax)$ too. -/
@[book "der:apx-well"]
theorem morse_press {D a x : ℝ} (hD : 0 < D) (ha : 0 < a) (hx : x < 0) :
    D * a ^ 2 * x ^ 2 < D * a ^ 2 * x ^ 2 * (1 - a * x) ∧
      D * a ^ 2 * x ^ 2 * (1 - a * x) < D * (1 - exp (-(a * x))) ^ 2 := by
  have hu : a * x < 0 := mul_neg_of_pos_of_neg ha hx
  have h3 := mul_lt_mul_of_pos_left (valley_press hu).1 hD
  have hx0 : x ≠ 0 := hx.ne
  have h4 : 0 < D * a ^ 2 * x ^ 2 := by positivity
  constructor
  · nlinarith [mul_pos h4 (neg_pos.mpr hu)]
  · linarith [show D * a ^ 2 * x ^ 2 * (1 - a * x) = D * ((a * x) ^ 2 * (1 - a * x)) by ring]

/-! ### The short formula for a weak acid -/

/-- Some of the acid is still whole. -/
theorem whole_pos {K c h : ℝ} (hK : 0 < K) (hh : 0 < h) (heq : h ^ 2 = K * (c - h)) :
    0 < c - h := by
  refine (mul_pos_iff_of_pos_left hK).mp ?_
  rw [← heq]
  exact pow_pos hh 2

/-- **Derivation (the error of the short formula).** Let $h > 0$ solve $h^2 = K_\mathrm{a}(c - h)$,
and let $f = h/c$ be the share that has split. The short formula $s = \sqrt{K_\mathrm{a}c}$ is too
high by the factor $1/\sqrt{1 - f}$. This factor is always above $1 + f/2$, and it is below $1 + f$
as long as not more than 60 percent has split. -/
@[book "der:apx-weak-acid"]
theorem short_formula {K c h : ℝ} (hK : 0 < K) (hh : 0 < h) (heq : h ^ 2 = K * (c - h)) :
    √(K * c) / h = 1 / √(1 - h / c) ∧ 1 + h / c / 2 < √(K * c) / h ∧
      (h / c ≤ 3 / 5 → √(K * c) / h < 1 + h / c) := by
  have hch : 0 < c - h := whole_pos hK hh heq
  have hc : 0 < c := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = h / c := ⟨_, rfl⟩
  have hfc : f * c = h := by rw [hf, div_mul_cancel₀ _ hc.ne']
  have hf0 : 0 < f := by
    rw [hf]
    exact div_pos hh hc
  have hf1 : 0 < 1 - f := by
    rw [hf, sub_pos, div_lt_one hc]
    linarith
  rw [← hf]
  have hr : 0 < √(1 - f) := sqrt_pos.mpr hf1
  have hr2 : √(1 - f) ^ 2 = 1 - f := sq_sqrt hf1.le
  have hs : 0 < √(K * c) := sqrt_pos.mpr (mul_pos hK hc)
  have hprod : √(K * c) * √(1 - f) = h := by
    rw [← sqrt_mul (mul_pos hK hc).le, ← sqrt_sq hh.le]
    congr 1
    linear_combination -heq - K * hfc
  have hratio : √(K * c) / h = 1 / √(1 - f) := by
    rw [div_eq_div_iff hh.ne' hr.ne', hprod, one_mul]
  refine ⟨hratio, ?_, fun h60 => ?_⟩
  · rw [hratio, lt_div_iff₀ hr]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [mul_pow, hr2]
    nlinarith [pow_pos hf0 2, pow_pos hf0 3]
  · rw [hratio, div_lt_iff₀ hr]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, hr2]
    nlinarith [mul_pos hf0 (show 0 < 1 - f - f ^ 2 by nlinarith)]

/-! ### Put the answer back in -/

/-- One step: put the old value into the term that was dropped. -/
noncomputable def acidStep (K c x : ℝ) : ℝ := √(K * (c - x))

/-- **Derivation (how an error goes through one step).** At the true value the slope of the step is
$-\frac{f}{2(1 - f)}$ with $f = h/c$. This is the factor for a small error. -/
@[book "der:apx-steps"]
theorem acidStep_slope {K c h : ℝ} (hK : 0 < K) (hh : 0 < h) (heq : h ^ 2 = K * (c - h)) :
    HasDerivAt (acidStep K c) (-(h / c / (2 * (1 - h / c)))) h := by
  have hch : 0 < c - h := whole_pos hK hh heq
  have hc : 0 < c := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = h / c := ⟨_, rfl⟩
  have hfc : f * c = h := by rw [hf, div_mul_cancel₀ _ hc.ne']
  have hf1 : 0 < 1 - f := by
    rw [hf, sub_pos, div_lt_one hc]
    linarith
  have hin : HasDerivAt (fun x => K * (c - x)) (K * (-1)) h :=
    ((hasDerivAt_id' h).const_sub c).const_mul K
  refine (hin.sqrt (mul_pos hK hch).ne').congr_deriv ?_
  change K * (-1) / (2 * √(K * (c - h))) = _
  rw [← hf, ← heq, sqrt_sq hh.le, ← neg_div,
    div_eq_div_iff (mul_pos two_pos hh).ne' (mul_pos two_pos hf1).ne']
  refine mul_left_cancel₀ hc.ne' ?_
  linear_combination 2 * heq + (2 * K + 2 * h) * hfc

/-- **Derivation (how an error goes through one step), the jump to the other side.** A value that is
too high gives one that is too low, and a value that is too low gives one that is too high. So the
answer lies between two steps that follow each other. -/
@[book "der:apx-steps"]
theorem acidStep_jumps {K c h : ℝ} (hK : 0 < K) (hh : 0 < h) (heq : h ^ 2 = K * (c - h)) (x : ℝ) :
    (h < x → acidStep K c x < h) ∧ (x < h → h < acidStep K c x) := by
  constructor <;> intro hx
  · rw [acidStep, sqrt_lt' hh, heq]
    exact mul_lt_mul_of_pos_left (by linarith) hK
  · rw [acidStep, lt_sqrt hh.le, heq]
    exact mul_lt_mul_of_pos_left (by linarith) hK

/-- One step makes the distance from the answer smaller, at least by the factor `K / h`. -/
theorem acidStep_dist {K c h : ℝ} (hK : 0 < K) (hh : 0 < h) (heq : h ^ 2 = K * (c - h)) (x : ℝ) :
    |acidStep K c x - h| ≤ K / h * |x - h| := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  rcases le_or_gt x c with hx | hx
  · have hs : 0 ≤ acidStep K c x := sqrt_nonneg _
    have hs2 : acidStep K c x ^ 2 = K * (c - x) :=
      sq_sqrt (mul_nonneg hK.le (sub_nonneg.mpr hx))
    have h1 := congrArg abs (show (acidStep K c x - h) * (acidStep K c x + h) = K * (h - x) by
      linear_combination hs2 - heq)
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hs hh.le), abs_of_pos hK,
      abs_sub_comm h x] at h1
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · have hs : acidStep K c x = 0 :=
      sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith))
    have hch : 0 < c - h := whole_pos hK hh heq
    rw [hs, zero_sub, abs_neg, abs_of_pos hh, abs_of_pos (show 0 < x - h by linarith)]
    nlinarith [mul_pos hK (show 0 < x - c by linarith)]

/-- **Derivation (how an error goes through one step), the steps settle.** When less than half of
the acid has split, the steps come to the true value from every start. -/
@[book "der:apx-steps"]
theorem acidStep_tendsto {K c h : ℝ} (hK : 0 < K) (hh : 0 < h) (heq : h ^ 2 = K * (c - h))
    (hhalf : h / c < 1 / 2) (x₀ : ℝ) :
    Tendsto (fun n => (acidStep K c)^[n] x₀) atTop (𝓝 h) := by
  have hch : 0 < c - h := whole_pos hK hh heq
  have hc : 0 < c := by linarith
  have hKh : K < h := by
    rw [div_lt_iff₀ hc] at hhalf
    have h1 : K * h < h * h := by
      have := mul_lt_mul_of_pos_left (show h < c - h by linarith) hK
      linarith [sq h]
    exact lt_of_mul_lt_mul_right h1 hh.le
  have hq0 : 0 ≤ K / h := (div_pos hK hh).le
  have hq1 : K / h < 1 := (div_lt_one hh).mpr hKh
  have hbound (n : ℕ) : |(acidStep K c)^[n] x₀ - h| ≤ (K / h) ^ n * |x₀ - h| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (acidStep_dist hK hh heq _).trans (mul_le_mul_of_nonneg_left ih hq0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |x₀ - h|
  rwa [zero_mul] at h1

/-! ### The quadratic formula without the subtraction -/

/-- **Derivation (a quadratic formula without the subtraction).** The form with the difference and
the form with the sum are the same number for every $K_\mathrm{a} > 0$ and $c \ge 0$. -/
@[book "der:apx-conjugate"]
theorem two_forms {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) :
    (-K + √(K ^ 2 + 4 * K * c)) / 2 = 2 * K * c / (K + √(K ^ 2 + 4 * K * c)) := by
  have hR : 0 ≤ √(K ^ 2 + 4 * K * c) := sqrt_nonneg _
  have hR2 : √(K ^ 2 + 4 * K * c) ^ 2 = K ^ 2 + 4 * K * c := sq_sqrt (by positivity)
  rw [div_eq_div_iff two_ne_zero (by positivity)]
  linear_combination hR2

/-- **Derivation (a quadratic formula without the subtraction), the one answer.** The form with the
sum is the only answer of $h^2 + K_\mathrm{a}h = K_\mathrm{a}c$ that is not negative. -/
@[book "der:apx-conjugate"]
theorem good_form_iff {K c h : ℝ} (hK : 0 < K) (hc : 0 ≤ c) :
    (0 ≤ h ∧ h ^ 2 + K * h = K * c) ↔ h = 2 * K * c / (K + √(K ^ 2 + 4 * K * c)) := by
  rw [← two_forms hK hc]
  have hR : 0 ≤ √(K ^ 2 + 4 * K * c) := sqrt_nonneg _
  have hR2 : √(K ^ 2 + 4 * K * c) ^ 2 = K ^ 2 + 4 * K * c := sq_sqrt (by positivity)
  constructor
  · rintro ⟨h0, h1⟩
    have h2 : √(K ^ 2 + 4 * K * c) = 2 * h + K := by
      rw [show K ^ 2 + 4 * K * c = (2 * h + K) ^ 2 by linear_combination -4 * h1]
      exact sqrt_sq (by positivity)
    rw [h2]
    ring
  · intro h1
    have h2 : √(K ^ 2 + 4 * K * c) = 2 * h + K := by linarith
    constructor
    · have h3 : K ≤ √(K ^ 2 + 4 * K * c) := by
        refine le_sqrt_of_sq_le ?_
        linarith [show 0 ≤ 4 * K * c by positivity]
      linarith
    · rw [h2] at hR2
      linear_combination hR2 / 4

end Chemistry3.F1
