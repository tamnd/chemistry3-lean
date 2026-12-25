/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# T1 Chapter 12: What Does It Cost?

The yearly payment that brings a loan to zero, and the slopes at the point of the lowest cost.
-/

namespace Chemistry3.T1

/-- What is still owed after `n` years. At the start it is `C`. Each year it grows by the yearly
rate `i`, and at the end of the year the payment `p` goes off. -/
def debt (C i p : ℝ) : ℕ → ℝ
  | 0 => C
  | n + 1 => debt C i p n * (1 + i) - p

/-- What is still owed after `n` years, without the years between. -/
theorem debt_mul (C i p : ℝ) (n : ℕ) :
    debt C i p n * i = C * i * (1 + i) ^ n - p * ((1 + i) ^ n - 1) := by
  induction n with
  | zero => simp [debt]
  | succ n ih =>
    rw [debt, pow_succ]
    linear_combination (1 + i) * ih

/-- **Theorem (the yearly share).** With a yearly rate $i > 0$ and at least one year, nothing is
owed after `N` years when, and only when, the payment is $C i/(1 - (1+i)^{-N})$. -/
@[book "thm:cos-yearly-share"]
theorem paid_back_iff {C i p : ℝ} {N : ℕ} (hi : 0 < i) (hN : N ≠ 0) :
    debt C i p N = 0 ↔ p = C * (i / (1 - ((1 + i) ^ N)⁻¹)) := by
  have hq : 1 < (1 + i) ^ N := one_lt_pow₀ (by linarith) hN
  have hq0 : (1 + i) ^ N ≠ 0 := by linarith
  have hd : 1 - ((1 + i) ^ N)⁻¹ ≠ 0 := by
    have := inv_lt_one_of_one_lt₀ hq
    linarith
  have k : (1 + i) ^ N * ((1 + i) ^ N)⁻¹ = 1 := mul_inv_cancel₀ hq0
  have e := debt_mul C i p N
  rw [← mul_div_assoc, eq_div_iff hd]
  constructor
  · intro h
    rw [h, zero_mul] at e
    refine mul_left_cancel₀ hq0 ?_
    linear_combination e - p * k
  · intro h
    refine (mul_eq_zero.mp ?_).resolve_right hi.ne'
    linear_combination e - (1 + i) ^ N * h - p * k

/-- **Theorem (the yearly share), without interest.** At the rate zero the payment is $C/N$. -/
@[book "thm:cos-yearly-share"]
theorem paid_back_without_interest_iff {C p : ℝ} {N : ℕ} (hN : N ≠ 0) :
    debt C 0 p N = 0 ↔ p = C / N := by
  have e : ∀ n : ℕ, debt C 0 p n = C - n * p := by
    intro n
    induction n with
    | zero => simp [debt]
    | succ n ih =>
      rw [debt, ih]
      push_cast
      ring
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [e, eq_div_iff hN', sub_eq_zero, eq_comm, mul_comm]

/-- **Theorem (the best point).** Two costs have slopes at the point `x`, and their sum has a
lowest value there among the points nearby. Then the two slopes are equal in size and opposite in
sign. -/
@[book "thm:cos-best"]
theorem slopes_balance {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (h : IsLocalMin (fun y => f y + g y) x) : f' = -g' :=
  eq_neg_of_add_eq_zero_left (h.hasDerivAt_eq_zero (hf.add hg))

end Chemistry3.T1
