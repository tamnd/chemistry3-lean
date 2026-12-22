/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Chemistry3.Core

/-!
# P1 Chapter 9: Give, Share or Pool

This module states and proves the Lean box of Chapter 9 of the volume P1: the energy of one ion in
an endless row of ions with the signs in turn.

The assumption is that the ions are points and that the energy of a pair goes as one over the
distance. The number of the box belongs to a row. The crystal of salt has another number.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Real Filter Topology MeasureTheory

/-- The sum for one ion in a row of ions with the signs in turn, when `n` steps to each side are
counted. The energy of one pair at the smallest distance counts as 1. The step `k + 1` has two ions,
one on each side, at `k + 1` times the smallest distance. An odd step holds and an even step
pushes. -/
noncomputable def ionRow (n : ℕ) : ℝ := 2 * ∑ k ∈ Finset.range n, (-1) ^ k / ((k : ℝ) + 1)

/-- What the row still lacks after `n` steps, as an integral. -/
private noncomputable def rest (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n / (1 + x)

private lemma rest_integrable (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ n / (1 + x)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  have h1 : ContinuousOn (fun x : ℝ => 1 + x) (Set.Icc 0 1) := by fun_prop
  refine (continuous_pow n).continuousOn.div h1 fun x hx => ?_
  have h2 : (0 : ℝ) < 1 + x := by linarith [hx.1]
  exact h2.ne'

private lemma rest_zero : rest 0 = log 2 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => log (1 + x)) (x ^ 0 / (1 + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx' : 1 + x ≠ 0 := by linarith [hx.1]
    simpa using ((hasDerivAt_id x).const_add 1).log hx'
  rw [rest, intervalIntegral.integral_eq_sub_of_hasDerivAt h (rest_integrable 0)]
  norm_num

private lemma rest_add_rest_succ (n : ℕ) : rest n + rest (n + 1) = 1 / ((n : ℝ) + 1) := by
  rw [rest, rest, ← intervalIntegral.integral_add (rest_integrable n) (rest_integrable (n + 1))]
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, x ^ n / (1 + x) + x ^ (n + 1) / (1 + x) = x ^ n := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx' : 1 + x ≠ 0 := by linarith [hx.1]
    field_simp
    ring
  rw [intervalIntegral.integral_congr h, integral_pow]
  simp

private lemma rest_nonneg (n : ℕ) : 0 ≤ rest n :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx => by
    have := hx.1
    positivity

private lemma sum_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1) = log 2 - (-1) ^ n * rest n := by
  induction n with
  | zero => simp [rest_zero]
  | succ n ih =>
    have h : (-1 : ℝ) ^ n / ((n : ℝ) + 1) = (-1) ^ n * (rest n + rest (n + 1)) := by
      rw [rest_add_rest_succ, mul_one_div]
    rw [Finset.sum_range_succ, ih, h, pow_succ]
    ring

/-- **Derivation (how far a row of ions is from its end).** Count the energy of one ion in a row of
ions with the signs in turn, and stop after $n$ steps to each side. The sum then differs from
$2 \ln 2$ by at most $2/(n+1)$. That is the share of the next two ions, the first ones that you left
out. The ions are points, and a pair at the smallest distance counts as 1. -/
@[book "der:bon-row"]
theorem ionRow_error (n : ℕ) : |ionRow n - 2 * log 2| ≤ 2 / ((n : ℝ) + 1) := by
  have h1 : rest n ≤ 1 / ((n : ℝ) + 1) := by
    linarith [rest_add_rest_succ n, rest_nonneg (n + 1)]
  have h2 : ionRow n - 2 * log 2 = (-1) ^ n * (-(2 * rest n)) := by
    rw [ionRow, sum_eq]
    ring
  rw [h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg,
    abs_of_nonneg (by linarith [rest_nonneg n])]
  calc 2 * rest n ≤ 2 * (1 / ((n : ℝ) + 1)) := by linarith
    _ = 2 / ((n : ℝ) + 1) := by ring

/-- **Derivation (the sum along an endless row).** The sum for one ion in a row of ions with the
signs in turn comes as close to $2 \ln 2 = 1.386$ as you like, when you count enough steps. So an
ion in a long row is held 1.386 times as strongly as an ion in a single pair. This is the number of
a row and not of a crystal. -/
@[book "der:bon-row"]
theorem ionRow_tendsto : Tendsto ionRow atTop (𝓝 (2 * log 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact squeeze_zero (fun _ => norm_nonneg _) ionRow_error h

end Chemistry3.P1
