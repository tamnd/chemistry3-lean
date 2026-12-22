/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P1 Chapter 13: The Crowd in the Box

This module states and proves the Lean box of Chapter 13 of the volume P1: the speed that belongs to
the mean energy of a gas is above the mean speed, unless all molecules have one speed.

The crowd is a finite list of speeds. That the mean energy of flight is `3/2 kB T` goes in as an
assumption, and nothing is said about the curve of the speeds.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Finset

/-- The mean of the numbers of a crowd of `N` members. -/
noncomputable def mean {N : ℕ} (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N

/-- The mean of the squares, less the square of the mean, is the mean of the squared distances from
the mean. -/
theorem mean_sq_sub_sq_mean {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    mean (fun i => v i ^ 2) - mean v ^ 2 = mean fun i => (v i - mean v) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : ∑ i, v i = N * mean v := (mul_div_cancel₀ _ hN').symm
  have h : ∑ i, (v i - mean v) ^ 2 = ∑ i, v i ^ 2 - N * mean v ^ 2 := by
    calc ∑ i, (v i - mean v) ^ 2
        = ∑ i, (v i ^ 2 - 2 * mean v * v i + mean v ^ 2) := sum_congr rfl fun i _ => by ring
      _ = ∑ i, v i ^ 2 - 2 * mean v * ∑ i, v i + N * mean v ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∑ i, v i ^ 2 - N * mean v ^ 2 := by
          rw [hs]
          ring
  have e : mean (fun i => (v i - mean v) ^ 2) = (∑ i, (v i - mean v) ^ 2) / N := rfl
  rw [e, h, sub_div, mul_div_cancel_left₀ _ hN', mean]

/-- The square of the mean is never above the mean of the squares. -/
theorem mean_square_le {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    mean v ^ 2 ≤ mean fun i => v i ^ 2 := by
  have h : 0 ≤ mean fun i => (v i - mean v) ^ 2 :=
    div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg N)
  linarith [mean_sq_sub_sq_mean hN v]

/-- When two members of the crowd differ, the square of the mean is below the mean of the
squares. -/
theorem mean_square_lt {N : ℕ} {v : Fin N → ℝ} {i j : Fin N} (hij : v i ≠ v j) :
    mean v ^ 2 < mean fun i => v i ^ 2 := by
  have hN : 0 < N := i.pos
  obtain ⟨m, hm⟩ : ∃ m, v m ≠ mean v := by
    by_contra hall
    have h : ∀ m, v m = mean v := fun m => not_not.mp (not_exists.mp hall m)
    exact hij ((h i).trans (h j).symm)
  have h1 : 0 < ∑ i, (v i - mean v) ^ 2 :=
    sum_pos' (fun i _ => sq_nonneg _) ⟨m, mem_univ m, sq_pos_iff.mpr (sub_ne_zero.mpr hm)⟩
  have h2 : 0 < mean fun i => (v i - mean v) ^ 2 := div_pos h1 (by exact_mod_cast hN)
  linarith [mean_sq_sub_sq_mean hN v]

/-- **Derivation (what a thermometer shows).** A crowd of molecules of the mass $m$ has the mean
energy of flight $\tfrac12 m\,\overline{v^2} = \tfrac32 k_B T$. Then its mean speed is not above
$\sqrt{3 k_B T/m}$, the speed that belongs to the mean energy. If two of the molecules have
different speeds, the mean speed is below it. -/
@[book "der:gas-temperature"]
theorem mean_speed_le {N : ℕ} (hN : 0 < N) {m kB T : ℝ} (hm : 0 < m) {v : Fin N → ℝ}
    (energy : 1 / 2 * m * mean (fun i => v i ^ 2) = 3 / 2 * (kB * T)) :
    mean v ≤ √(3 * kB * T / m) ∧
      ((∃ i j, v i ≠ v j) → mean v < √(3 * kB * T / m)) := by
  have h : mean (fun i => v i ^ 2) = 3 * kB * T / m := by
    rw [eq_div_iff hm.ne']
    linear_combination 2 * energy
  rw [← h]
  refine ⟨Real.le_sqrt_of_sq_le (mean_square_le hN v), ?_⟩
  rintro ⟨i, j, hij⟩
  exact Real.lt_sqrt_of_sq_lt (mean_square_lt hij)

end Chemistry3.P1
