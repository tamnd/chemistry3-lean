/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F2 Chapter 5: Making a Solution

This module states and proves the Lean box of Chapter 5 of the volume F2.

* What a rinse leaves: the same share each time. The same water in more and smaller rinses leaves
  less, and there is a floor under all of them.

The assumption is that each rinse mixes completely with what stayed behind, and that the same volume
stays behind each time. A rinse that runs down one side of the beaker is not in this statement.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F2

open Real

/-- More factors `1 + x / n` of the same total `x` have a larger product. -/
theorem one_add_div_pow_lt_succ {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    (1 + x / n) ^ n < (1 + x / (n + 1)) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : 1 < ((n : ℝ) + 1) / n := by
    rw [one_lt_div hn']
    linarith
  have hs : 0 < x / (n + 1) := by positivity
  have h := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ x / (n + 1)) hs.ne' h1
  have e : 1 + ((n : ℝ) + 1) / n * (x / (n + 1)) = 1 + x / n := by field_simp
  rw [e] at h
  calc (1 + x / n) ^ n < ((1 + x / (n + 1)) ^ (((n : ℝ) + 1) / n)) ^ n :=
        pow_lt_pow_left₀ h (by positivity) hn
    _ = (1 + x / (n + 1)) ^ (n + 1) := by
        rw [← rpow_natCast, ← rpow_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
        exact_mod_cast rpow_natCast (1 + x / (n + 1)) (n + 1)

/-- The product of `n` factors `1 + x / n` stays below `exp x`. -/
theorem one_add_div_pow_lt_exp {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    (1 + x / n) ^ n < exp x := by
  have hn' : (0 : ℝ) < n := by positivity
  have hs : 0 < x / n := by positivity
  have h : 1 + x / n < exp (x / n) := by linarith [add_one_lt_exp hs.ne']
  calc (1 + x / n) ^ n < exp (x / n) ^ n := pow_lt_pow_left₀ h (by positivity) hn
    _ = exp x := by rw [← exp_nat_mul, mul_div_cancel₀ _ hn'.ne']

/-- **Law (what a rinse leaves).** The volume $r$ stays behind each time the vessel is poured out. A
rinse with the volume $v$ spreads the substance evenly over $r + v$, and the volume $r$ of this
mixture stays. Then after $k$ rinses the amount is $\left(\frac{r}{r + v}\right)^k$ of the amount
at the start. -/
@[book "law:mak-rinse"]
theorem rinse_share {r v : ℝ} {a : ℕ → ℝ} (h : ∀ j, a (j + 1) = r * (a j / (r + v))) (k : ℕ) :
    a k = (r / (r + v)) ^ k * a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h, ih]
    ring

/-- **Law (the same water in more rinses).** The volume $r$ stays behind each time, and the volume
$V$ of clean solvent is spent in $k$ equal rinses. They leave the share
$\left(\frac{r}{r + V/k}\right)^k$. One rinse more, with the same $V$, leaves less. But no number
of rinses gets down to the share $e^{-V/r}$. Only more solvent does. -/
@[book "law:mak-rinse"]
theorem rinse_in_parts {r V : ℝ} (hr : 0 < r) (hV : 0 < V) {k : ℕ} (hk : k ≠ 0) :
    (r / (r + V / (k + 1))) ^ (k + 1) < (r / (r + V / k)) ^ k ∧
      exp (-(V / r)) < (r / (r + V / k)) ^ k := by
  have hk' : (0 : ℝ) < k := by positivity
  have hx : 0 < V / r := by positivity
  have e (s : ℝ) (hs : 0 < s) : r / (r + V / s) = (1 + V / r / s)⁻¹ := by
    field_simp
  rw [e k hk', e (k + 1) (by positivity), inv_pow, inv_pow, exp_neg]
  exact ⟨inv_strictAnti₀ (by positivity) (one_add_div_pow_lt_succ hx hk),
    inv_strictAnti₀ (by positivity) (one_add_div_pow_lt_exp hx hk)⟩

end Chemistry3.F2
