/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F1 Chapter 2: Powers and Logarithms

This module states and proves the Lean box of Chapter 2 of the volume F1.

* The pH of a mixture of equal volumes of two solutions lies above the smaller of the two pH, but by
  less than `log 2 = 0.30`. It also lies below the mean of the two.

The pH is minus the logarithm to the base ten of the concentration of the hydrogen ions, in moles in
a litre. The assumption is that the ions are only shared out over the new volume: no ion is used up
and none is made. For a strong acid in much water this is a good assumption. For a buffer, or for an
acid with a base, it is not.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Real

/-- The pH that belongs to the concentration `c` of the hydrogen ions, in moles in a litre. -/
noncomputable def pHOf (c : ℝ) : ℝ := -logb 10 c

/-- **Derivation (the pH of an equal mixture).** Two solutions have the pH $a$ and the pH $b$, with
$a < b$. Mix equal volumes, and let the hydrogen ions only be shared out over the new volume, so
that the new concentration is the mean of the two. Then the new pH lies above $a$, but by less than
$\log_{10} 2 = 0.30$. It also lies below $(a + b)/2$. -/
@[book "der:lgs-mixture"]
theorem mixture_pH {a b : ℝ} (hab : a < b) :
    a < pHOf (((10 : ℝ) ^ (-a) + 10 ^ (-b)) / 2) ∧
      pHOf (((10 : ℝ) ^ (-a) + 10 ^ (-b)) / 2) < a + logb 10 2 ∧
      pHOf (((10 : ℝ) ^ (-a) + 10 ^ (-b)) / 2) < (a + b) / 2 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hl (t : ℝ) : logb 10 ((10 : ℝ) ^ t) = t := logb_rpow (by norm_num) (by norm_num)
  have hx : (0 : ℝ) < 10 ^ (-a) := rpow_pos_of_pos (by norm_num) _
  have hy : (0 : ℝ) < 10 ^ (-b) := rpow_pos_of_pos (by norm_num) _
  have hz : (0 : ℝ) < 10 ^ (-((a + b) / 2)) := rpow_pos_of_pos (by norm_num) _
  have hyx : (10 : ℝ) ^ (-b) < 10 ^ (-a) := rpow_lt_rpow_of_exponent_lt h10 (by linarith)
  have hzz : (10 : ℝ) ^ (-((a + b) / 2)) * 10 ^ (-((a + b) / 2)) = 10 ^ (-a) * 10 ^ (-b) := by
    rw [← rpow_add (by norm_num), ← rpow_add (by norm_num)]
    congr 1
    ring
  have la := hl (-a)
  have lz := hl (-((a + b) / 2))
  generalize (10 : ℝ) ^ (-a) = x at *
  generalize (10 : ℝ) ^ (-b) = y at *
  generalize (10 : ℝ) ^ (-((a + b) / 2)) = z at *
  have hm : 0 < (x + y) / 2 := by positivity
  have hzm : z < (x + y) / 2 := by
    by_contra h
    have h' := not_lt.mp h
    have h1 := mul_self_le_mul_self hm.le h'
    have h2 : 0 < (x - y) * (x - y) := mul_pos (by linarith) (by linarith)
    have h3 : (x + y) / 2 * ((x + y) / 2) = x * y + (x - y) * (x - y) / 4 := by ring
    linarith
  have h1 : logb 10 ((x + y) / 2) < logb 10 x := logb_lt_logb h10 hm (by linarith)
  have h2 : logb 10 (x / 2) < logb 10 ((x + y) / 2) :=
    logb_lt_logb h10 (by positivity) (by linarith)
  have h3 : logb 10 z < logb 10 ((x + y) / 2) := logb_lt_logb h10 hz hzm
  rw [logb_div hx.ne' two_ne_zero] at h2
  rw [pHOf]
  exact ⟨by linarith, by linarith, by linarith⟩

end Chemistry3.F1
