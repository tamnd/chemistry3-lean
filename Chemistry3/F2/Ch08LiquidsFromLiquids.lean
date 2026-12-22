/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Chemistry3.Core
import Chemistry3.F2.Ch05MakingASolution

/-!
# F2 Chapter 8: Liquids from Liquids

This module states and proves the Lean box of Chapter 8 of the volume F2.

* What an extraction in equal portions leaves in the water. More portions of the same solvent leave
  less, and the share goes down to a floor that no number of portions reaches.

The assumptions are that the substance has the same ratio `K` of its two concentrations after each
portion, that no substance gets lost, and that the two volumes do not change.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F2

open Filter Real Topology

/-- **Law (what an extraction leaves).** The volume $V$ of a solvent is used in $n$ equal portions
on the volume $W$ of water, and $x_j$ is the amount in the water after $j$ portions. After each
portion the concentration in the solvent is $K$ times the concentration in the water. Then the share
$\left(1 + \frac{KV}{nW}\right)^{-n}$ stays in the water after all $n$ portions. -/
@[book "law:dis-many-portions"]
theorem extraction_share {W V K : ℝ} (hW : 0 < W) (hV : 0 < V) (hK : 0 < K) {n : ℕ} (hn : n ≠ 0)
    {x : ℕ → ℝ} (h : ∀ j, (x j - x (j + 1)) / (V / n) = K * (x (j + 1) / W)) :
    x n = ((1 + K * V / (n * W)) ^ n)⁻¹ * x 0 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hq : 0 < 1 + K * V / (n * W) := by positivity
  have step (j : ℕ) : x (j + 1) = (1 + K * V / (n * W))⁻¹ * x j := by
    rw [eq_inv_mul_iff_mul_eq₀ hq.ne']
    have hj := (div_eq_iff (by positivity : V / n ≠ 0)).mp (h j)
    have e : K * V / (n * W) * x (j + 1) = K * (x (j + 1) / W) * (V / n) := by field_simp
    linear_combination e - hj
  have all (j : ℕ) : x j = ((1 + K * V / (n * W)) ^ j)⁻¹ * x 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [step, ih, pow_succ, mul_inv, mul_comm (_ ^ j)⁻¹, mul_assoc]
  exact all n

/-- **Law (many portions, and where they stop).** Use the volume $V$ of a solvent in $n$ equal
portions. The share $\left(1 + \frac{KV}{nW}\right)^{-n}$ that stays in the water gets smaller with
each portion more. It is always larger than $e^{-KV/W}$, and it comes as near to this floor as you
like when $n$ grows. -/
@[book "law:dis-many-portions"]
theorem extraction_floor {W V K : ℝ} (hW : 0 < W) (hV : 0 < V) (hK : 0 < K) :
    (∀ n : ℕ, n ≠ 0 →
      ((1 + K * V / ((n + 1) * W)) ^ (n + 1))⁻¹ < ((1 + K * V / (n * W)) ^ n)⁻¹ ∧
        exp (-(K * V / W)) < ((1 + K * V / (n * W)) ^ n)⁻¹) ∧
      Tendsto (fun n : ℕ => ((1 + K * V / (n * W)) ^ n)⁻¹) atTop (𝓝 (exp (-(K * V / W)))) := by
  have hx : 0 < K * V / W := by positivity
  have e (s : ℝ) : K * V / (s * W) = K * V / W / s := by rw [mul_comm s, div_div]
  simp only [e, exp_neg]
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_⟩
  · exact inv_strictAnti₀ (by positivity) (one_add_div_pow_lt_succ hx hn)
  · exact inv_strictAnti₀ (by positivity) (one_add_div_pow_lt_exp hx hn)
  · exact (tendsto_one_add_div_pow_exp (K * V / W)).inv₀ (exp_ne_zero _)

end Chemistry3.F2
