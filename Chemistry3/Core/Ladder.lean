/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ladder of forms

Many molecules have forms that stand on a ladder: each step goes from the form `i` to the form
`i + 1` and has its own constant `K i`. An acid gives away one proton after the other. A metal ion
takes one ligand after the other. This module holds the mathematics that both need.

The number `x` is the concentration that drives the steps. For ligands it is the free ligand, and
for an acid it is one over the concentration of the protons.

* `share`: the part of the molecules in the form `i`. The shares add up to one.
* `meanRung`: the mean number of steps that a molecule has made. It lies between `0` and `n`, it is
  continuous, and it grows with `x`.

No declaration here has a label of the book. The volumes tie their labels to their own theorems.
-/

namespace Chemistry3.Ladder

open Finset

/-- The product of the first `i` constants. The constant `K i` belongs to the step from the form
`i` to the form `i + 1`. -/
def ladder (K : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ range i, K j

/-- The amount of the form `i`, counted against the form `0`. -/
def weight (K : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ := ladder K i * x ^ i

/-- The share of the form `i` among the forms `0` to `n`. -/
noncomputable def share (n : ℕ) (K : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  weight K x i / ∑ j ∈ range (n + 1), weight K x j

/-- The mean number of steps that a molecule has made. -/
noncomputable def meanRung (n : ℕ) (K : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), i * share n K x i

variable {n : ℕ} {K : ℕ → ℝ} {x : ℝ}

theorem ladder_pos (hK : ∀ i, 0 < K i) (i : ℕ) : 0 < ladder K i := prod_pos fun j _ => hK j

theorem weight_zero : weight K x 0 = 1 := by simp [weight, ladder]

theorem weight_succ (i : ℕ) : weight K x (i + 1) = K i * x * weight K x i := by
  simp only [weight, ladder, prod_range_succ, pow_succ]
  ring

theorem weight_nonneg (hK : ∀ i, 0 < K i) (hx : 0 ≤ x) (i : ℕ) : 0 ≤ weight K x i :=
  mul_nonneg (ladder_pos hK i).le (pow_nonneg hx i)

theorem weights_pos (hK : ∀ i, 0 < K i) (hx : 0 ≤ x) : 0 < ∑ j ∈ range (n + 1), weight K x j :=
  sum_pos' (fun i _ => weight_nonneg hK hx i) ⟨0, by simp, by simp [weight_zero]⟩

theorem share_nonneg (hK : ∀ i, 0 < K i) (hx : 0 ≤ x) (i : ℕ) : 0 ≤ share n K x i :=
  div_nonneg (weight_nonneg hK hx i) (weights_pos hK hx).le

/-- The shares of all forms add up to one. -/
theorem sum_share (hK : ∀ i, 0 < K i) (hx : 0 ≤ x) : ∑ i ∈ range (n + 1), share n K x i = 1 := by
  simp only [share]
  rw [← sum_div, div_self (weights_pos hK hx).ne']

/-- One step up multiplies the share by the constant of the step times `x`. -/
theorem share_succ (i : ℕ) : share n K x (i + 1) = K i * x * share n K x i := by
  rw [share, share, weight_succ, mul_div_assoc]

/-- The mean number of steps as a quotient of two sums. -/
theorem meanRung_eq : meanRung n K x =
    (∑ i ∈ range (n + 1), i * weight K x i) / ∑ j ∈ range (n + 1), weight K x j := by
  simp only [meanRung, share]
  rw [sum_div]
  exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

/-- Two forms at two values of `x`: the form with more steps gains when `x` grows. -/
theorem weights_cross (hK : ∀ i, 0 < K i) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {i j : ℕ}
    (hij : j ≤ i) : weight K a i * weight K b j ≤ weight K b i * weight K a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : 0 ≤ b := ha.trans hab
  have h0 : 0 ≤ ladder K (j + k) * ladder K j * (a ^ j * b ^ j) :=
    mul_nonneg (mul_pos (ladder_pos hK _) (ladder_pos hK _)).le (by positivity)
  calc weight K a (j + k) * weight K b j
      = ladder K (j + k) * ladder K j * (a ^ j * b ^ j) * a ^ k := by simp only [weight]; ring
    _ ≤ ladder K (j + k) * ladder K j * (a ^ j * b ^ j) * b ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab k) h0
    _ = weight K b (j + k) * weight K a j := by simp only [weight]; ring

/-- With at least one step on the ladder, the mean number of steps grows with `x`. -/
theorem meanRung_lt (hn : 0 < n) (hK : ∀ i, 0 < K i) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    meanRung n K a < meanRung n K b := by
  have hb : 0 ≤ b := ha.trans hab.le
  rw [meanRung_eq, meanRung_eq, div_lt_div_iff₀ (weights_pos hK ha) (weights_pos hK hb), ← sub_pos]
  -- the difference as a sum over pairs of forms
  set f : ℕ → ℕ → ℝ :=
    fun i j => i * (weight K b i * weight K a j - weight K a i * weight K b j) with hf
  have h1 : (∑ i ∈ range (n + 1), i * weight K b i) * ∑ j ∈ range (n + 1), weight K a j -
      (∑ i ∈ range (n + 1), i * weight K a i) * ∑ j ∈ range (n + 1), weight K b j =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [hf]; ring
  have h2 : 2 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (f i j + f j i) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i), two_mul]
  have h3 (i j : ℕ) : f i j + f j i =
      ((i : ℝ) - j) * (weight K b i * weight K a j - weight K a i * weight K b j) := by
    simp only [hf]
    ring
  have h4 (i j : ℕ) : 0 ≤ f i j + f j i := by
    rw [h3]
    rcases le_total j i with hij | hij
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))
        (sub_nonneg.mpr (weights_cross hK ha hab.le hij))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij)) ?_
      have := weights_cross hK ha hab.le hij
      linarith
  have h5 : 0 < f 1 0 + f 0 1 := by
    rw [h3, weight_zero, weight_zero, weight_succ, weight_succ, weight_zero, weight_zero,
      Nat.cast_one, Nat.cast_zero]
    have := mul_lt_mul_of_pos_left hab (hK 0)
    linarith
  have h7 : 0 < ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (f i j + f j i) :=
    sum_pos' (fun i _ => sum_nonneg fun j _ => h4 i j)
      ⟨1, by simp [hn], sum_pos' (fun j _ => h4 1 j) ⟨0, by simp, h5⟩⟩
  rw [h1]
  linarith

theorem meanRung_nonneg (hK : ∀ i, 0 < K i) (hx : 0 ≤ x) : 0 ≤ meanRung n K x :=
  sum_nonneg fun i _ => mul_nonneg i.cast_nonneg (share_nonneg hK hx i)

theorem meanRung_le (hK : ∀ i, 0 < K i) (hx : 0 ≤ x) : meanRung n K x ≤ n := by
  have h1 : ∑ i ∈ range (n + 1), (i : ℝ) * share n K x i ≤
      ∑ i ∈ range (n + 1), (n : ℝ) * share n K x i := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (share_nonneg hK hx i)
    exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  rwa [← mul_sum, sum_share hK hx, mul_one] at h1

/-- The mean number of steps has no jump. -/
theorem continuousOn_meanRung (hK : ∀ i, 0 < K i) : ContinuousOn (meanRung n K) (Set.Ici 0) := by
  have hw (i : ℕ) : Continuous fun x => weight K x i := continuous_const.mul (continuous_id.pow i)
  have hs : Continuous fun x => ∑ j ∈ range (n + 1), weight K x j :=
    continuous_finsetSum _ fun j _ => hw j
  have hi (i : ℕ) : ContinuousOn (fun x => share n K x i) (Set.Ici 0) :=
    (hw i).continuousOn.div hs.continuousOn fun x hx => (weights_pos hK hx).ne'
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hi i)

end Chemistry3.Ladder
