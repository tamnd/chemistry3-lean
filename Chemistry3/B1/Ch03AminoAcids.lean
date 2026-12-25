/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Chemistry3.Core

/-!
# B1 Chapter 3: Amino Acids

The mean charge of a molecule with groups that take or give protons. Each group follows its own
balance, and the groups do not disturb each other. This is the input. Lean checks that the charge
falls with the pH, so that it is zero at one pH at most, and that it is zero at exactly one pH when
there are groups of both kinds.
-/

namespace Chemistry3.B1

open Real Finset Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean charge at the pH `x`. A group `i` that is positive with its proton has the value
`a i`, and a group `k` that is negative without its proton has the value `b k`. -/
noncomputable def meanCharge (a : ι → ℝ) (b : κ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, 1 / (1 + (10 : ℝ) ^ (x - a i)) - ∑ k, 1 / (1 + (10 : ℝ) ^ (b k - x))

theorem share_pos (y : ℝ) : 0 < 1 / (1 + (10 : ℝ) ^ y) := by positivity

theorem share_falls {y z : ℝ} (h : y < z) :
    1 / (1 + (10 : ℝ) ^ z) < 1 / (1 + (10 : ℝ) ^ y) :=
  one_div_lt_one_div_of_lt (by positivity)
    (by linarith [rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) h])

variable (a : ι → ℝ) (b : κ → ℝ)

/-- **Derivation (at most one point of zero charge), the curve falls.** With at least one group the
charge gets smaller at each step to a higher pH. -/
@[book "der:ami-one-point"]
theorem charge_falls (h : Nonempty ι ∨ Nonempty κ) : StrictAnti (meanCharge a b) := by
  intro x y hxy
  have p1 : ∀ i, 1 / (1 + (10 : ℝ) ^ (y - a i)) < 1 / (1 + (10 : ℝ) ^ (x - a i)) :=
    fun i => share_falls (by linarith)
  have p2 : ∀ k, 1 / (1 + (10 : ℝ) ^ (b k - x)) < 1 / (1 + (10 : ℝ) ^ (b k - y)) :=
    fun k => share_falls (by linarith)
  have s1 := sum_le_sum fun i (_ : i ∈ univ) => (p1 i).le
  have s2 := sum_le_sum fun k (_ : k ∈ univ) => (p2 k).le
  unfold meanCharge
  rcases h with h | h
  · linarith [sum_lt_sum_of_nonempty (univ_nonempty (α := ι)) fun i _ => p1 i]
  · linarith [sum_lt_sum_of_nonempty (univ_nonempty (α := κ)) fun k _ => p2 k]

theorem share_low : Tendsto (fun y : ℝ => 1 / (1 + (10 : ℝ) ^ y)) atBot (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => (10 : ℝ) ^ y) atBot (𝓝 0) :=
    tendsto_rpow_atBot_of_base_gt_one 10 (by norm_num)
  simpa using (h.const_add 1).inv₀ (by norm_num)

theorem share_high : Tendsto (fun y : ℝ => 1 / (1 + (10 : ℝ) ^ y)) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => (10 : ℝ) ^ y) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one 10 (by norm_num)
  have k := (tendsto_atTop_add_const_left _ 1 h).inv_tendsto_atTop
  simp only [one_div]
  exact k

/-- **Derivation (at most one point of zero charge).** With at least one group the charge is zero
at one pH at most. With at least one group of each kind there is exactly one such pH. -/
@[book "der:ami-one-point"]
theorem one_point :
    ((Nonempty ι ∨ Nonempty κ) →
      ∀ x y, meanCharge a b x = 0 → meanCharge a b y = 0 → x = y) ∧
    (Nonempty ι → Nonempty κ → ∃! x, meanCharge a b x = 0) := by
  have inj : (Nonempty ι ∨ Nonempty κ) →
      ∀ x y, meanCharge a b x = 0 → meanCharge a b y = 0 → x = y :=
    fun h x y hx hy => (charge_falls a b h).injective (hx.trans hy.symm)
  refine ⟨inj, fun h1 h2 => ?_⟩
  have hc : Continuous (meanCharge a b) := by
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    have p : ∀ y : ℝ, 1 + (10 : ℝ) ^ y ≠ 0 := fun y => by positivity
    have c1 : ∀ i, Continuous fun x : ℝ => 1 / (1 + (10 : ℝ) ^ (x - a i)) := fun i =>
      continuous_const.div (continuous_const.add
        (continuous_const.rpow (by fun_prop) fun _ => Or.inl h10)) fun _ => p _
    have c2 : ∀ k, Continuous fun x : ℝ => 1 / (1 + (10 : ℝ) ^ (b k - x)) := fun k =>
      continuous_const.div (continuous_const.add
        (continuous_const.rpow (by fun_prop) fun _ => Or.inl h10)) fun _ => p _
    exact (continuous_finsetSum _ fun i _ => c1 i).sub (continuous_finsetSum _ fun k _ => c2 k)
  have low : Tendsto (meanCharge a b) atBot (𝓝 (∑ _i : ι, (1 : ℝ) - ∑ _k : κ, (0 : ℝ))) := by
    refine (tendsto_finsetSum _ fun i _ => ?_).sub (tendsto_finsetSum _ fun k _ => ?_)
    · exact share_low.comp (tendsto_atBot_add_const_right _ (-(a i)) tendsto_id)
    · exact share_high.comp (tendsto_atTop_add_const_left _ (b k) tendsto_neg_atBot_atTop)
  have high : Tendsto (meanCharge a b) atTop (𝓝 (∑ _i : ι, (0 : ℝ) - ∑ _k : κ, (1 : ℝ))) := by
    refine (tendsto_finsetSum _ fun i _ => ?_).sub (tendsto_finsetSum _ fun k _ => ?_)
    · exact share_high.comp (tendsto_atTop_add_const_right _ (-(a i)) tendsto_id)
    · exact share_low.comp (tendsto_atBot_add_const_left _ (b k) tendsto_neg_atTop_atBot)
  have l0 : 0 < ∑ _i : ι, (1 : ℝ) - ∑ _k : κ, (0 : ℝ) := by
    simpa using Fintype.card_pos (α := ι)
  have h0 : ∑ _i : ι, (0 : ℝ) - ∑ _k : κ, (1 : ℝ) < 0 := by
    simpa using Fintype.card_pos (α := κ)
  obtain ⟨u, hu⟩ := (low.eventually (lt_mem_nhds l0)).exists
  obtain ⟨v, hv⟩ := (high.eventually (gt_mem_nhds h0)).exists
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨v, hv.le⟩ ⟨u, hu.le⟩
  exact ⟨x, hx, fun y hy => inj (Or.inl h1) y x hy hx⟩

/-- With plus groups alone the charge is above zero at each pH, so there is no point of zero
charge. With minus groups alone it is below zero at each pH. -/
theorem no_point [IsEmpty κ] [Nonempty ι] (x : ℝ) :
    0 < meanCharge a b x ∧ meanCharge b a x < 0 := by
  have h := sum_pos (fun i (_ : i ∈ univ) => share_pos (x - a i)) univ_nonempty
  have h' := sum_pos (fun i (_ : i ∈ univ) => share_pos (a i - x)) univ_nonempty
  simp only [meanCharge, univ_eq_empty, sum_empty, sub_zero, zero_sub]
  exact ⟨h, neg_neg_of_pos h'⟩

end Chemistry3.B1
