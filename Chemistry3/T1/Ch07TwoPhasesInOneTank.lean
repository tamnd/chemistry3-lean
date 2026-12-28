/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Chemistry3.Core

/-!
# T1 Chapter 7: Two Phases in One Tank

The equation of the split. A feed becomes vapour and liquid in one tank, and each substance has a
fixed ratio of its shares in the two. These ratios go in as numbers above zero.
-/

namespace Chemistry3.T1

open Finset Set

variable {S : Type*} [Fintype S]

/-- The left side of the equation of the split, for the share `β` of the feed that becomes
vapour. -/
noncomputable def splitSum (z K : S → ℝ) (β : ℝ) : ℝ :=
  ∑ J, z J * (K J - 1) / (1 + β * (K J - 1))

theorem split_below_pos {k β : ℝ} (hk : 0 < k) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    0 < 1 + β * (k - 1) := by
  rcases h1.lt_or_eq with h | rfl
  · nlinarith [mul_nonneg h0 hk.le]
  · linarith

variable {z K : S → ℝ}

/-- **Theorem (the equation of the split), where it comes from.** The vapour has the shares `y` and
the liquid the shares `x`, with $y_J = K_J x_J$. All ratios are above zero, and `β` lies from 0 to
1. Each substance of the feed is in one of the two: $z_J = βy_J + (1 - β)x_J$. The shares of the
vapour add up to the same number as the shares of the liquid. Then `β` satisfies the equation. -/
@[book "thm:fls-split"]
theorem split_eq {x y : S → ℝ} {β : ℝ} (hK : ∀ J, 0 < K J) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hy : ∀ J, y J = K J * x J) (hz : ∀ J, z J = β * y J + (1 - β) * x J)
    (hs : ∑ J, y J = ∑ J, x J) : splitSum z K β = 0 := by
  have e : ∀ J, z J * (K J - 1) / (1 + β * (K J - 1)) = y J - x J := by
    intro J
    rw [div_eq_iff (split_below_pos (hK J) h0 h1).ne', hz, hy]
    ring
  rw [splitSum, sum_congr rfl fun J _ => e J, sum_sub_distrib, hs, sub_self]

/-- **Theorem (the equation of the split), the left side falls.** It falls all the way from 0 to 1.
All ratios are above zero, the shares of the feed are not below zero, and one substance with a share
above zero has a ratio other than 1. -/
@[book "thm:fls-split"]
theorem split_falls (hK : ∀ J, 0 < K J) (hz : ∀ J, 0 ≤ z J) (hJ : ∃ J, 0 < z J ∧ K J ≠ 1) :
    StrictAntiOn (splitSum z K) (Icc 0 1) := by
  intro β hβ γ hγ hlt
  have e : ∀ J, z J * (K J - 1) / (1 + β * (K J - 1)) - z J * (K J - 1) / (1 + γ * (K J - 1)) =
      z J * (K J - 1) ^ 2 * (γ - β) / ((1 + β * (K J - 1)) * (1 + γ * (K J - 1))) := by
    intro J
    rw [div_sub_div _ _ (split_below_pos (hK J) hβ.1 hβ.2).ne'
      (split_below_pos (hK J) hγ.1 hγ.2).ne']
    congr 1
    ring
  have d : ∀ J, 0 < (1 + β * (K J - 1)) * (1 + γ * (K J - 1)) := fun J =>
    mul_pos (split_below_pos (hK J) hβ.1 hβ.2) (split_below_pos (hK J) hγ.1 hγ.2)
  have hg : 0 < γ - β := sub_pos.mpr hlt
  obtain ⟨J, hzJ, hKJ⟩ := hJ
  refine sum_lt_sum (fun J _ => ?_) ⟨J, mem_univ J, ?_⟩
  · rw [← sub_nonneg, e]
    exact div_nonneg (mul_nonneg (mul_nonneg (hz J) (sq_nonneg _)) hg.le) (d J).le
  · rw [← sub_pos, e]
    exact div_pos (mul_pos (mul_pos hzJ (sq_pos_of_ne_zero (sub_ne_zero.mpr hKJ))) hg) (d J)

/-- **Theorem (the equation of the split), how many answers.** All ratios are above zero, no share
of the feed is below zero, and one substance with a share above zero has a ratio other than 1.
There is at most one answer from 0 to 1. There is one exactly when the left side is not below zero
at 0 and not above zero at 1. -/
@[book "thm:fls-split"]
theorem one_split (hK : ∀ J, 0 < K J) (hz : ∀ J, 0 ≤ z J) (hJ : ∃ J, 0 < z J ∧ K J ≠ 1) :
    (∀ β ∈ Icc (0 : ℝ) 1, ∀ γ ∈ Icc (0 : ℝ) 1, splitSum z K β = 0 → splitSum z K γ = 0 → β = γ) ∧
      ((∃ β ∈ Icc (0 : ℝ) 1, splitSum z K β = 0) ↔ 0 ≤ splitSum z K 0 ∧ splitSum z K 1 ≤ 0) := by
  have f := split_falls hK hz hJ
  refine ⟨fun β hβ γ hγ e1 e2 => f.injOn hβ hγ (e1.trans e2.symm), ?_, ?_⟩
  · rintro ⟨β, hβ, e⟩
    exact ⟨e.symm.le.trans (f.antitoneOn (left_mem_Icc.mpr zero_le_one) hβ hβ.1),
      (f.antitoneOn hβ (right_mem_Icc.mpr zero_le_one) hβ.2).trans e.le⟩
  · rintro ⟨a, b⟩
    have c : ContinuousOn (splitSum z K) (Icc 0 1) := by
      refine continuousOn_finsetSum _ fun J _ => ?_
      have g : ContinuousOn (fun β : ℝ => 1 + β * (K J - 1)) (Icc 0 1) := by fun_prop
      exact continuousOn_const.div g fun β hβ => (split_below_pos (hK J) hβ.1 hβ.2).ne'
    exact intermediate_value_Icc' zero_le_one c ⟨b, a⟩

/-- The left side at the two ends, for shares that add up to 1. At 0 it is zero at the first bubble,
and at 1 it is zero at the last drop. -/
theorem split_ends (hK : ∀ J, 0 < K J) (h1 : ∑ J, z J = 1) :
    splitSum z K 0 = ∑ J, z J * K J - 1 ∧ splitSum z K 1 = 1 - ∑ J, z J / K J := by
  constructor
  · have e : ∑ J, z J * K J - 1 = ∑ J, (z J * K J - z J) := by rw [sum_sub_distrib, h1]
    rw [e]
    refine sum_congr rfl fun J _ => ?_
    rw [zero_mul, add_zero, div_one, mul_sub, mul_one]
  · have e : 1 - ∑ J, z J / K J = ∑ J, (z J - z J / K J) := by rw [sum_sub_distrib, h1]
    rw [e]
    refine sum_congr rfl fun J _ => ?_
    have := (hK J).ne'
    rw [one_mul, add_sub_cancel, mul_sub, mul_one, sub_div, mul_div_cancel_right₀ _ this]

end Chemistry3.T1
