/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# S13 Chapter 4: Atoms on a Scale

This module states and proves the Lean boxes of Chapter 4 of the volume S13.

* The mean mass of the atoms of an element lies between the lightest and the heaviest isotope.
* With two isotopes the mean gives the shares, and there is one answer.
* With three isotopes there are always other mixtures with the same mean.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.S13

open Finset

/-- **Law (the mean mass of the atoms of an element).** The masses are $m_i$, the shares $x_i$ are
positive and add up to 1, and not all masses are equal. Then one isotope is lighter than the mean
and one is heavier. -/
@[book "law:iso-weighted-mean"]
theorem mean_between_masses {ι : Type*} [Fintype ι] {x m : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hx1 : ∑ i, x i = 1) (hm : ∃ i j, m i ≠ m j) :
    (∃ i, m i < ∑ j, x j * m j) ∧ ∃ i, ∑ j, x j * m j < m i := by
  obtain ⟨a, b, hab⟩ := hm
  have h0 : ∑ i, x i * (m i - ∑ j, x j * m j) = 0 := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hx1, one_mul, sub_self]
  constructor
  · by_contra hcon
    have h1 : ∀ i ∈ univ, 0 ≤ x i * (m i - ∑ j, x j * m j) := fun i _ =>
      mul_nonneg (hx i).le (sub_nonneg.mpr (not_lt.mp fun h => hcon ⟨i, h⟩))
    have h2 (i : ι) : m i = ∑ j, x j * m j :=
      sub_eq_zero.mp (((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg h1).mp h0 i
        (mem_univ i))).resolve_left (hx i).ne'))
    exact hab ((h2 a).trans (h2 b).symm)
  · by_contra hcon
    have h1 : ∀ i ∈ univ, x i * (m i - ∑ j, x j * m j) ≤ 0 := fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hx i).le
        (sub_nonpos.mpr (not_lt.mp fun h => hcon ⟨i, h⟩))
    have h2 (i : ι) : m i = ∑ j, x j * m j :=
      sub_eq_zero.mp (((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos h1).mp h0 i
        (mem_univ i))).resolve_left (hx i).ne'))
    exact hab ((h2 a).trans (h2 b).symm)

/-- **Law (the mean mass of the atoms of an element), the way back.** An element has two isotopes
with different masses $m_1$ and $m_2$. The shares $x_1$ and $x_2$ add up to 1 and give the mean $M$
in just one case: $x_2$ is the way from $m_1$ to $M$, divided by the way from $m_1$ to $m_2$. -/
@[book "law:iso-weighted-mean"]
theorem share_from_mean {m₁ m₂ M : ℝ} (hm : m₁ ≠ m₂) (x₁ x₂ : ℝ) :
    (x₁ + x₂ = 1 ∧ x₁ * m₁ + x₂ * m₂ = M) ↔
      (x₁ = 1 - x₂ ∧ x₂ = (M - m₁) / (m₂ - m₁)) := by
  have h : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm.symm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff h]
    linear_combination h2 - m₁ * h1
  · rintro ⟨h1, h2⟩
    rw [eq_div_iff h] at h2
    exact ⟨by linarith, by linear_combination m₁ * h1 + h2⟩

theorem still_positive {x δ D d : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hd : |d| < D) :
    0 < x + δ / D * d := by
  have hD : 0 < D := (abs_nonneg d).trans_lt hd
  have h1 : 0 < δ / D := div_pos hδ hD
  have h2 : δ / D * D = δ := div_mul_cancel₀ δ hD.ne'
  have h3 := mul_lt_mul_of_pos_left ((neg_lt_neg hd).trans_le (neg_abs_le d)) h1
  linarith

/-- **Law (the mean mass of the atoms of an element), the way back is lost.** An element has three
isotopes, and the last two have different masses. For each mixture there is another one with the same mean. -/
@[book "law:iso-weighted-mean"]
theorem three_isotopes {m₁ m₂ m₃ x₁ x₂ x₃ : ℝ} (hm : m₂ ≠ m₃) (h₁ : 0 < x₁) (h₂ : 0 < x₂)
    (h₃ : 0 < x₃) (hx : x₁ + x₂ + x₃ = 1) :
    ∃ y₁ y₂ y₃ : ℝ, 0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧ y₁ + y₂ + y₃ = 1 ∧ y₁ ≠ x₁ ∧
      y₁ * m₁ + y₂ * m₂ + y₃ * m₃ = x₁ * m₁ + x₂ * m₂ + x₃ * m₃ := by
  let δ := min x₁ (min x₂ x₃)
  let D := 1 + |m₂ - m₃| + |m₃ - m₁| + |m₁ - m₂|
  have hδ : 0 < δ := lt_min h₁ (lt_min h₂ h₃)
  have a1 := abs_nonneg (m₂ - m₃)
  have a2 := abs_nonneg (m₃ - m₁)
  have a3 := abs_nonneg (m₁ - m₂)
  have b1 : |m₂ - m₃| < D := by change _ < 1 + _ + _ + _; linarith
  have b2 : |m₃ - m₁| < D := by change _ < 1 + _ + _ + _; linarith
  have b3 : |m₁ - m₂| < D := by change _ < 1 + _ + _ + _; linarith
  have hD : 0 < D := a1.trans_lt b1
  refine ⟨x₁ + δ / D * (m₂ - m₃), x₂ + δ / D * (m₃ - m₁), x₃ + δ / D * (m₁ - m₂),
    still_positive hδ (min_le_left _ _) b1,
    still_positive hδ ((min_le_right _ _).trans (min_le_left _ _)) b2,
    still_positive hδ ((min_le_right _ _).trans (min_le_right _ _)) b3, ?_, ?_, ?_⟩
  · linear_combination hx
  · exact fun h => mul_ne_zero (div_pos hδ hD).ne' (sub_ne_zero.mpr hm) (add_eq_left.mp h)
  · ring

end Chemistry3.S13
