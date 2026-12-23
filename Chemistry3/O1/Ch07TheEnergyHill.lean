/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# O1 Chapter 7: The Energy Hill

This module states and proves the Lean boxes of Chapter 7 of the volume O1.

* The ratio of two products from one start depends only on the difference of the two passes.
* The waiting times of two passes in a row add, and both are counted from the start.
* Where the pass between two equal parabolas lies, and how high it is.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.O1

open Real Set

/-- The constant of one hill with the height `G`: the number of tries `A` times the part of the
tries with enough energy. -/
noncomputable def hillConstant (A RT G : ℝ) : ℝ := A * exp (-G / RT)

/-- **Derivation (two hills from one valley).** Both ways start in the same valley and have the same
number of tries. Then the ratio of the constants depends only on the difference of the heights. -/
@[book "der:hil-ratio-from-difference"]
theorem ratio_from_hills {A RT GB GC : ℝ} (hA : A ≠ 0) :
    hillConstant A RT GB / hillConstant A RT GC = exp ((GC - GB) / RT) := by
  rw [hillConstant, hillConstant, mul_div_mul_left _ _ hA, ← exp_sub]
  congr 1
  ring

/-- **Derivation (two hills from one valley), the order.** The product over the lower pass is made
faster, at each temperature above zero. -/
@[book "der:hil-ratio-from-difference"]
theorem lower_hill_is_faster {A RT GB GC : ℝ} (hA : 0 < A) (hRT : 0 < RT) (h : GB < GC) :
    hillConstant A RT GC < hillConstant A RT GB :=
  mul_lt_mul_of_pos_left (exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) hRT)) hA

/-- **Derivation (two hills from one valley), the amounts.** The start `S` changes in any way with
the time, and both products are made from it, each with its own constant. At the time zero there is
no product. Then at each later time the two amounts stand in the ratio of the constants. -/
@[book "der:hil-ratio-from-difference"]
theorem amounts_from_hills {A RT GB GC t : ℝ} {S B C : ℝ → ℝ} (ht : 0 ≤ t)
    (hB : ∀ s ∈ Icc 0 t, HasDerivAt B (hillConstant A RT GB * S s) s)
    (hC : ∀ s ∈ Icc 0 t, HasDerivAt C (hillConstant A RT GC * S s) s)
    (hB0 : B 0 = 0) (hC0 : C 0 = 0) : B t = exp ((GC - GB) / RT) * C t := by
  have hk : hillConstant A RT GB = exp ((GC - GB) / RT) * hillConstant A RT GC := by
    rw [hillConstant, hillConstant, mul_left_comm, ← exp_add]
    congr 2
    ring
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => B s - exp ((GC - GB) / RT) * C s) 0 s := by
    intro s hs
    refine ((hB s hs).sub ((hC s hs).const_mul (exp ((GC - GB) / RT)))).congr_deriv ?_
    rw [hk]
    ring
  have h := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  simp only [hB0, hC0, mul_zero, sub_zero] at h
  linarith

/-- **Derivation (both hills are counted from the start).** The intermediate does not pile up:
$k_1[\mathrm{S}] = (k_{-1} + k_2)[\mathrm{I}]$. The passes have the heights $G_1$ and $G_2$
above the start, and the valley between them has the height $G_\mathrm{I}$. Then the rate is
$k[\mathrm{S}]$ with $\frac{1}{k} = \frac{1}{k(G_1)} + \frac{1}{k(G_2)}$. The height of the
valley is not in it. -/
@[book "der:hil-heights-add"]
theorem waits_add {A RT G₁ G₂ GI S I k₁ k₁' k₂ : ℝ} (hA : 0 < A) (h₁ : k₁ = hillConstant A RT G₁)
    (h₁' : k₁' = hillConstant A RT (G₁ - GI)) (h₂ : k₂ = hillConstant A RT (G₂ - GI))
    (hI : k₁ * S = (k₁' + k₂) * I) :
    k₂ * I = (1 / hillConstant A RT G₁ + 1 / hillConstant A RT G₂)⁻¹ * S := by
  have hpos (G : ℝ) : 0 < hillConstant A RT G := mul_pos hA (exp_pos _)
  -- the depth of the valley drops out
  have h3 : k₁ * k₂ = k₁' * hillConstant A RT G₂ := by
    rw [h₁, h₁', h₂]
    simp only [hillConstant]
    have h4 : exp (-G₁ / RT) * exp (-(G₂ - GI) / RT) = exp (-(G₁ - GI) / RT) * exp (-G₂ / RT) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    linear_combination A ^ 2 * h4
  have p1 : 0 < k₁ := h₁ ▸ hpos _
  have p1' : 0 < k₁' := h₁' ▸ hpos _
  have p2 : 0 < k₂ := h₂ ▸ hpos _
  have pg := hpos G₂
  rw [← h₁]
  have h5 : (1 / k₁ + 1 / hillConstant A RT G₂)⁻¹ =
      k₁ * hillConstant A RT G₂ / (k₁ + hillConstant A RT G₂) := by
    field_simp
    ring
  rw [h5, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  have h6 : (k₁' + k₂) * (k₂ * I * (k₁ + hillConstant A RT G₂)) =
      (k₁' + k₂) * (k₁ * hillConstant A RT G₂ * S) := by
    linear_combination (-(k₂ * (k₁ + hillConstant A RT G₂))) * hI + k₁ * S * h3
  exact mul_left_cancel₀ (by positivity) h6

/-- **Derivation (where the pass lies).** Two equal parabolas with the steepness $4E_0$, the second
one with its foot $\Delta$ higher. They cross at one place and no other, and there the height is
$E_0\left(1 + \frac{\Delta}{4E_0}\right)^2$. -/
@[book "der:hil-early-or-late"]
theorem place_of_the_pass {E₀ Δ x : ℝ} (hE : 0 < E₀) :
    (4 * E₀ * x ^ 2 = 4 * E₀ * (1 - x) ^ 2 + Δ ↔ x = 1 / 2 + Δ / (8 * E₀)) ∧
      4 * E₀ * (1 / 2 + Δ / (8 * E₀)) ^ 2 = E₀ * (1 + Δ / (4 * E₀)) ^ 2 := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h1 : 8 * E₀ * x = 4 * E₀ + Δ := by linear_combination h
    field_simp
    linarith
  · rw [h]
    field_simp
    ring
  · field_simp
    ring

/-- **Derivation (where the pass lies), early or late.** The pass lies after the middle exactly when
the end is higher than the start, and before the end exactly when $\Delta < 4E_0$. -/
@[book "der:hil-early-or-late"]
theorem late_iff_uphill {E₀ Δ : ℝ} (hE : 0 < E₀) :
    (1 / 2 < 1 / 2 + Δ / (8 * E₀) ↔ 0 < Δ) ∧ (1 / 2 + Δ / (8 * E₀) < 1 ↔ Δ < 4 * E₀) := by
  have h8 : 0 < 8 * E₀ := by linarith
  constructor
  · rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right h8]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ h8]
    constructor <;> intro h <;> linarith

end Chemistry3.O1
