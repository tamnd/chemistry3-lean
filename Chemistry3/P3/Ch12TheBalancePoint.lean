/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P3 Chapter 12: The Balance Point

This module states and proves the Lean boxes of Chapter 12 of the volume P3, for ideal gases at one
temperature and one pressure.

* The slope of the Gibbs energy along a reaction is the sum of the numbers times the prices.
* For A ⇌ B there is one lowest point, and its place is known.
* For any number of gases, pure solids and reactions, a mixture in which each reaction has the
  slope zero lies lower than every other mixture that the reactions can reach.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Finset Real

variable {ι ρ σ : Type*} [Fintype ι] [Fintype ρ] [Fintype σ]

/-- The chemical potential of the gas `b` in a mixture with the amounts `n`. The number `μ b` is the
chemical potential of the pure gas at the pressure of the mixture. -/
noncomputable def price (RT : ℝ) (μ n : ι → ℝ) (b : ι) : ℝ :=
  μ b + RT * log (n b / ∑ a, n a)

/-- The Gibbs energy of a mixture of ideal gases with the amounts `n`. -/
noncomputable def gibbs (RT : ℝ) (μ n : ι → ℝ) : ℝ :=
  ∑ b, n b * price RT μ n b

/-! ### The slope along the road -/

/-- **Derivation (the slope of the Gibbs energy along a reaction).** The amounts are
$n_\mathrm{B} = n_{\mathrm{B},0} + \nu_\mathrm{B}\xi$. Where no gas is used up, the slope of the
Gibbs energy with $\xi$ is the sum of $\nu_\mathrm{B}\mu_\mathrm{B}$. The prices change along the
road too, and all these changes together add nothing. -/
@[book "der:ext-slope"]
theorem slope_of_road [Nonempty ι] (RT : ℝ) (μ n₀ ν : ι → ℝ) {ξ : ℝ}
    (hn : ∀ b, 0 < n₀ b + ν b * ξ) :
    HasDerivAt (fun z => gibbs RT μ fun b => n₀ b + ν b * z)
      (∑ b, ν b * price RT μ (fun b => n₀ b + ν b * ξ) b) ξ := by
  set N : ℝ := ∑ b, (n₀ b + ν b * ξ) with hN
  have hN0 : 0 < N := sum_pos (fun b _ => hn b) univ_nonempty
  have h1 (b : ι) : HasDerivAt (fun z => n₀ b + ν b * z) (ν b) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (ν b)).const_add (n₀ b)
  have h2 : HasDerivAt (fun z => ∑ b, (n₀ b + ν b * z)) (∑ b, ν b) ξ :=
    HasDerivAt.fun_sum fun b _ => h1 b
  have h3 (b : ι) : HasDerivAt
      (fun z => (n₀ b + ν b * z) * (μ b + RT * log ((n₀ b + ν b * z) / ∑ a, (n₀ a + ν a * z))))
      (ν b * (μ b + RT * log ((n₀ b + ν b * ξ) / N))
        + RT * (ν b - (n₀ b + ν b * ξ) * (∑ a, ν a) / N)) ξ := by
    have hb := (hn b).ne'
    have h4 := ((h1 b).div h2 hN0.ne').log (div_pos (hn b) hN0).ne'
    refine ((h1 b).mul ((h4.const_mul RT).const_add (μ b))).congr_deriv ?_
    simp only [Pi.div_apply, ← hN]
    field_simp
  have h5 := HasDerivAt.fun_sum (u := univ) fun b _ => h3 b
  refine h5.congr_deriv ?_
  have h6 : ∑ b, RT * (ν b - (n₀ b + ν b * ξ) * (∑ a, ν a) / N) = 0 := by
    rw [← mul_sum, sum_sub_distrib, ← sum_div, ← sum_mul, ← hN, mul_div_cancel_left₀ _ hN0.ne',
      sub_self, mul_zero]
  rw [sum_add_distrib, h6, add_zero]
  rfl

/-! ### One lowest point -/

/-- The rule behind both proofs: `x (ln x - ln y)` is larger than `x - y`, unless `x = y`. -/
theorem sub_lt_mul_log_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < x * (log x - log y) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · have h1 : y / x ≠ 1 := fun h => hne ((div_eq_one_iff_eq h0.ne').mp h).symm
    have h2 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hy h0) h1) h0
    rw [log_div hy.ne' h0.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h0.ne'] at h2
    linarith

/-- The same rule without the condition. -/
theorem sub_le_mul_log_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * (log x - log y) := by
  rcases eq_or_ne x y with h | h
  · simp [h]
  · exact (sub_lt_mul_log_sub hx hy h).le

/-- The Gibbs energy of one mole of A and B, counted from pure A, when the share `x` is B. The
number `d` is the standard Gibbs energy of the reaction. -/
noncomputable def valley (RT d x : ℝ) : ℝ :=
  x * d + RT * (x * log x + (1 - x) * log (1 - x))

/-- **Derivation (there is one lowest point).** For A ⇌ B in an ideal gas the share
$x = K/(1 + K)$ with $K = \mathrm{e}^{-\Delta G^\circ/(RT)}$ lies between 0 and 1, and the Gibbs
energy at every other share, both ends included, is higher. -/
@[book "der:ext-one-minimum"]
theorem one_lowest_point {RT d x : ℝ} (hRT : 0 < RT)
    (hx : x = exp (-d / RT) / (1 + exp (-d / RT))) :
    0 < x ∧ x < 1 ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x → valley RT d x < valley RT d y := by
  set K := exp (-d / RT) with hK
  have hK0 : 0 < K := exp_pos _
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx' : 1 - x = 1 / (1 + K) := by rw [hx]; field_simp; ring
  have hx1 : 0 < 1 - x := by rw [hx']; positivity
  have hd : d = -RT * (log x - log (1 - x)) := by
    have h1 : x / (1 - x) = K := by rw [hx', hx]; field_simp
    rw [← log_div hx0.ne' hx1.ne', h1, hK, log_exp]
    field_simp
  refine ⟨hx0, by linarith, fun y hy hne => ?_⟩
  have h1 := sub_lt_mul_log_sub hy.1 hx0 hne
  have h2 := sub_le_mul_log_sub (sub_nonneg.mpr hy.2) hx1
  have h3 : 0 < y * (log y - log x) + (1 - y) * (log (1 - y) - log (1 - x)) := by linarith
  have h4 : valley RT d y - valley RT d x
      = RT * (y * (log y - log x) + (1 - y) * (log (1 - y) - log (1 - x))) := by
    simp only [valley]
    linear_combination (y - x) * hd
  have h5 := mul_pos hRT h3
  linarith

/-- A sum over the changes of the amounts, sorted by the reactions. -/
theorem sum_change {n m : ι → ℝ} {ν : ρ → ι → ℝ} {ξ : ρ → ℝ}
    (h : ∀ b, m b = n b + ∑ r, ν r b * ξ r) (P : ι → ℝ) :
    ∑ b, (m b - n b) * P b = ∑ r, ξ r * ∑ b, ν r b * P b := by
  simp only [h, add_sub_cancel_left, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun b _ => by ring

/-- **Derivation (two reactions, two slopes, one lowest point).** Any number of ideal gases stand
over any number of pure solids, and any number of reactions can run. In the mixture `n` every
reaction has the slope zero. Then every other gas that the reactions can make from it has a higher
Gibbs energy. The number `w b` counts, in one molecule of the gas `b`, atoms that no reaction
carries into or out of the gas. For steam over carbon these are the atoms of H and of O. -/
@[book "der:ext-two-slopes"]
theorem balance_is_lowest {RT : ℝ} {μ n m w : ι → ℝ} {μs s t : σ → ℝ} {ν : ρ → ι → ℝ}
    {κ : ρ → σ → ℝ} {ξ : ρ → ℝ} (hRT : 0 < RT) (hn : ∀ b, 0 < n b) (hm : ∀ b, 0 ≤ m b)
    (hw : ∀ b, 0 < w b) (hkeep : ∀ r, ∑ b, ν r b * w b = 0)
    (hbal : ∀ r, ∑ b, ν r b * price RT μ n b + ∑ c, κ r c * μs c = 0)
    (hgas : ∀ b, m b = n b + ∑ r, ν r b * ξ r) (hsolid : ∀ c, t c = s c + ∑ r, κ r c * ξ r)
    (hne : m ≠ n) :
    gibbs RT μ n + ∑ c, s c * μs c < gibbs RT μ m + ∑ c, t c * μs c := by
  obtain ⟨b₀, -⟩ := Function.ne_iff.mp hne
  have huniv : (univ : Finset ι).Nonempty := ⟨b₀, mem_univ b₀⟩
  -- the atoms that stay in the gas
  have hatoms : ∑ b, m b * w b = ∑ b, n b * w b := by
    have h1 := sum_change hgas w
    simp only [hkeep, mul_zero, sum_const_zero, sub_mul, sum_sub_distrib] at h1
    linarith
  have hatoms0 : 0 < ∑ b, n b * w b := sum_pos (fun b _ => mul_pos (hn b) (hw b)) huniv
  set N : ℝ := ∑ b, n b with hN
  set M : ℝ := ∑ b, m b with hM
  have hN0 : 0 < N := sum_pos (fun b _ => hn b) huniv
  have hM0 : 0 < M := by
    refine (sum_nonneg fun b _ => hm b).lt_of_ne fun h => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun b _ => hm b).mp h.symm
    have h2 : ∑ b, m b * w b = 0 := sum_eq_zero fun b hb => by rw [h1 b hb, zero_mul]
    linarith
  -- the shares differ for one gas at least
  obtain ⟨b₁, hb₁⟩ : ∃ b, m b / M ≠ n b / N := by
    by_contra hcon
    push Not at hcon
    have h1 (b : ι) : m b = M / N * n b := by
      have := hcon b
      field_simp at this ⊢
      linarith
    have h2 : M / N * ∑ b, n b * w b = 1 * ∑ b, n b * w b := by
      rw [one_mul, mul_sum, ← hatoms]
      exact sum_congr rfl fun b _ => by rw [h1 b, mul_assoc]
    have h3 : M / N = 1 := mul_right_cancel₀ hatoms0.ne' h2
    exact hne (funext fun b => by rw [h1 b, h3, one_mul])
  have hshare : 0 < ∑ b, m b / M * (log (m b / M) - log (n b / N)) := by
    have h1 : ∑ b, (m b / M - n b / N) = 0 := by
      rw [sum_sub_distrib, ← sum_div, ← sum_div, ← hN, ← hM, div_self hM0.ne', div_self hN0.ne',
        sub_self]
    rw [← h1]
    exact sum_lt_sum
      (fun b _ => sub_le_mul_log_sub (div_nonneg (hm b) hM0.le) (div_pos (hn b) hN0))
      ⟨b₁, mem_univ _,
        sub_lt_mul_log_sub (div_nonneg (hm b₁) hM0.le) (div_pos (hn b₁) hN0) hb₁⟩
  -- the steps along the reactions cost nothing at the prices of `n`
  have hcross : ∑ b, (m b - n b) * price RT μ n b + ∑ c, (t c - s c) * μs c = 0 := by
    rw [sum_change hgas, sum_change hsolid, ← sum_add_distrib]
    exact sum_eq_zero fun r _ => by rw [← mul_add, hbal r, mul_zero]
  have hgap : gibbs RT μ m - ∑ b, m b * price RT μ n b
      = RT * M * ∑ b, m b / M * (log (m b / M) - log (n b / N)) := by
    simp only [gibbs, price]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← hN, ← hM]
    field_simp
    ring
  have hpos := mul_pos (mul_pos hRT hM0) hshare
  simp only [sub_mul, sum_sub_distrib] at hcross
  have hdef : gibbs RT μ n = ∑ b, n b * price RT μ n b := rfl
  linarith

end Chemistry3.P3
