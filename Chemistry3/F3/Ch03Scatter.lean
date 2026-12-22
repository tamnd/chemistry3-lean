/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F3 Chapter 3: Scatter

This module states and proves the Lean boxes of Chapter 3 of the volume F3.

* The squares of the scatter of independent readings add.
* The mean of `n` readings scatters by the standard deviation divided by the root of `n`.
* The sum of the squares about the mean of the sample has to be divided by one less than `n`.

A reading is a random variable `X i` with a finite mean square. The assumption that carries the
chapter is that no two readings depend on each other, and it stands in each statement. Lean does not
know if the readings of a real balance keep to it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F3

open Finset MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}

/-- **Derivation (the scatter of a sum).** No two of the readings depend on each other. Then the
square of the scatter of their sum is the sum of the squares of their scatters, for any number of
readings and for scatters of different size. -/
@[book "der:sca-sum"]
theorem scatter_sum (h2 : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) :
    Var[∑ i, X i; μ] = ∑ i, Var[X i; μ] :=
  IndepFun.variance_sum (fun i _ => h2 i) fun _ _ _ _ hij => hind hij

/-- The mean of the `n` readings. -/
noncomputable def sampleMean (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (∑ i, X i ω) / n

theorem sampleMean_eq (X : Fin n → Ω → ℝ) :
    sampleMean X = fun ω => (n : ℝ)⁻¹ * (∑ i, X i) ω := by
  funext ω
  rw [sampleMean, Finset.sum_apply, div_eq_inv_mul]

theorem memLp_sampleMean (h2 : ∀ i, MemLp (X i) 2 μ) : MemLp (sampleMean X) 2 μ := by
  rw [sampleMean_eq]
  exact (memLp_finsetSum' _ fun i _ => h2 i).const_mul _

theorem variance_sampleMean {σ : ℝ} (h2 : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (hσ : ∀ i, Var[X i; μ] = σ ^ 2) :
    Var[sampleMean X; μ] = σ ^ 2 / n := by
  rw [sampleMean_eq, variance_const_mul, scatter_sum h2 hind]
  simp only [hσ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp

/-- **Derivation (the scatter of a mean).** Each of the $N$ readings has the standard deviation
$\sigma$, and no two of them depend on each other. Then the mean of the $N$ readings has the
standard deviation $\sigma/\sqrt{N}$. -/
@[book "der:sca-mean-of-many"]
theorem scatter_mean {σ : ℝ} (h0 : 0 ≤ σ) (h2 : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (hσ : ∀ i, Var[X i; μ] = σ ^ 2) :
    √Var[sampleMean X; μ] = σ / √n := by
  rw [variance_sampleMean h2 hind hσ, sqrt_div (sq_nonneg σ), sqrt_sq h0]

theorem integral_sampleMean [IsProbabilityMeasure μ] {m : ℝ} (hn : 0 < n)
    (h2 : ∀ i, MemLp (X i) 2 μ) (hm : ∀ i, ∫ ω, X i ω ∂μ = m) : ∫ ω, sampleMean X ω ∂μ = m := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [sampleMean]
  rw [integral_div, integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
  simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The mean of the square of the distance from any number `w` has two parts: the square of the
distance of the mean from `w`, and the variance. -/
theorem integral_sq_sub [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (w : ℝ) :
    ∫ ω, (Y ω - w) ^ 2 ∂μ = ((∫ ω, Y ω ∂μ) - w) ^ 2 + Var[Y; μ] := by
  have hZ : MemLp (fun ω => Y ω - w) 2 μ := hY.sub (memLp_const w)
  have h1 := variance_eq_sub hZ
  rw [variance_sub_const hY.aestronglyMeasurable w,
    integral_sub (hY.integrable one_le_two) (integrable_const w)] at h1
  simp only [Pi.pow_apply, integral_const, probReal_univ, one_smul] at h1
  linarith

/-- The squares about the mean of the sample are the squares about any number `m`, less `n` times
the square of the distance between the two. -/
theorem sum_sq_sub_sampleMean (hn : 0 < n) (X : Fin n → Ω → ℝ) (m : ℝ) (ω : Ω) :
    ∑ i, (X i ω - sampleMean X ω) ^ 2 =
      ∑ i, (X i ω - m) ^ 2 - n * (sampleMean X ω - m) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : ∑ i, X i ω = n * sampleMean X ω := by
    rw [sampleMean]
    field_simp
  have e (c : ℝ) : ∑ i, (X i ω - c) ^ 2 =
      ∑ i, X i ω ^ 2 - 2 * c * ∑ i, X i ω + n * c ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, e, hs]
  ring

/-- **Derivation (why divide by one less).** Take $N \ge 2$ readings with the same true mean and the
same standard deviation $\sigma$, no two of them dependent on each other. Add the squares of their
distances from their own mean and divide by $N - 1$. On the average this is exactly $\sigma^2$. So
the two values 0 and 1 of the example are not needed: it holds for each spread of the readings. -/
@[book "der:sca-n-minus-one"]
theorem n_minus_one [IsProbabilityMeasure μ] {m σ : ℝ} (hn : 2 ≤ n) (h2 : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (hm : ∀ i, ∫ ω, X i ω ∂μ = m)
    (hσ : ∀ i, Var[X i; μ] = σ ^ 2) :
    ∫ ω, (∑ i, (X i ω - sampleMean X ω) ^ 2) / (n - 1) ∂μ = σ ^ 2 := by
  have hn0 : 0 < n := by omega
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi (i : Fin n) : Integrable (fun ω => (X i ω - m) ^ 2) μ :=
    ((h2 i).sub (memLp_const m)).integrable_sq
  have hM : Integrable (fun ω => (sampleMean X ω - m) ^ 2) μ :=
    ((memLp_sampleMean h2).sub (memLp_const m)).integrable_sq
  simp only [sum_sq_sub_sampleMean hn0 X m]
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ => hi i) (hM.const_mul _),
    integral_finsetSum _ fun i _ => hi i, integral_const_mul,
    integral_sq_sub (memLp_sampleMean h2), integral_sampleMean hn0 h2 hm,
    variance_sampleMean h2 hind hσ]
  simp only [fun i => integral_sq_sub (h2 i) m, hm, hσ, sub_self, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h3 : (n : ℝ) ≠ 0 := by linarith
  have h4 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

end Chemistry3.F3
