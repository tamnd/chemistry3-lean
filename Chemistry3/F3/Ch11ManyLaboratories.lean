/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum
import Chemistry3.F3.Ch03Scatter
import Chemistry3.F3.Ch09ALineThroughPoints

/-!
# F3 Chapter 11: Many Laboratories

This module states and proves the Lean boxes of Chapter 11 of the volume F3.

* The scatter of the means of many laboratories, and the scatter of one single result.
* The scatter of the difference of two results, and what it means when the errors follow the bell.
* The best weights for several values of one thing, and the uncertainty of the common value.

That two errors do not depend on each other is an assumption. Lean does the squares.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F3

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Inside and between -/

/-- **Derivation (the two parts of a trial).** Each result is the true value $t$, plus the error $L$
of the laboratory, plus the error $E_j$ of this one repeat. No two of these errors depend on each
other. Then the mean of $N$ results of one laboratory has the square $s_L^2 + s_r^2/N$. -/
@[book "der:man-two-parts"]
theorem scatter_of_means [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {L : Ω → ℝ}
    {E : Fin N → Ω → ℝ} {t sL sr : ℝ} (hL : MemLp L 2 μ) (hE : ∀ j, MemLp (E j) 2 μ)
    (hLE : ∀ j, L ⟂ᵢ[μ] E j) (hEE : Pairwise fun i j => E i ⟂ᵢ[μ] E j)
    (hsL : Var[L; μ] = sL ^ 2) (hsr : ∀ j, Var[E j; μ] = sr ^ 2) :
    Var[sampleMean fun j ω => t + L ω + E j ω; μ] = sL ^ 2 + sr ^ 2 / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : 1 / (N : ℝ) * N = 1 := one_div_mul_cancel hN'
  let Z : Option (Fin N) → Ω → ℝ := fun o => o.elim L E
  let c : Option (Fin N) → ℝ := fun o => o.elim 1 fun _ => 1 / N
  have hZ : ∀ o, MemLp (Z o) 2 μ := fun o => by
    cases o with
    | none => exact hL
    | some j => exact hE j
  have hind : Pairwise fun i j => Z i ⟂ᵢ[μ] Z j := fun i j hij => by
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some j => exact hLE j
    | some i =>
      cases j with
      | none => exact (hLE i).symm
      | some j => exact hEE fun h => hij (congrArg some h)
  have e : (sampleMean fun j ω => t + L ω + E j ω) = fun ω => t + ∑ o, c o * Z o ω := by
    funext ω
    rw [Fintype.sum_option]
    change (∑ j, (t + L ω + E j ω)) / (N : ℝ) = t + (1 * L ω + ∑ j, 1 / (N : ℝ) * E j ω)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_iff hN']
    linear_combination (-∑ j, E j ω) * h1
  have hm : MemLp (fun ω => ∑ o, c o * Z o ω) 2 μ :=
    memLp_finsetSum _ fun o _ => (hZ o).const_mul (c o)
  rw [e, variance_const_add hm.aestronglyMeasurable, variance_sum_votes hZ hind,
    Fintype.sum_option]
  change 1 ^ 2 * Var[L; μ] + ∑ j, (1 / (N : ℝ)) ^ 2 * Var[E j; μ] = _
  simp only [hsL, hsr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (sr ^ 2 * (1 / (N : ℝ))) * h1

/-- **Derivation (the two parts of a trial), step 4.** One single result from a laboratory that you
know nothing about has one error of each kind. -/
@[book "der:man-two-parts"]
theorem scatter_of_one [IsProbabilityMeasure μ] {L E : Ω → ℝ} {t sL sr : ℝ} (hL : MemLp L 2 μ)
    (hE : MemLp E 2 μ) (hLE : L ⟂ᵢ[μ] E) (hsL : Var[L; μ] = sL ^ 2) (hsr : Var[E; μ] = sr ^ 2) :
    Var[fun ω => t + L ω + E ω; μ] = sL ^ 2 + sr ^ 2 := by
  have e : (fun ω => t + L ω + E ω) = fun ω => t + (L + E) ω := by
    funext ω
    rw [Pi.add_apply, add_assoc]
  rw [e, variance_const_add (hL.add hE).aestronglyMeasurable, variance_add hL hE,
    hLE.covariance_eq_zero hL hE, hsL, hsr, mul_zero, add_zero]

/-! ### How far may two results lie apart? -/

/-- **Derivation (how far may two results lie apart?), step 1.** Two results have the same standard
deviation $s$ and do not depend on each other. Their difference has the standard deviation
$\sqrt{2}\,s$. -/
@[book "der:man-limit"]
theorem scatter_of_difference [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {s : ℝ} (h0 : 0 ≤ s)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : X ⟂ᵢ[μ] Y) (hsX : Var[X; μ] = s ^ 2)
    (hsY : Var[Y; μ] = s ^ 2) : √Var[fun ω => X ω - Y ω; μ] = √2 * s := by
  have e : s ^ 2 - 2 * 0 + s ^ 2 = 2 * s ^ 2 := by ring
  rw [variance_fun_sub hX hY, hXY.covariance_eq_zero hX hY, hsX, hsY, e, sqrt_mul zero_le_two,
    sqrt_sq h0]

/-- **Derivation (how far may two results lie apart?), steps 2 and 3.** Two results follow the same
bell with the standard deviation $s$ and do not depend on each other. Then the share of the pairs
that lie closer together than $k\sqrt{2}\,s$ is the share of the standard bell within $k$ standard
deviations of its middle. The middle and the $s$ of the two results do not count. -/
@[book "der:man-limit"]
theorem share_of_pairs {X Y : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : HasLaw X (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) μ)
    (hY : HasLaw Y (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) μ) (hXY : X ⟂ᵢ[μ] Y) (k : ℝ) :
    μ.real {ω | |X ω - Y ω| ≤ k * (√2 * s)} = (gaussianReal 0 1).real {z | |z| ≤ k} := by
  have hc : 0 < √2 * s := by positivity
  have hc2 : (√2 * s) ^ 2 = s ^ 2 + s ^ 2 := by
    rw [mul_pow, sq_sqrt zero_le_two]
    ring
  have hneg : X ⟂ᵢ[μ] (-Y) := hXY.comp measurable_id measurable_neg
  have hY' := gaussianReal_neg hY
  have hD : HasLaw (X + -Y) (gaussianReal (m + -m) (⟨s ^ 2, sq_nonneg s⟩ + ⟨s ^ 2, sq_nonneg s⟩))
      μ := ⟨hX.aemeasurable.add hY'.aemeasurable,
        gaussianReal_add_gaussianReal_of_indepFun hneg hX hY'⟩
  have hZ := gaussianReal_div_const hD (√2 * s)
  have e1 : (m + -m) / (√2 * s) = 0 := by rw [add_neg_cancel, zero_div]
  have e2 : ((⟨s ^ 2, sq_nonneg s⟩ + ⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) /
      .mk ((√2 * s) ^ 2) (sq_nonneg _) : ℝ≥0) = 1 := by
    apply NNReal.eq
    change (s ^ 2 + s ^ 2) / (√2 * s) ^ 2 = 1
    rw [hc2]
    exact div_self (by positivity)
  rw [e1, e2] at hZ
  have hp : MeasurableSet {z : ℝ | |z| ≤ k} := measurableSet_le measurable_id.abs measurable_const
  rw [← hZ.measureReal_eq hp]
  congr 1
  ext ω
  change |X ω - Y ω| ≤ k * (√2 * s) ↔ |(X ω + -Y ω) / (√2 * s)| ≤ k
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, sub_eq_add_neg]

/-- **Derivation (how far may two results lie apart?), the number.** The product
$1.96\,\sqrt{2}$ is 2.8 with one figure after the point. -/
@[book "der:man-limit"]
theorem limit_factor : |1.96 * √2 - 2.8| < 0.05 := by
  have h1 : (1.41 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (1.42 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

/-! ### The best votes -/

section Votes

variable {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ} {u q : ι → ℝ}

/-- The sum of all weights `1 / u ^ 2`. -/
noncomputable def allWeights (u : ι → ℝ) : ℝ := ∑ i, 1 / u i ^ 2

theorem allWeights_pos [Nonempty ι] (hu : ∀ i, 0 < u i) : 0 < allWeights u :=
  sum_pos (fun i _ => one_div_pos.mpr (pow_pos (hu i) 2)) univ_nonempty

theorem complete_square {U w W q : ℝ} (h : w * U = 1) :
    U * (q - w / W) ^ 2 = q ^ 2 * U - 2 / W * q + 1 / W ^ 2 * w := by
  linear_combination (w / W ^ 2 - 2 * q / W) * h

/-- **Derivation (the best votes for two values), for any number of values.** The values have the
standard uncertainties $u_i$, and no two of them depend on each other. The shares $q_i$ of the votes
add up to 1. Then the square of the uncertainty of the common value is $1/\sum w_i$ with
$w_i = 1/u_i^2$, plus a sum of squares that is zero only for the shares $w_i/\sum w_i$. -/
@[book "der:man-weights"]
theorem scatter_of_votes [Nonempty ι] (hu : ∀ i, 0 < u i) (h2 : ∀ i, MemLp (Y i) 2 μ)
    (hind : Pairwise fun i j => Y i ⟂ᵢ[μ] Y j) (hs : ∀ i, Var[Y i; μ] = u i ^ 2)
    (hq : ∑ i, q i = 1) :
    Var[fun ω => ∑ i, q i * Y i ω; μ] =
      1 / allWeights u + ∑ i, u i ^ 2 * (q i - 1 / u i ^ 2 / allWeights u) ^ 2 := by
  have hW : 1 / allWeights u * allWeights u = 1 := one_div_mul_cancel (allWeights_pos hu).ne'
  have e (i : ι) := complete_square (W := allWeights u) (q := q i)
    (one_div_mul_cancel (pow_pos (hu i) 2).ne')
  have h3 : ∑ i, 1 / u i ^ 2 = allWeights u := rfl
  rw [variance_sum_votes h2 hind, sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hq, h3]
  simp only [hs]
  linear_combination (-(1 / allWeights u)) * hW

/-- **Derivation (the best votes for two values), step 4.** No choice of the shares gives a smaller
uncertainty than $1/\sqrt{\sum w_i}$, and only the shares $w_i/\sum w_i$ reach it. -/
@[book "der:man-weights"]
theorem best_votes [Nonempty ι] (hu : ∀ i, 0 < u i) (h2 : ∀ i, MemLp (Y i) 2 μ)
    (hind : Pairwise fun i j => Y i ⟂ᵢ[μ] Y j) (hs : ∀ i, Var[Y i; μ] = u i ^ 2)
    (hq : ∑ i, q i = 1) :
    1 / allWeights u ≤ Var[fun ω => ∑ i, q i * Y i ω; μ] ∧
      (Var[fun ω => ∑ i, q i * Y i ω; μ] = 1 / allWeights u ↔
        ∀ i, q i = 1 / u i ^ 2 / allWeights u) := by
  have h0 : ∀ i ∈ univ, 0 ≤ u i ^ 2 * (q i - 1 / u i ^ 2 / allWeights u) ^ 2 := fun i _ => by
    positivity
  rw [scatter_of_votes hu h2 hind hs hq]
  refine ⟨le_add_of_nonneg_right (sum_nonneg h0), ?_⟩
  rw [add_eq_left, sum_eq_zero_iff_of_nonneg h0]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have h3 := (mul_eq_zero.mp (h i (mem_univ i))).resolve_left (pow_pos (hu i) 2).ne'
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  · rw [h i, sub_self, zero_pow two_ne_zero, mul_zero]

end Votes

/-- **Derivation (the best votes for two values), steps 3 to 5.** The square of the uncertainty as a
complete square, and the term that is left, turned over. -/
@[book "der:man-weights"]
theorem two_values {u₁ u₂ : ℝ} (h₁ : 0 < u₁) (h₂ : 0 < u₂) (q : ℝ) :
    q ^ 2 * u₁ ^ 2 + (1 - q) ^ 2 * u₂ ^ 2 =
        (u₁ ^ 2 + u₂ ^ 2) * (q - u₂ ^ 2 / (u₁ ^ 2 + u₂ ^ 2)) ^ 2 +
          u₁ ^ 2 * u₂ ^ 2 / (u₁ ^ 2 + u₂ ^ 2) ∧
      1 / (u₁ ^ 2 * u₂ ^ 2 / (u₁ ^ 2 + u₂ ^ 2)) = 1 / u₁ ^ 2 + 1 / u₂ ^ 2 := by
  have h : u₁ ^ 2 + u₂ ^ 2 ≠ 0 := by positivity
  constructor
  · rw [← sub_eq_zero]
    field_simp
    ring
  · rw [one_div_div, one_div_add_one_div (pow_pos h₁ 2).ne' (pow_pos h₂ 2).ne', add_comm]
    first | rfl | rw [add_comm]

end Chemistry3.F3
