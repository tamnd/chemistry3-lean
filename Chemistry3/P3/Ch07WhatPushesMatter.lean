/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P3 Chapter 7: What Pushes Matter

This module states and proves the Lean boxes of Chapter 7 of the volume P3, for any number of
substances.

* The Gibbs energy is the sum of amount times price, because it grows with all amounts together.
* The prices do not depend on how much mixture there is.
* The law of Gibbs and Duhem.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- At one temperature and one pressure, `G` has the price `μ i` for each substance `i`: its change
for a small step of the amounts is the sum of price times step. -/
abbrev HasPrices (G : (ι → ℝ) → ℝ) (μ : ι → ℝ) (n : ι → ℝ) : Prop :=
  HasFDerivAt G (∑ i, μ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) n

/-- **Derivation (the Gibbs energy is a plain sum).** Take $c$ times as much of each substance, and
$G$ is $c$ times as large. Then $G$ is the sum of the amounts times the prices, $G = \sum n_i\mu_i$,
for any number of substances. -/
@[book "der:pot-plain-sum"]
theorem plain_sum {G : (ι → ℝ) → ℝ} {μ n : ι → ℝ} (hsize : ∀ c : ℝ, 0 < c → G (c • n) = c * G n)
    (hG : HasPrices G μ n) : G n = ∑ i, n i * μ i := by
  have h1 : HasDerivAt (fun c : ℝ => c • n) ((1 : ℝ) • n) 1 := (hasDerivAt_id' (1 : ℝ)).smul_const n
  have hG' : HasPrices G μ ((1 : ℝ) • n) := by rwa [one_smul]
  have h2 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) hG' h1
  have h3 : HasDerivAt (fun c : ℝ => c * G n) (1 * G n) 1 := (hasDerivAt_id' (1 : ℝ)).mul_const _
  have h4 := h2.unique (h3.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds one_pos) fun c hc => hsize c hc))
  simp only [one_smul, one_mul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at h4
  rw [← h4]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Derivation (the Gibbs energy is a plain sum), the prices.** The prices are the same in $c$
times as much of the same mixture. -/
@[book "der:pot-plain-sum"]
theorem same_prices {G : (ι → ℝ) → ℝ} {μ n : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hsize : ∀ m : ι → ℝ, G (c • m) = c * G m) (hG : HasPrices G μ n) :
    HasPrices G μ (c • n) := by
  have h1 : HasFDerivAt (fun m : ι → ℝ => c⁻¹ • m) (c⁻¹ • ContinuousLinearMap.id ℝ (ι → ℝ))
      (c • n) := (hasFDerivAt_id (c • n)).const_smul c⁻¹
  have hG' : HasPrices G μ (c⁻¹ • c • n) := by rwa [inv_smul_smul₀ hc.ne']
  have h2 := (HasFDerivAt.comp (c • n) hG' h1).const_mul c
  have h3 : (fun m : ι → ℝ => c * (G ∘ fun m => c⁻¹ • m) m) = G := by
    funext m
    rw [Function.comp_apply, ← hsize, smul_inv_smul₀ hc.ne']
  rw [h3] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp [Finset.mul_sum, hc.ne']

/-- **Derivation (the law of Gibbs and Duhem).** Let the state change along any way, with the time
$t$. The amounts $n_i$, the prices $\mu_i$, the temperature and the pressure all may change. At each
moment near $t$ the Gibbs energy is the plain sum, and its small change is
$-S\,\mathrm{d}T + V\,\mathrm{d}p + \sum\mu_i\,\mathrm{d}n_i$. Then
$S\,\mathrm{d}T - V\,\mathrm{d}p + \sum n_i\,\mathrm{d}\mu_i = 0$. -/
@[book "der:pot-gibbs-duhem"]
theorem gibbs_duhem {G : ℝ → ℝ} {n μ : ι → ℝ → ℝ} {n' μ' : ι → ℝ} {S V T' p' t : ℝ}
    (hn : ∀ i, HasDerivAt (n i) (n' i) t) (hμ : ∀ i, HasDerivAt (μ i) (μ' i) t)
    (hsum : ∀ᶠ s in 𝓝 t, G s = ∑ i, n i s * μ i s)
    (hG : HasDerivAt G (-S * T' + V * p' + ∑ i, μ i t * n' i) t) :
    S * T' - V * p' + ∑ i, n i t * μ' i = 0 := by
  have h1 : HasDerivAt (fun s => ∑ i, n i s * μ i s) (∑ i, (n' i * μ i t + n i t * μ' i)) t :=
    HasDerivAt.fun_sum fun i _ => (hn i).mul (hμ i)
  have h2 := hG.unique (h1.congr_of_eventuallyEq hsum)
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => mul_comm (n' i) (μ i t)] at h2
  linear_combination -h2

end Chemistry3.P3
