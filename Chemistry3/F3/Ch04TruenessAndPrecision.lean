/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Chemistry3.F3.Ch03Scatter

/-!
# F3 Chapter 4: Trueness and Precision

This module states and proves the Lean boxes of Chapter 4 of the volume F3.

* The typical error of a mean has two parts: the bias, which stays, and the scatter, which shrinks
  with the number of readings.
* The count of the rows of 46 signs that are as one-sided as the 38 pairs against 8 of the rod.

That the readings do not depend on each other, and that each row of signs is equally likely when
nothing has changed, are assumptions. Lean does the mean and the count.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F3

open Finset MeasureTheory ProbabilityTheory Real

/-- **Derivation (how far is a reading from the truth?).** Each of $N$ readings has the bias $b$ and
the standard deviation $\sigma$, and no two of them depend on each other. The root of the mean
square error of their mean is $\sqrt{b^2 + \sigma^2/N}$. More readings make the second part small
and leave the first as it is. -/
@[book "der:tru-two-parts"]
theorem typical_error {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {X : Fin N → Ω → ℝ} {trueValue b σ : ℝ} (hN : 0 < N) (h2 : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (hb : ∀ i, ∫ ω, X i ω ∂μ = trueValue + b)
    (hσ : ∀ i, Var[X i; μ] = σ ^ 2) :
    √(∫ ω, (sampleMean X ω - trueValue) ^ 2 ∂μ) = √(b ^ 2 + σ ^ 2 / N) := by
  rw [integral_sq_sub (memLp_sampleMean h2), integral_sampleMean hN h2 hb,
    variance_sampleMean h2 hind hσ, add_sub_cancel_left]

/-- The number of rows of `n` signs whose number of ups satisfies `P`. A row is given by the set of
its ups. -/
theorem card_rows (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{u : Finset (Fin n) | P #u} = ∑ k ∈ range (n + 1) with P k, n.choose k := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := {k ∈ range (n + 1) | P k})]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have e : ({u ∈ ({u : Finset (Fin n) | P #u} : Finset (Finset (Fin n))) | #u = k}) =
        powersetCard k univ := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.mp hk).2, h⟩⟩
    rw [e, card_powersetCard, card_univ, Fintype.card_fin]
  · intro u hu
    have h1 : #u ≤ n := (card_le_univ u).trans_eq (Fintype.card_fin n)
    have h2 : P #u := (mem_filter.mp (mem_coe.mp hu)).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), h2⟩)

/-- **Derivation (the chance of a one-sided count).** Among all rows of 46 signs, the rows with at
most 8 ups or at least 38 ups number $2 \cdot 325\,374\,515$. This is less than one row in
$100\,000$. -/
@[book "der:tru-signs"]
theorem one_sided_rows :
    #{u : Finset (Fin 46) | #u ≤ 8 ∨ 38 ≤ #u} = 2 * 325374515 ∧
      100000 * #{u : Finset (Fin 46) | #u ≤ 8 ∨ 38 ≤ #u} < Fintype.card (Finset (Fin 46)) := by
  have h : #{u : Finset (Fin 46) | #u ≤ 8 ∨ 38 ≤ #u} = 2 * 325374515 := by
    rw [card_rows 46 fun k => k ≤ 8 ∨ 38 ≤ k]
    have e : ({k ∈ range (46 + 1) | k ≤ 8 ∨ 38 ≤ k} : Finset ℕ) = range 9 ∪ Ico 38 47 := by decide
    have hd : Disjoint (range 9) (Ico 38 47) := by decide
    have hs : ∑ k ∈ Ico 38 47, (46).choose k = ∑ k ∈ range 9, (46).choose k := by
      refine Finset.sum_nbij' (fun k => 46 - k) (fun k => 46 - k) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact mem_range.mpr (by omega)
      · intro k hk
        rw [mem_range] at hk
        exact Finset.mem_Ico.mpr (by omega)
      · intro k hk
        rw [Finset.mem_Ico] at hk
        omega
      · intro k hk
        rw [mem_range] at hk
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact (Nat.choose_symm (by omega)).symm
    rw [e, sum_union hd, hs, ← two_mul]
    simp [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial,
      Nat.factorial]
  refine ⟨h, ?_⟩
  rw [h, Fintype.card_finset, Fintype.card_fin]
  norm_num

end Chemistry3.F3
