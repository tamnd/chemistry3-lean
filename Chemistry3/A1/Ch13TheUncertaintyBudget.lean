/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Chemistry3.Core

/-!
# A1 Chapter 13: The Uncertainty Budget

This module states and proves the Lean boxes of Chapter 13 of the volume A1, for any number of
sources of uncertainty that do not know of each other.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.A1

open Finset

variable {ι : Type*} [Fintype ι]

/-- The total of the sources `u`: the root of the sum of the squares. -/
noncomputable def total (u : ι → ℝ) : ℝ := √(∑ i, u i ^ 2)

/-- **Law (the largest source rules), the floor.** The total is never smaller than any one of the
sources, so it is never smaller than the largest. -/
@[book "law:ubg-largest-rules"]
theorem source_le_total (u : ι → ℝ) (i : ι) : u i ≤ total u :=
  Real.le_sqrt_of_sq_le
    (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

/-- **Law (the largest source rules), the ceiling.** The total is never larger than the plain sum of
the sources. -/
@[book "law:ubg-largest-rules"]
theorem total_le_sum {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) : total u ≤ ∑ i, u i :=
  Real.sqrt_le_iff.mpr ⟨sum_nonneg fun i _ => hu i, sum_sq_le_sq_sum_of_nonneg fun i _ => hu i⟩

/-- **Law (the largest source rules), a third.** One more source `s` joins the others. When it is at
most a third of some source that was there, it adds less than 6 percent to the total. -/
@[book "law:ubg-largest-rules"]
theorem small_source_adds_little {u : ι → ℝ} {s : ℝ} {i : ι} (hi : 0 < u i) (hs : 0 ≤ s)
    (h : s ≤ u i / 3) : √(total u ^ 2 + s ^ 2) < 1.06 * total u := by
  have hT := source_le_total u i
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith [mul_self_le_mul_self hs (h.trans (by linarith : u i / 3 ≤ total u / 3)),
    mul_pos (hi.trans_le hT) (hi.trans_le hT)]

end Chemistry3.A1
