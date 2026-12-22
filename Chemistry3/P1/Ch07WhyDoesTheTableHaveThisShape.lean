/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P1 Chapter 7: Why Does the Table Have This Shape?

This module states and proves the Lean box of Chapter 7 of the volume P1: the length of each row of
the periodic table.

Three things go in. A subshell has a whole number `n` and a whole number `ℓ` smaller than `n`. It
holds `2 (2 ℓ + 1)` electrons. The subshells fill in the order of `n + ℓ`, and for the same sum in
the order of `n`. A new row begins with each s subshell. The row lengths come out.

Lean does not say why atoms fill their subshells in this order. That is a rule from measured
energies, and some atoms do not follow it to the last electron.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Finset

/-- The rule of filling. A subshell is a pair `(n, ℓ)`. The subshell `a` fills before the subshell
`b` when its sum `n + ℓ` is smaller, or when the sums are equal and its `n` is smaller. -/
abbrev FillsBefore (a b : ℕ × ℕ) : Prop :=
  a.1 + a.2 < b.1 + b.2 ∨ (a.1 + a.2 = b.1 + b.2 ∧ a.1 < b.1)

/-- The subshells of row `k` of the table: from `k s` on, up to the last one before `(k + 1) s`. The
pairs come from a list that is long enough, as `mem_tableRow` shows. -/
def tableRow (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 2) ×ˢ range (k + 2)).filter fun a =>
    a.2 < a.1 ∧ ¬ FillsBefore a (k, 0) ∧ FillsBefore a (k + 1, 0)

/-- A pair `(n, ℓ)` is a subshell of row `k` when, and only when, `ℓ` is smaller than `n`, the
subshell does not fill before `k s`, and it fills before `(k + 1) s`. -/
theorem mem_tableRow {k : ℕ} {a : ℕ × ℕ} :
    a ∈ tableRow k ↔ a.2 < a.1 ∧ ¬ FillsBefore a (k, 0) ∧ FillsBefore a (k + 1, 0) := by
  simp only [tableRow, FillsBefore, mem_filter, mem_product, mem_range]
  omega

/-- The sum of the first odd numbers is a square, here with the factor 2 for the spin. -/
theorem sum_places (m : ℕ) : ∑ l ∈ range m, 2 * (2 * l + 1) = 2 * m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

/-- **Derivation (the length of each row).** Fill the subshells in the order of $n + \ell$, and for
the same sum in the order of $n$. Begin a new row with each s subshell. Then row $k$ of the table
has $2\,(L+1)^2$ places, where $L$ is $k/2$, rounded down. In Lean `k / 2` is this rounded
number. -/
@[book "der:per-lengths"]
theorem tableRow_length {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ tableRow k, 2 * (2 * a.2 + 1) = 2 * (k / 2 + 1) ^ 2 := by
  rw [← sum_places]
  refine sum_nbij' (fun a => a.2) (fun l => if l = 0 then (k, 0) else (k + 1 - l, l))
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_tableRow, FillsBefore] at ha
    rw [mem_range]
    omega
  · intro l hl
    rw [mem_range] at hl
    rw [mem_tableRow]
    by_cases h0 : l = 0
    · subst h0
      simp only [↓reduceIte, FillsBefore]
      omega
    · simp only [h0, ↓reduceIte, FillsBefore]
      omega
  · rintro ⟨n, l⟩ ha
    simp only [mem_tableRow, FillsBefore] at ha
    by_cases h0 : l = 0
    · subst h0
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      omega
    · simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true]
      omega
  · intro l _
    by_cases h0 : l = 0
    · simp [h0]
    · simp [h0]
  · intro a _
    rfl

/-- The seven rows of the table have 2, 8, 8, 18, 18, 32 and 32 places. -/
theorem tableRow_lengths_seven :
    (List.range 7).map (fun i => ∑ a ∈ tableRow (i + 1), 2 * (2 * a.2 + 1)) =
      [2, 8, 8, 18, 18, 32, 32] := by
  have h (i : ℕ) : ∑ a ∈ tableRow (i + 1), 2 * (2 * a.2 + 1) = 2 * ((i + 1) / 2 + 1) ^ 2 :=
    tableRow_length (Nat.le_add_left 1 i)
  simp only [h]
  decide

end Chemistry3.P1
