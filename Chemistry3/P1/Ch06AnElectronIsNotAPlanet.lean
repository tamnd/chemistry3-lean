/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P1 Chapter 6: An Electron Is Not a Planet

This module states and proves the Lean box of Chapter 6 of the volume P1: the level `n` has `n ^ 2`
orbitals.

The rules for the quantum numbers go in: `ℓ` runs from `0` to `n - 1`, and `m` runs from `-ℓ` to
`ℓ`. Lean counts the pairs. It does not derive the rules, which come from the equation of the waves.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Finset

/-- The orbitals of the level `n`: all pairs `(ℓ, m)` with `ℓ` below `n` and `m` from `-ℓ` to
`ℓ`. -/
def levelOrbitals (n : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  (range n).sigma fun l => Icc (-(l : ℤ)) l

/-- A pair `(ℓ, m)` is an orbital of the level `n` when, and only when, `ℓ` is below `n` and the
size of `m` is at most `ℓ`. -/
theorem mem_levelOrbitals {n : ℕ} {a : Σ _ : ℕ, ℤ} :
    a ∈ levelOrbitals n ↔ a.1 < n ∧ |a.2| ≤ a.1 := by
  simp only [levelOrbitals, mem_sigma, mem_range, mem_Icc, abs_le]

/-- **Derivation (a level has $n^2$ orbitals).** Take each whole number $\ell$ from 0 to $n - 1$,
and for each of them each whole number $m_\ell$ from $-\ell$ to $\ell$. These are $n^2$ pairs. -/
@[book "der:orb-count"]
theorem levelOrbitals_card (n : ℕ) : #(levelOrbitals n) = n ^ 2 := by
  have h (l : ℕ) : #(Icc (-(l : ℤ)) l) = 2 * l + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [levelOrbitals, card_sigma, h]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

end Chemistry3.P1
