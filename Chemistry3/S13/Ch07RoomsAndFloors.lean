/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# S13 Chapter 7: Rooms and Floors

This module states and proves the Lean box of Chapter 7 of the volume S13: the rooms of a shell
fill a square.

That the flats of a shell have 1, 3, 5 rooms and so on, and that each room has two places, comes
from experiment. Lean adds up.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.S13

open Finset

/-- The rooms of the flat `l`, counted from 0: one in an s flat, three in a p flat, five in a d
flat. -/
def rooms (l : ℕ) : ℕ := 2 * l + 1

/-- **Derivation (why the rooms fill a square).** The shell $n$ has $n$ flats, and together they
have $n \times n$ rooms. -/
@[book "der:roo-square"]
theorem rooms_of_shell (n : ℕ) : ∑ l ∈ range n, rooms l = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih, rooms]
    ring

/-- **Derivation (why the rooms fill a square), the places.** With two electrons in each room the
shell $n$ holds $2n^2$ electrons. -/
@[book "der:roo-square"]
theorem shell_holds (n : ℕ) : ∑ l ∈ range n, 2 * rooms l = 2 * n ^ 2 := by
  rw [← mul_sum, rooms_of_shell]

end Chemistry3.S13
