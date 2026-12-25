/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Chemistry3.Core

/-!
# T1 Chapter 3: The Balance

A flow sheet is a finite set of streams. Each stream starts at a place and ends at a place. A place
is a box of the plant, or the world outside. Lean checks that the balances of some boxes add up to
the balance of a line round all of them.
-/

namespace Chemistry3.T1

open Finset

variable {P S : Type*} [DecidableEq P] [Fintype S] (start stop : S → P) (m : S → ℝ)

/-- In minus out for one box `p`. The stream `s` runs from `start s` to `stop s` and carries
`m s`. -/
def net (p : P) : ℝ := ∑ s with stop s = p, m s - ∑ s with start s = p, m s

/-- In minus out for a line round the boxes of the set `B`: the streams that come in from outside
of the line, minus the streams that go out through it. -/
def netRound (B : Finset P) : ℝ :=
  ∑ s with stop s ∈ B ∧ start s ∉ B, m s - ∑ s with start s ∈ B ∧ stop s ∉ B, m s

/-- **Theorem (lines add up).** The balances of the boxes of a set add up to the balance of a line
round all of them. Each stream between two of the boxes cancels. -/
@[book "thm:mbl-lines-add"]
theorem lines_add (B : Finset P) :
    ∑ p ∈ B, net start stop m p = netRound start stop m B := by
  have e : ∀ g : S → P, ∑ p ∈ B, ∑ s with g s = p, m s = ∑ s, if g s ∈ B then m s else 0 := by
    intro g
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => by rw [sum_ite_eq]
  simp only [net, netRound, sum_sub_distrib, e]
  simp only [sum_filter]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : stop s ∈ B <;> by_cases h2 : start s ∈ B <;> simp [h1, h2]

end Chemistry3.T1
