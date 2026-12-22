/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Chemistry3.Core

/-!
# P1 Chapter 1: Who Has Seen an Atom?

This module states and proves the Lean boxes of Chapter 1 of the volume P1.

* When compounds are made of whole atoms, the masses of one element that go with the same mass of
  the other stand to each other as whole numbers.
* A walker who throws a coin before each step has, after `n` steps, the mean square distance `n`.

Lean does not say that atoms exist. Whole atoms give whole numbers. Whole numbers do not prove
whole atoms. And it does not say that a grain in water walks like the walker with the coin.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

/-- **Derivation (whole atoms give a ratio of whole numbers).** An atom of A has the mass $m_1$ and
an atom of B the mass $m_2$. One compound has $b$ atoms of B for $a$ atoms of A, and another one has
$d$ atoms of B for $c$ atoms of A. Then the masses of B for the same mass of A have the ratio
$bc/(ad)$. The masses of the atoms make no difference. -/
@[book "der:ato-whole-atoms"]
theorem wholeAtoms_ratio {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (b * m₂ / (a * m₁)) / (d * m₂ / (c * m₁)) = ((b * c : ℕ) : ℝ) / ((a * d : ℕ) : ℝ) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  push_cast
  field_simp

/-- The places of the walkers after `n` throws of a coin, one walker for each of the `2 ^ n` ways
in which the coin can fall. All begin at `0`. From the place `x` one walker goes to `x + 1` and one
to `x - 1`. -/
def walkers : ℕ → List ℤ
  | 0 => [0]
  | n + 1 => (walkers n).flatMap fun x => [x + 1, x - 1]

/-- After `n` throws there are `2 ^ n` ways in which the coin fell. -/
theorem walkers_length (n : ℕ) : (walkers n).length = 2 ^ n := by
  have step (l : List ℤ) : (l.flatMap fun x => [x + 1, x - 1]).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega
  induction n with
  | zero => rfl
  | succ n ih => rw [walkers, step, ih, pow_succ, mul_comm]

/-- The sum of the squares of the places after `n` throws is `n * 2 ^ n`. -/
theorem walkers_sum_sq (n : ℕ) :
    ((walkers n).map fun x : ℤ => (x ^ 2 : ℤ)).sum = (n : ℤ) * 2 ^ n := by
  have step (l : List ℤ) :
      ((l.flatMap fun x => [x + 1, x - 1]).map fun x : ℤ => (x ^ 2 : ℤ)).sum =
        2 * (l.map fun x : ℤ => (x ^ 2 : ℤ)).sum + 2 * (l.length : ℤ) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkers, step, ih, walkers_length]
    push_cast
    ring

/-- **Derivation (the mean square grows by one for each step).** A walker throws a coin before each
step and goes one step to the right or to the left. Take the mean over all the ways in which the
coin can fall in $n$ throws. The mean of the square of the place is $n$. -/
@[book "der:ato-square-root"]
theorem walkers_mean_sq (n : ℕ) :
    ((((walkers n).map fun x : ℤ => (x ^ 2 : ℤ)).sum : ℤ) : ℚ) / (walkers n).length = n := by
  rw [walkers_sum_sq, walkers_length]
  push_cast
  exact mul_div_cancel_right₀ _ (by positivity)

end Chemistry3.P1
