/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# B1 Chapter 6: Haemoglobin

This module states and proves the Lean boxes of Chapter 6 of the volume B1, on a carrier with one
seat.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.B1

/-- **Derivation (the curve of one seat).** Seats fill at the rate $a\,p\,(1 - Y)$ and become free
at the rate $b\,Y$. The half pressure is the one with $a\,p_{50} = b$. The two rates are equal
when, and only when, $Y = p/(p + p_{50})$. -/
@[book "der:hbn-one-seat"]
theorem one_seat_curve {a b p p₅₀ Y : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p)
    (h50 : a * p₅₀ = b) : a * p * (1 - Y) = b * Y ↔ Y = p / (p + p₅₀) := by
  have h50' : 0 < p₅₀ := (mul_pos_iff_of_pos_left ha).mp (h50 ▸ hb)
  rw [eq_div_iff (by linarith : p + p₅₀ ≠ 0), ← h50]
  constructor
  · intro h
    have h1 : a * (Y * (p + p₅₀)) = a * p := by linear_combination -h
    exact mul_left_cancel₀ ha.ne' h1
  · intro h
    linear_combination -a * h

/-- **Derivation (the curve of one seat), the half pressure.** One half of the seats is taken at the
half pressure and at no other one. -/
@[book "der:hbn-one-seat"]
theorem half_taken_iff {p p₅₀ : ℝ} (hp : 0 ≤ p) (h50 : 0 < p₅₀) :
    p / (p + p₅₀) = 1 / 2 ↔ p = p₅₀ := by
  rw [div_eq_div_iff (by linarith) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- **Derivation (the curve of one seat), its form.** The share of the taken seats grows with the
pressure. -/
@[book "der:hbn-one-seat"]
theorem one_seat_grows {p q p₅₀ : ℝ} (hp : 0 ≤ p) (h50 : 0 < p₅₀) (hpq : p < q) :
    p / (p + p₅₀) < q / (q + p₅₀) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_lt_mul_of_pos_right hpq h50]

/-- **Derivation (the curve of one seat), its end.** The share of the taken seats never reaches
one. -/
@[book "der:hbn-one-seat"]
theorem one_seat_lt_one {p p₅₀ : ℝ} (hp : 0 ≤ p) (h50 : 0 < p₅₀) : p / (p + p₅₀) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

end Chemistry3.B1
