/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# F4 Chapter 3: Ions and Salts

This module states and proves the Lean box of Chapter 3 of the volume F4: which numbers of ions
make a neutral salt.

The charges are whole numbers, and the salt as a whole is neutral. Lean finds all pairs that fit. It
does not say that the salt exists.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F4

/-- **Derivation (the smallest ratio).** A salt has $p$ cations with $a$ charges each and $q$ anions
with $b$ charges each. It is neutral exactly when $p$ and $q$ are the same multiple of $b/g$ and
$a/g$, where $g$ is the greatest common divisor of $a$ and $b$. So $b/g$ and $a/g$ are the smallest
numbers, and any other neutral pair repeats them. -/
@[book "der:sal-cross"]
theorem neutral_ratio {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) :
    p * a = q * b ↔ ∃ k, p = k * (b / a.gcd b) ∧ q = k * (a / a.gcd b) := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hc : (a / a.gcd b).Coprime (b / a.gcd b) := Nat.coprime_div_gcd_div_gcd hg
  have hA : a / a.gcd b * a.gcd b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hB : b / a.gcd b * a.gcd b = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  generalize a / a.gcd b = A at hc hA ⊢
  generalize b / a.gcd b = B at hc hB ⊢
  generalize a.gcd b = g at hg hA hB
  subst hA hB
  have hB0 : 0 < B := Nat.pos_of_mul_pos_right hb
  constructor
  · intro h
    have h1 : p * A = q * B := by
      refine Nat.eq_of_mul_eq_mul_right hg ?_
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact h
    obtain ⟨k, rfl⟩ : B ∣ p := hc.symm.dvd_of_dvd_mul_right ⟨q, by rw [h1, Nat.mul_comm]⟩
    refine ⟨k, Nat.mul_comm B k, ?_⟩
    refine Nat.eq_of_mul_eq_mul_right hB0 ?_
    rw [← h1]
    ring
  · rintro ⟨k, rfl, rfl⟩
    ring

end Chemistry3.F4
