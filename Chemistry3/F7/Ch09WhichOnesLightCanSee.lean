/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Chemistry3.F7.Ch06TheCharacterTable

/-!
# F7 Chapter 9: Which Ones Light Can See

The rule of the zero integral, and the rule of mutual exclusion. That light sees a vibration only
when a certain integral is not zero is physics. It is not in these proofs.
-/

namespace Chemistry3.F7

open MeasureTheory

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G] [AddCommGroup V] [Module K V]

/-- **Proposition (the zero integral).** The moves of a finite group act on a space `V` of
functions, for example on all the pictures of one product. The integral `I` adds up, and it has the
same value for a function and for each picture of it. When zero is the only function in `V` that no
move changes, the integral of each function in `V` is zero. The numbers `K` have the characteristic
0, for example the real numbers. When some function other than zero stays, Lean says nothing on the
size of the integral. -/
@[book "prop:see-zero-unless"]
theorem integral_zero_unless (D : Representation K G V) (I : V →ₗ[K] K)
    (hI : ∀ R v, I (D R v) = I v) (h : ∀ v, (∀ Q, D Q v = v) → v = 0) (v : V) : I v = 0 := by
  cases nonempty_fintype G
  have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : I (groupMean D v) = I v := by
    rw [groupMean, map_smul, map_sum, Finset.sum_congr rfl fun R _ => hI R v, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hc]
  rw [← e, mean_is_zero D h, map_zero]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The inversion `J` keeps all volumes. A function that changes its sign under `J` has the
integral zero. In Lean an integral that does not exist has the value 0, so this case is in it. -/
theorem odd_integral_zero (J : X ≃ᵐ X) (hJ : MeasurePreserving J μ μ) {f : X → ℝ}
    (h : ∀ x, f (J x) = -f x) : ∫ x, f x ∂μ = 0 := by
  have e := hJ.integral_comp' f
  simp only [h, integral_neg] at e
  linarith

/-- **Derivation (no vibration in both).** The inversion `J` keeps all volumes. A vibration `q` has
one sign `s` under it, plus or minus. The function `d` of the infrared light changes its sign, and
the function `p` of the Raman light keeps it. Then at least one of the two integrals is zero. An
integral that does not exist counts as 0 in Lean. -/
@[book "der:see-mutual-exclusion"]
theorem not_in_both (J : X ≃ᵐ X) (hJ : MeasurePreserving J μ μ) {q d p : X → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hq : ∀ x, q (J x) = s * q x) (hd : ∀ x, d (J x) = -d x)
    (hp : ∀ x, p (J x) = p x) : ∫ x, d x * q x ∂μ = 0 ∨ ∫ x, p x * q x ∂μ = 0 := by
  rcases hs with rfl | rfl
  · exact Or.inl (odd_integral_zero J hJ fun x => by rw [hq, hd]; ring)
  · exact Or.inr (odd_integral_zero J hJ fun x => by rw [hq, hp]; ring)

end Chemistry3.F7
