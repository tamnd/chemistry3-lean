/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Irreducible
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

/-! ### Only rows that are the same -/

section SameRow

open Representation

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k W]

/-- Two sets of functions, `V` and `W`, are carried into themselves by the moves, and neither can be
cut into smaller sets. The number `B v w` is the integral of a product of one function of each set.
The number `C v w` is the integral of a product of two functions of `W`, and only the function zero
has the integral zero with all others. No move changes these integrals. When one number `B v w` is
not zero, the two sets have the same row. -/
theorem same_row_of_ne_zero (D : Representation k G V) (D' : Representation k G W)
    [IsIrreducible D] [IsIrreducible D'] (C : W →ₗ[k] W →ₗ[k] k)
    (hC : ∀ R v w, C (D' R v) (D' R w) = C v w) (h0 : ∀ v, (∀ w, C v w = 0) → v = 0)
    (B : V →ₗ[k] W →ₗ[k] k) (hB : ∀ R v w, B (D R v) (D' R w) = B v w)
    (hne : ∃ v w, B v w ≠ 0) : Nonempty (Representation.Equiv D D') := by
  by_contra hD
  have : IsEmpty (Representation.Equiv D D') := not_nonempty_iff.mp hD
  have inj : Function.Injective C := (injective_iff_map_eq_zero C).mpr fun v hv =>
    h0 v fun w => by rw [hv, LinearMap.zero_apply]
  have sur : Function.Surjective C :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj
  let e : W ≃ₗ[k] (W →ₗ[k] k) := LinearEquiv.ofBijective C ⟨inj, sur⟩
  let T : V →ₗ[k] W := e.symm.toLinearMap ∘ₗ B
  have hT : ∀ v, C (T v) = B v := fun v => e.apply_symm_apply (B v)
  have hi : ∀ (R : G) (v : V), T (D R v) = D' R (T v) := by
    intro R v
    refine inj (LinearMap.ext fun w => ?_)
    have hw : D' R (D' R⁻¹ w) = w := D'.self_inv_apply R w
    rw [hT, ← hw, hB, hC, hT]
  have z : T.intertwiningMap_of_isIntertwiningMap D D' hi = 0 := Subsingleton.elim _ _
  obtain ⟨v, w, h⟩ := hne
  have hv : T v = 0 := DFunLike.congr_fun z v
  exact h (by rw [← hT, hv, map_zero, LinearMap.zero_apply])

/-- **Proposition (same row, may mix).** The states of one energy make a set `V`, and those of
another energy a set `W`. The moves carry each set into itself, and neither can be cut into smaller
sets. `B v w` is the integral that couples a state of `V` with a state of `W`, and no move changes
it. The integrals `C` inside `W` do not change either, and only zero has the integral zero with all
of `W`. When a state of `V` and a state of `W` are coupled, the two sets have the same row. That
states with one row do mix, and how much, is not in this proof. -/
@[book "prop:see-same-row-may-mix"]
theorem coupled_same_row (D : Representation k G V) (D' : Representation k G W)
    [IsIrreducible D] [IsIrreducible D'] (C : W →ₗ[k] W →ₗ[k] k)
    (hC : ∀ R v w, C (D' R v) (D' R w) = C v w) (h0 : ∀ v, (∀ w, C v w = 0) → v = 0)
    (B : V →ₗ[k] W →ₗ[k] k) (hB : ∀ R v w, B (D R v) (D' R w) = B v w) {v : V} {w : W}
    (h : B v w ≠ 0) : Nonempty (Representation.Equiv D D') :=
  same_row_of_ne_zero D D' C hC h0 B hB ⟨v, w, h⟩

variable {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, FiniteDimensional k (X i)]

/-- **Proposition (infrared light).** The sets `X i` hold the functions `x`, `y` and `z`, sorted by
rows, and the vibration `q` lies in the set `V`. No set can be cut into smaller ones, and no move
changes an integral. Inside each `X i` only zero has the integral zero with all others. When the
integral `B i q d` of the vibration with one function `d` of `X i` is not zero, the row of the
vibration is the row of some `X i`. That light needs such an integral is physics and goes in. -/
@[book "prop:see-infrared"]
theorem infrared_row (D : Representation k G V) (D' : ∀ i, Representation k G (X i))
    [IsIrreducible D] [∀ i, IsIrreducible (D' i)] (C : ∀ i, X i →ₗ[k] X i →ₗ[k] k)
    (hC : ∀ i R v w, C i (D' i R v) (D' i R w) = C i v w)
    (h0 : ∀ i v, (∀ w, C i v w = 0) → v = 0) (B : ∀ i, V →ₗ[k] X i →ₗ[k] k)
    (hB : ∀ i R v w, B i (D R v) (D' i R w) = B i v w) {q : V} (h : ∃ i d, B i q d ≠ 0) :
    ∃ i, Nonempty (Representation.Equiv D (D' i)) := by
  obtain ⟨i, d, h⟩ := h
  exact ⟨i, same_row_of_ne_zero D (D' i) (C i) (hC i) (h0 i) (B i) (hB i) ⟨q, d, h⟩⟩

/-- **Proposition (Raman light).** The same with the functions $x^2$, $y^2$, $z^2$, `xy`, `xz` and
`yz` in the sets `X i`, sorted by rows. No set can be cut into smaller ones, no move changes an
integral, and inside each `X i` only zero has the integral zero with all others. When the integral
of the vibration `q` with one of these functions is not zero, the row of the vibration is the row of
some `X i`. That light needs such an integral is physics and goes in. -/
@[book "prop:see-raman"]
theorem raman_row (D : Representation k G V) (D' : ∀ i, Representation k G (X i))
    [IsIrreducible D] [∀ i, IsIrreducible (D' i)] (C : ∀ i, X i →ₗ[k] X i →ₗ[k] k)
    (hC : ∀ i R v w, C i (D' i R v) (D' i R w) = C i v w)
    (h0 : ∀ i v, (∀ w, C i v w = 0) → v = 0) (B : ∀ i, V →ₗ[k] X i →ₗ[k] k)
    (hB : ∀ i R v w, B i (D R v) (D' i R w) = B i v w) {q : V} (h : ∃ i p, B i q p ≠ 0) :
    ∃ i, Nonempty (Representation.Equiv D (D' i)) :=
  infrared_row D D' C hC h0 B hB h

end SameRow

end Chemistry3.F7
