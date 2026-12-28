/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Chemistry3.Core

/-!
# F7 Chapter 6: The Character Table

The mean over all moves of a finite group. The group acts on patterns, which are the vectors of a
space over the numbers `K`, for example the real ones. The matrices multiply as the moves do. This
is what the word representation says. Nothing else goes in.
-/

namespace Chemistry3.F7

open Finset

variable {K G V : Type*} [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]

/-- The mean of the pictures of the pattern `v` over all moves of the group. -/
noncomputable def groupMean (D : Representation K G V) (v : V) : V :=
  (Fintype.card G : K)⁻¹ • ∑ R, D R v

/-- **Derivation (what is left of the mean, no move changes).** For each move $Q$, each pattern and
each finite group, $Q$ leaves the mean over all moves as it is. -/
@[book "der:chr-mean-is-fixed"]
theorem mean_is_fixed (D : Representation K G V) (Q : G) (v : V) :
    D Q (groupMean D v) = groupMean D v := by
  have e : ∀ R, D Q (D R v) = D (Q * R) v := fun R => by rw [map_mul]; rfl
  rw [groupMean, map_smul, map_sum]
  simp only [e]
  exact congrArg ((Fintype.card G : K)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft Q) fun R => D R v)

/-- **Proposition (the mean wipes out what does not stay).** When zero is the only pattern that all
moves leave as it is, the mean of each pattern is zero. -/
@[book "prop:chr-mean-is-zero"]
theorem mean_is_zero (D : Representation K G V) (h : ∀ v, (∀ Q, D Q v = v) → v = 0) (v : V) :
    groupMean D v = 0 :=
  h _ fun Q => mean_is_fixed D Q v

/-! ### Rows at right angles -/

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- **Derivation (two different rows stand at right angles).** A row is the character of a set of
matrices that cannot be cut into smaller blocks. Two rows are different when no change of the
arrows brings the one set to the other. Then the sum over all moves $R$ of $χ(R)χ'(R^{-1})$ is
zero. When the character of each move is the character of its way back, as for turns and mirrors
with real numbers, the sum of $χ(R)χ'(R)$ is zero. The numbers `K` have the characteristic 0, for
example the real numbers. The line of the book on the single places `i`, `j` and `k`, `l` of the
matrices is not in this proof. This theorem is also the first half of the proposition that rows
stand at right angles. -/
@[book "der:chr-right-angles"]
theorem rows_at_right_angles [CharZero K] (D : Representation K G V) (D' : Representation K G W)
    [Representation.IsIrreducible D] [Representation.IsIrreducible D']
    [IsEmpty (Representation.Equiv D' D)] :
    ∑ R, D.character R * D'.character R⁻¹ = 0 ∧
      ((∀ R, D'.character R⁻¹ = D'.character R) → ∑ R, D.character R * D'.character R = 0) := by
  have hc : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : K) := invertibleOfNonzero hc
  have e := Representation.card_inv_mul_sum_char_mul_char_eq_finrank D' D
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero] at e
  have z := (mul_eq_zero.mp e).resolve_left (inv_ne_zero hc)
  exact ⟨z, fun h => by simpa only [h] using z⟩

omit [FiniteDimensional K V] in
/-- **Proposition (rows stand at right angles), a row with itself.** The numbers
`K` have the characteristic 0, and each polynomial with these numbers has a root, as with the
complex numbers. The set of matrices cannot be cut with these numbers. So a row with real numbers
must be one that cannot be cut with complex numbers either. Then the sum of $χ(R)χ(R^{-1})$ over
all moves is the number of the moves. When the character of each move is the character of its way
back, the sum of $χ(R)χ(R)$ is the number of the moves. The first half of the proposition, on two
different rows, is `rows_at_right_angles`. -/
@[book "prop:chr-right-angles"]
theorem row_with_itself [CharZero K] [IsAlgClosed K] (D : Representation K G V)
    [Representation.IsIrreducible D] :
    ∑ R, D.character R * D.character R⁻¹ = Nat.card G ∧
      ((∀ R, D.character R⁻¹ = D.character R) →
        ∑ R, D.character R * D.character R = Nat.card G) := by
  classical
  have hc : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : K) := invertibleOfNonzero hc
  have e := Representation.char_orthonormal D D
  rw [ite_eq_left ⟨Representation.Equiv.refl D⟩, inv_mul_eq_one₀ hc] at e
  exact ⟨e.symm, fun h => by simpa only [h] using e.symm⟩

end Chemistry3.F7
