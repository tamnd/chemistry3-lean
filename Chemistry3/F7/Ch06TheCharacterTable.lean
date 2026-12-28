/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Sign
import Chemistry3.Core

/-!
# F7 Chapter 6: The Character Table

The mean over all moves of a finite group. The group acts on patterns, which are the vectors of a
space over the numbers `K`, for example the real ones. The matrices multiply as the moves do. This
is what the word representation says. Nothing else goes in. At the end stands the table of ammonia
in whole numbers.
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
example the real numbers. The line of the book on the single places of the matrices is
`lists_at_right_angles`. This theorem is also the first half of the proposition that rows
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

/-- The sum over all moves of $D'(R)XD(R)^{-1}$. This is the matrix $M$ of the book times the number
of the moves. `X` takes an arrow of the first kind and makes one of the second kind. -/
noncomputable def twoSided (D : Representation K G V) (D' : Representation K G W) (X : V →ₗ[K] W) :
    V →ₗ[K] W :=
  ∑ R, D' R ∘ₗ X ∘ₗ D R⁻¹

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem twoSided_apply (D : Representation K G V) (D' : Representation K G W) (X : V →ₗ[K] W)
    (v : V) : twoSided D D' X v = ∑ R, D' R (X (D R⁻¹ v)) := by
  simp [twoSided]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- **Derivation (two different rows stand at right angles), the matrix goes through.** For each
move $Q$ and each matrix $X$, the matrix $M$ goes through the move: $D'(Q)M=MD(Q)$. -/
@[book "der:chr-right-angles"]
theorem twoSided_goes_through (D : Representation K G V) (D' : Representation K G W)
    (X : V →ₗ[K] W) (Q : G) : twoSided D D' X ∘ₗ D Q = D' Q ∘ₗ twoSided D D' X := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twoSided_apply, twoSided_apply, map_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft Q) fun R => D' R (X (D R⁻¹ (D Q v)))).symm.trans ?_
  refine Finset.sum_congr rfl fun R _ => ?_
  have h1 : D (Q * R)⁻¹ (D Q v) = D R⁻¹ v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  rw [Equiv.coe_mulLeft, h1, map_mul, Module.End.mul_apply]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- **Derivation (two different rows stand at right angles), place by place.** Two sets of matrices
that cannot be cut into smaller blocks, with the arrows `b` and `b'`, and no change of the arrows
brings the one set to the other. Then for all places the sum over all moves $R$ of
$D'_{ik}(R)D_{lj}(R^{-1})$ is zero. When the way back of the first set exchanges rows and columns,
as for turns and mirrors with arrows at right angles, the sum of $D'_{ik}(R)D_{jl}(R)$ is zero. -/
@[book "der:chr-right-angles"]
theorem lists_at_right_angles {m n : Type*} (D : Representation K G V) (D' : Representation K G W)
    [Representation.IsIrreducible D] [Representation.IsIrreducible D']
    [IsEmpty (Representation.Equiv D D')] (b : Module.Basis n K V) (b' : Module.Basis m K W) :
    (∀ i k j l, ∑ R, b'.repr (D' R (b' k)) i * b.repr (D R⁻¹ (b j)) l = 0) ∧
      ((∀ R j l, b.repr (D R⁻¹ (b j)) l = b.repr (D R (b l)) j) →
        ∀ i k j l, ∑ R, b'.repr (D' R (b' k)) i * b.repr (D R (b l)) j = 0) := by
  have main : ∀ i k j l, ∑ R, b'.repr (D' R (b' k)) i * b.repr (D R⁻¹ (b j)) l = 0 := by
    intro i k j l
    have z : (⟨twoSided D D' ((b.coord l).smulRight (b' k)), twoSided_goes_through D D' _⟩ :
        Representation.IntertwiningMap D D') = 0 := Subsingleton.elim _ _
    have z' : twoSided D D' ((b.coord l).smulRight (b' k)) = 0 :=
      congrArg Representation.IntertwiningMap.toLinearMap z
    have h := congrArg (fun M => b'.repr (M (b j)) i) z'
    simpa [twoSided_apply, mul_comm] using h
  exact ⟨main, fun h i k j l => by simpa only [h] using main i k j l⟩

/-- **Proposition (rows stand at right angles), a set with itself, place by place.** The numbers `K`
are such that each polynomial has a root, as with the complex numbers. The set of matrices, with
the arrows `b`, cannot be cut with these numbers. Take the sum over all moves $R$ of
$D_{ik}(R)D_{lj}(R^{-1})$. Times the number of the arrows it is the number of the moves for $i=j$
and $k=l$, and zero for all other places. With the way back in the sum, this is the last formula of
the optional page. -/
@[book "prop:chr-right-angles"]
theorem lists_with_themselves [IsAlgClosed K] {n : Type*} [Fintype n] [DecidableEq n]
    (D : Representation K G V) [Representation.IsIrreducible D] (b : Module.Basis n K V)
    (i k j l : n) :
    (Fintype.card n : K) * ∑ R, b.repr (D R (b k)) i * b.repr (D R⁻¹ (b j)) l =
      if i = j ∧ k = l then (Fintype.card G : K) else 0 := by
  have big :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := D)
  obtain ⟨c, hc⟩ := big.2 ⟨twoSided D D ((b.coord l).smulRight (b k)), twoSided_goes_through D D _⟩
  have h : c • (LinearMap.id : V →ₗ[K] V) = twoSided D D ((b.coord l).smulRight (b k)) :=
    congrArg Representation.IntertwiningMap.toLinearMap hc
  have t : c * (Fintype.card n : K) = Fintype.card G * if k = l then 1 else 0 := by
    have e := congrArg (LinearMap.trace K V) h
    rw [map_smul, LinearMap.trace_id, Module.finrank_eq_card_basis b, smul_eq_mul] at e
    rw [e, twoSided, map_sum]
    have one : ∀ R, LinearMap.trace K V (D R ∘ₗ (b.coord l).smulRight (b k) ∘ₗ D R⁻¹) =
        if k = l then 1 else 0 := fun R => by
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← Module.End.mul_eq_comp (D R⁻¹) (D R),
        ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.trace_smulRight, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    simp [one]
  have s : ∑ R, b.repr (D R (b k)) i * b.repr (D R⁻¹ (b j)) l = c * if j = i then 1 else 0 := by
    have e := congrArg (fun M => b.repr (M (b j)) i) h
    simp only [twoSided_apply] at e
    simpa [mul_comm, Module.Basis.repr_self_apply] using e.symm
  rw [s, ← mul_assoc, mul_comm (Fintype.card n : K), t]
  by_cases h1 : k = l <;> by_cases h2 : i = j <;> simp [h1, h2, Ne.symm, eq_comm]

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

/-! ### The table of ammonia -/

/-- The six moves of ammonia exchange the three hydrogen atoms 0, 1 and 2. This is the matrix of a
move in two steps of the triangle: from the atom 0 to the atom 1, and from the atom 0 to the
atom 2. All numbers are whole. These two arrows do not stand at a right angle. -/
def triangleSteps (g : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    (if g j.succ = i.succ then 1 else 0) - (if g 0 = i.succ then 1 else 0)

/-- The matrices of ammonia multiply as the moves do. -/
theorem triangleSteps_mul :
    triangleSteps 1 = 1 ∧ ∀ g h, triangleSteps (g * h) = triangleSteps g * triangleSteps h := by
  decide +kernel

/-- **Proposition (rows stand at right angles), the three rows of ammonia.** The rows are the ones,
the signs, and the sums of the diagonals of the matrices. The sum over the six moves is zero for two
different rows, and six for a row with itself. -/
@[book "prop:chr-right-angles"]
theorem ammonia_rows :
    (∑ g : Equiv.Perm (Fin 3), (g.sign : ℤ) = 0 ∧ ∑ g, (triangleSteps g).trace = 0 ∧
      ∑ g, (g.sign : ℤ) * (triangleSteps g).trace = 0) ∧
    ∑ _g : Equiv.Perm (Fin 3), (1 : ℤ) = 6 ∧
      ∑ g : Equiv.Perm (Fin 3), (g.sign : ℤ) * g.sign = 6 ∧
      ∑ g, (triangleSteps g).trace * (triangleSteps g).trace = 6 := by
  decide +kernel

/-- **Proposition (rows stand at right angles), the places of the pair of ammonia.** The sum over
the six moves $g$ of $D_{ij}(g)D_{kl}(g^{-1})$ is $6/2=3$ for $i=l$ and $j=k$, and zero for all
other places. The way back stands in the sum, because the two arrows are not at a right angle. -/
@[book "prop:chr-right-angles"]
theorem ammonia_places (i j k l : Fin 2) :
    ∑ g, triangleSteps g i j * triangleSteps g⁻¹ k l = if i = l ∧ j = k then 3 else 0 := by
  revert i j k l
  decide +kernel

end Chemistry3.F7
