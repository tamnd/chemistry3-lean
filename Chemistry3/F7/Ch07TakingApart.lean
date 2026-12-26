/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Trace
import Chemistry3.Core

/-!
# F7 Chapter 7: Taking Apart

The mean of the characters counts the patterns that no move changes. The character of a move is the
sum of the diagonal of its matrix, the trace.
-/

namespace Chemistry3.F7

open Finset Module Representation

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **Derivation (the mean of the characters counts what stays).** The group has $h$ moves, and
they act on patterns with a finite number of directions. The patterns that no move changes have $n$
independent directions. Then $n$ is the sum of the characters of all moves, divided by $h$. The
numbers `K` have the characteristic 0, for example the real numbers. -/
@[book "der:apt-count-of-ones"]
theorem count_of_ones (D : Representation K G V) :
    (finrank K D.invariants : K) =
      (Fintype.card G : K)⁻¹ * ∑ R, LinearMap.trace K V (D R) := by
  have : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← (isProj_averageMap D).trace, averageMap, GroupAlgebra.average, map_smul, map_sum, map_smul,
    map_sum, smul_eq_mul, invOf_eq_inv]
  simp only [asAlgebraHom_of]

end Chemistry3.F7
