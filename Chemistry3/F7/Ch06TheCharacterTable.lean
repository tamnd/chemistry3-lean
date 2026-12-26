/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Basic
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

end Chemistry3.F7
