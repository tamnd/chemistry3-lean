/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Chemistry3.Core

/-!
# F7 Chapter 5: Moves as Matrices

The sum of the diagonal does not depend on the arrows that you choose.
-/

namespace Chemistry3.F7

open Matrix

/-- **Derivation (the sum of the diagonal stays).** Two square matrices of any size may change
places under the sum of the diagonal. So the matrix $QDQ^{-1}$ of the same move with other arrows
has the same sum of the diagonal as $D$, for each `Q` that has an inverse. -/
@[book "der:mtx-trace-stays"]
theorem trace_stays {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (Q D : Matrix n n K)
    (hQ : IsUnit Q.det) :
    (Q * D).trace = (D * Q).trace ∧ (Q * D * Q⁻¹).trace = D.trace := by
  refine ⟨trace_mul_comm Q D, ?_⟩
  rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.one_mul]

end Chemistry3.F7
