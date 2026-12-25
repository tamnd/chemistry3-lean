/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# I2 Chapter 4: The Crystal Field

Six charges on the axes and four charges on corners of a cube, each with a number for its
direction. The value 3/5 for the mean of $x^4 + y^4 + z^4$ over all directions is an input here,
and Lean does not check it.
-/

namespace Chemistry3.I2

open Finset

/-- The number of the text for a charge in the direction $(x, y, z)$ of the length 1. -/
noncomputable def cubicPart (v : Fin 3 → ℝ) : ℝ := v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 - 3 / 5

/-- The six directions of the axes. -/
def axes : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- Four corners of a cube that make a tetrahedron, in the distance 1 when $3 t^2 = 1$. -/
def tetrahedron (t : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![t, t, t], ![t, -t, -t], ![-t, t, -t], ![-t, -t, t]]

/-- **Derivation (from six charges on the axes to four on corners).** The sum for the six charges
on the axes is $12/5$. The sum for the four on the corners is $-16/15$, and this is $-4/9$ of the
first one. A whole cube, the four corners and the four across from them, has $-8/9$ of it. -/
@[book "der:cfs-four-ninths"]
theorem four_ninths {t : ℝ} (ht : 3 * t ^ 2 = 1) :
    ∑ i, cubicPart (axes i) = 12 / 5 ∧
      ∑ i, cubicPart (tetrahedron t i) = -(16 / 15) ∧
      ∑ i, cubicPart (tetrahedron t i) = -(4 / 9) * ∑ i, cubicPart (axes i) ∧
      ∑ i, cubicPart (tetrahedron t i) + ∑ i, cubicPart (tetrahedron (-t) i) =
        -(8 / 9) * ∑ i, cubicPart (axes i) := by
  have h4 : t ^ 4 = 1 / 9 := by
    have : t ^ 2 = 1 / 3 := by linarith
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, this]
    norm_num
  have a : ∑ i, cubicPart (axes i) = 12 / 5 := by
    simp [Fin.sum_univ_succ, cubicPart, axes]
    norm_num
  have b : ∀ s : ℝ, s ^ 4 = 1 / 9 → ∑ i, cubicPart (tetrahedron s i) = -(16 / 15) := by
    intro s hs
    have e : ∑ i, cubicPart (tetrahedron s i) = 12 * s ^ 4 - 12 / 5 := by
      simp only [Fin.sum_univ_four, cubicPart, tetrahedron, Matrix.cons_val]
      ring
    rw [e, hs]
    norm_num
  have h4' : (-t) ^ 4 = 1 / 9 := by rw [← h4]; ring
  rw [a, b t h4, b (-t) h4']
  norm_num

end Chemistry3.I2
