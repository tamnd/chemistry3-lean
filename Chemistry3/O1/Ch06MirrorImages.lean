/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Chemistry3.Core

/-!
# O1 Chapter 6: Mirror Images

This module states and proves the Lean box of Chapter 6 of the volume O1. A thing is a set of points
in space, and a movement is a map that keeps all distances.

* The mirror image in a plane has the determinant -1.
* A thing that some mirror movement brings onto itself is the same as each of its mirror images, up
  to a turn and a shift.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.O1

open Module

/-- The space with its usual distance. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A movement of the space that keeps all distances. -/
abbrev Movement := Space ≃ᵃⁱ[ℝ] Space

/-- The hand of a movement: `1` for turns and shifts, `-1` when the movement needs a mirror. -/
noncomputable def hand (f : Movement) : ℝ :=
  LinearMap.det (f.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space)

/-- Two movements one after the other: the hands multiply. -/
theorem hand_trans (f g : Movement) : hand (f.trans g) = hand g * hand f := by
  rw [hand, hand, hand, ← LinearMap.det_comp]
  rfl

/-- The mirror in a plane through the zero point. -/
noncomputable def mirror (P : Submodule ℝ Space) : Movement := P.reflection.toAffineIsometryEquiv

/-- A mirror changes the hand. -/
theorem hand_mirror (P : Submodule ℝ Space) (hP : finrank ℝ P = 2) : hand (mirror P) = -1 := by
  have h1 : finrank ℝ Pᗮ = 1 := by
    have h2 := P.finrank_add_finrank_orthogonal
    rw [hP, finrank_euclideanSpace_fin] at h2
    omega
  have h3 := P.det_reflection
  rw [h1, pow_one] at h3
  exact h3

/-- **Derivation (a mirror plane takes the hand away).** Some movement `m` that changes the hand
brings the thing `S` onto itself, as the mirror in a plane of the thing does. Then for each other
movement `n` that changes the hand, the image of `S` under `n` is also the image of `S` under a
movement `t` that keeps the hand. So turns and shifts are enough to bring the thing onto its mirror
image. -/
@[book "der:mir-plane"]
theorem mirror_plane {S : Set Space} {m n : Movement} (hm : hand m = -1) (hS : m '' S = S)
    (hn : hand n = -1) : ∃ t : Movement, hand t = 1 ∧ t '' S = n '' S := by
  refine ⟨m.trans n, ?_, ?_⟩
  · rw [hand_trans, hm, hn]
    norm_num
  · rw [AffineIsometryEquiv.coe_trans, Set.image_comp, hS]

/-- **Derivation (a mirror plane takes the hand away), the mirror itself.** The thing has a mirror
plane `P`. Then turns and shifts bring it onto its image in any other plane `N`. -/
@[book "der:mir-plane"]
theorem mirror_plane_planes {S : Set Space} {P N : Submodule ℝ Space} (hP : finrank ℝ P = 2)
    (hN : finrank ℝ N = 2) (hS : mirror P '' S = S) :
    ∃ t : Movement, hand t = 1 ∧ t '' S = mirror N '' S :=
  mirror_plane (hand_mirror P hP) hS (hand_mirror N hN)

end Chemistry3.O1
