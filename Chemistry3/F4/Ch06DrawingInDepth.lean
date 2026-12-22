/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.GroupTheory.Perm.Sign
import Chemistry3.Core

/-!
# F4 Chapter 6: Drawing in Depth

This module states and proves the Lean box of Chapter 6 of the volume F4.

* Four bonds go out from one atom with the same angle between each two of them. An exchange of two
  groups is a mirror. After an odd number of exchanges only a mirror image fits, and after an even
  number a rotation does.

The bonds are four directions in space. The model says nothing about how fast a molecule turns, and
it does not say which hand is L.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F4

open Equiv Module RealInnerProductSpace

/-- The space of three dimensions, with its usual lengths and angles. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Four directions `v` with the same angle between each two of them. The cosine of this angle is
`c`. The four are different, and they do not lie in one plane. -/
structure FourBonds (v : Fin 4 → Space) (c : ℝ) : Prop where
  /-- Each direction has the length one. -/
  unit : ∀ i, ‖v i‖ = 1
  /-- Each two of the four have the same angle. -/
  angle : ∀ i j, i ≠ j → ⟪v i, v j⟫ = c
  /-- The angle is not zero. -/
  apart : c ≠ 1
  /-- The four do not lie in one plane. -/
  deep : Submodule.span ℝ (Set.range v) = ⊤

variable {v : Fin 4 → Space} {c : ℝ}

theorem FourBonds.sub_ne_zero (h : FourBonds v c) {i j : Fin 4} (hij : i ≠ j) :
    v i - v j ≠ 0 := by
  intro e
  apply h.apart
  rw [← h.angle i j hij, ← sub_eq_zero.mp e, real_inner_self_eq_norm_sq, h.unit, one_pow]

/-- The mirror that stands half way between the bonds `i` and `j`. -/
noncomputable def mirror (v : Fin 4 → Space) (i j : Fin 4) : Space ≃ₗᵢ[ℝ] Space :=
  (ℝ ∙ (v i - v j))ᗮ.reflection

/-- **Derivation (one exchange is a mirror).** The mirror half way between two of the four bonds
sends each of the two to the place of the other, and it leaves the two other bonds where they are.
-/
@[book "der:dep-exchange"]
theorem mirror_apply (h : FourBonds v c) {i j : Fin 4} (hij : i ≠ j) (k : Fin 4) :
    mirror v i j (v k) = v (swap i j k) := by
  have e : mirror v i j (v i) = v j :=
    Submodule.reflection_sub ((h.unit i).trans (h.unit j).symm)
  rcases eq_or_ne k i with rfl | hi
  · rw [e, swap_apply_left]
  rcases eq_or_ne k j with rfl | hj
  · rw [swap_apply_right, ← e]
    exact Submodule.reflection_reflection _ _
  · rw [swap_apply_of_ne_of_ne hi hj]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, h.angle i k hi.symm,
      h.angle j k hj.symm, sub_self]

theorem det_mirror (h : FourBonds v c) {i j : Fin 4} (hij : i ≠ j) :
    LinearMap.det (mirror v i j).toLinearMap = -1 := by
  rw [mirror, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (h.sub_ne_zero hij), pow_one]

/-- For each list of exchanges there is a motion or a mirror image that puts each bond in its new
place. -/
theorem exists_isometry (h : FourBonds v c) (σ : Perm (Fin 4)) :
    ∃ T : Space ≃ₗᵢ[ℝ] Space, (∀ i, T (v i) = v (σ i)) ∧
      LinearMap.det T.toLinearMap = ((Perm.sign σ : ℤ) : ℝ) := by
  induction σ using Perm.swap_induction_on with
  | one => exact ⟨LinearIsometryEquiv.refl ℝ _, fun _ => rfl, by
      rw [map_one]
      change LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) = _
      simp⟩
  | swap_mul f i j hij ih =>
    obtain ⟨T, hT, hd⟩ := ih
    refine ⟨T.trans (mirror v i j), fun k => ?_, ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, hT, mirror_apply h hij, Perm.mul_apply]
    · change LinearMap.det ((mirror v i j).toLinearMap ∘ₗ T.toLinearMap) = _
      rw [LinearMap.det_comp, det_mirror h hij, hd, Perm.sign_mul, Perm.sign_swap hij]
      simp

/-- **Derivation (count the exchanges).** Four groups sit on four bonds with the same angle between
each two of them. Exchange two groups, then two again, $n$ times in all. There is a motion of the
space that keeps all lengths and puts each group in its new place. Each such motion has the
determinant $(-1)^n$. So for an even $n$ it is a rotation, and the new drawing is the old molecule.
For an odd $n$ it is a mirror image, and no rotation does it. -/
@[book "der:dep-exchange"]
theorem exchanges (h : FourBonds v c) (l : List (Perm (Fin 4))) (hl : ∀ s ∈ l, s.IsSwap) :
    (∃ T : Space ≃ₗᵢ[ℝ] Space, ∀ i, T (v i) = v (l.prod i)) ∧
      ∀ T : Space ≃ₗᵢ[ℝ] Space, (∀ i, T (v i) = v (l.prod i)) →
        LinearMap.det T.toLinearMap = (-1) ^ l.length := by
  obtain ⟨T₀, h₀, hd⟩ := exists_isometry h l.prod
  refine ⟨⟨T₀, h₀⟩, fun T hT => ?_⟩
  have e : T.toLinearMap = T₀.toLinearMap :=
    LinearMap.ext_on_range h.deep fun i => (hT i).trans (h₀ i).symm
  rw [e, hd, Perm.sign_prod_list_swap hl]
  simp

end Chemistry3.F4
