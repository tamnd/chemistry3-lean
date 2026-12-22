/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P1 Chapter 11: Why Is Water Bent?

This module states and proves the Lean box of Chapter 11 of the volume P1: four bonds with the same
angle between each two of them make the angle of the tetrahedron.

Lean checks the geometry. It does not say why the four groups around an atom should make equal
angles. That is a model, and the shapes of molecules test it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open InnerProductGeometry Real

/-- The four corners of a cube that hold the four H of methane, seen from the C in the middle. The
edge of the cube is `2 * a`. -/
noncomputable def cubeCorner (a : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[a, a, a], !₂[a, -a, -a], !₂[-a, a, -a], !₂[-a, -a, a]]

/-- **Derivation (the tetrahedron in the cube).** Put an atom in the middle of a cube and four
others at every second corner. Then each two of the four bonds make the angle $\theta$ with
$\cos\theta = -\frac{1}{3}$. So four equal angles are possible. -/
@[book "der:sha-tetrahedron"]
theorem cubeCorner_angle {a : ℝ} (ha : 0 < a) (i j : Fin 4) (hij : i ≠ j) :
    cos (angle (cubeCorner a i) (cubeCorner a j)) = -1 / 3 := by
  have hself : ∀ i, ‖cubeCorner a i‖ = √(3 * a ^ 2) := by
    intro i
    rw [EuclideanSpace.norm_eq]
    congr 1
    fin_cases i <;> simp [cubeCorner, Fin.sum_univ_three] <;> ring
  have hinner : inner ℝ (cubeCorner a i) (cubeCorner a j) = -a ^ 2 := by
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (simp [cubeCorner, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  rw [cos_angle, hself, hself, hinner, mul_self_sqrt (by positivity)]
  field_simp

/-- **Derivation (four equal angles in space).** Four bonds go out from one atom. Each two of them
make the same angle $\theta$, and $\theta$ is not zero. Then $\cos\theta = -\frac{1}{3}$, so
$\theta$ is 109.47°. The bonds may have different lengths. No other angle is possible for four
arrows in space, and the cube shows that this one is. -/
@[book "der:sha-tetrahedron"]
theorem tetrahedral_angle {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} {θ : ℝ} (hu : ∀ i, u i ≠ 0)
    (hθ : θ ≠ 0) (h : ∀ i j, i ≠ j → angle (u i) (u j) = θ) : cos θ = -1 / 3 := by
  -- the angle is not zero, so its cosine is not 1
  have hc : cos θ ≠ 1 := by
    intro h1
    have h01 := h 0 1 (by decide)
    have h2 : θ ∈ Set.Icc 0 π := h01 ▸ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    exact hθ (injOn_cos h2 ⟨le_rfl, pi_pos.le⟩ (by rw [h1, cos_zero]))
  -- four arrows in space depend on each other
  have hdep : ¬ LinearIndependent ℝ u := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  -- the numbers `a i` are the weights of the four directions
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℝ, a = fun i => g i * ‖u i‖ := ⟨_, rfl⟩
  have key : ∀ j, a j * (1 - cos θ) + cos θ * ∑ i, a i = 0 := by
    intro j
    have h1 : ∑ i, g i * inner ℝ (u i) (u j) = 0 := by
      have := congrArg (fun v => inner ℝ v (u j)) hg
      simpa [sum_inner, real_inner_smul_left] using this
    have h2 : ∀ i, g i * inner ℝ (u i) (u j) =
        ‖u j‖ * (cos θ * a i + if i = j then a j * (1 - cos θ) else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, ite_eq_left rfl, ha]
        ring
      · rw [← cos_angle_mul_norm_mul_norm, h i j hij, ite_eq_right hij, ha]
        ring
    simp only [h2, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    have h3 := (mul_eq_zero.mp h1).resolve_left (norm_ne_zero_iff.mpr (hu j))
    linarith
  -- all weights together are not zero, or each of them would be zero
  have hsum : ∑ i, a i ≠ 0 := by
    intro h0
    have h1 := key i₀
    rw [h0, mul_zero, add_zero] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hc.symm)
    rw [ha] at h2
    exact (mul_ne_zero hi₀ (norm_ne_zero_iff.mpr (hu i₀))) h2
  have hall : (∑ i, a i) * (1 + 3 * cos θ) = 0 := by
    have h0 := key 0
    have h1 := key 1
    have h2 := key 2
    have h3 := key 3
    rw [Fin.sum_univ_four] at *
    linear_combination h0 + h1 + h2 + h3
  have := (mul_eq_zero.mp hall).resolve_left hsum
  linarith

end Chemistry3.P1
