/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Chemistry3.Core

/-!
# F7 Chapter 13: Crystals

The turns that a flat lattice allows. In the steps of the lattice a turn that brings the lattice
onto itself has a matrix of whole numbers. In centimetres it is the turn by an angle. The two are
one movement, seen with other axes. This is the input, and Lean checks what orders are left.
-/

namespace Chemistry3.F7

open Matrix Real

/-- The turn of the plane by the angle `θ`, in centimetres along $x$ and $y$. -/
noncomputable def turn (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos θ, -sin θ; sin θ, cos θ]

/-- A turn by the angle `θ` brings a lattice onto itself. In the steps of the lattice its matrix `M`
has whole numbers, and `Q` changes the axes. -/
def LatticeTurn (M : Matrix (Fin 2) (Fin 2) ℤ) (θ : ℝ) : Prop :=
  ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Q ∧ M.map (Int.cast : ℤ → ℝ) = Q * turn θ * Q⁻¹

variable {M : Matrix (Fin 2) (Fin 2) ℤ} {θ : ℝ}

/-- **Derivation (only five orders), the whole number.** When a turn by $θ$ brings a lattice onto
itself, $2 \cos θ$ is the sum of the diagonal of its matrix in lattice steps. So it is a whole
number, and it is one of $-2, -1, 0, 1, 2$. -/
@[book "der:wlp-only-five-orders"]
theorem two_cos_whole (h : LatticeTurn M θ) :
    2 * cos θ = (M.trace : ℤ) ∧ -2 ≤ M.trace ∧ M.trace ≤ 2 := by
  obtain ⟨Q, hQ, h⟩ := h
  have e : 2 * cos θ = (M.trace : ℤ) := by
    have h1 : (M.map (Int.cast : ℤ → ℝ)).trace = (turn θ).trace := by
      rw [h, trace_mul_comm, ← Matrix.mul_assoc,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul]
    simp only [trace_fin_two, map_apply, turn, of_apply, cons_val_zero, cons_val_one] at h1 ⊢
    push_cast
    linarith
  refine ⟨e, ?_, ?_⟩
  · have : (-2 : ℝ) ≤ (M.trace : ℤ) := by rw [← e]; linarith [neg_one_le_cos θ]
    exact_mod_cast this
  · have : ((M.trace : ℤ) : ℝ) ≤ 2 := by rw [← e]; linarith [cos_le_one θ]
    exact_mod_cast this

/-- The square of a matrix with the determinant 1, by the sum of its diagonal. -/
theorem sq_eq (hd : M.det = 1) : M ^ 2 = M.trace • M - 1 := by
  rw [det_fin_two] at hd
  rw [pow_two]
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two,
    Matrix.one_apply]
  revert i j
  simp only [Fin.forall_fin_two, reduceIte, zero_ne_one, one_ne_zero]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | ring1 | linear_combination -hd

/-- **Derivation (only five orders).** A turn that brings a flat lattice onto itself has the order
1, 2, 3, 4 or 6. No other order is possible. That each of the five happens is not in the
proof. -/
@[book "der:wlp-only-five-orders"]
theorem only_five_orders (h : LatticeTurn M θ) : orderOf M ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨e, l, u⟩ := two_cos_whole h
  obtain ⟨Q, hQ, h⟩ := h
  have hQ' := (isUnit_iff_isUnit_det Q).mp hQ
  have inj : Function.Injective fun N : Matrix (Fin 2) (Fin 2) ℤ => N.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_injective Int.cast_injective
  have hd : M.det = 1 := by
    have h1 : (M.map (Int.cast : ℤ → ℝ)).det = 1 := by
      rw [h, det_mul, det_mul, mul_right_comm, ← det_mul, mul_nonsing_inv _ hQ', det_one, one_mul,
        turn, det_fin_two_of]
      linarith [sin_sq_add_cos_sq θ]
    have h2 : ((M.det : ℤ) : ℝ) = 1 := by
      rw [← h1]
      exact (Int.cast_det M)
    exact_mod_cast h2
  have s := sq_eq hd
  -- a turn with the sum 2 or -2 is a turn by 0 or by half a circle
  have ends : ∀ c : ℤ, c ^ 2 = 1 → cos θ = c → M = c • 1 := by
    intro c hc h1
    have h1' : (c : ℝ) ^ 2 = 1 := by exact_mod_cast hc
    have h2 : sin θ = 0 := by
      have := sin_sq_add_cos_sq θ
      rw [h1, h1'] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    have h3 : turn θ = (c : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [turn, h1, h2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    apply inj
    change M.map (Int.cast : ℤ → ℝ) = (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)
    rw [h, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv _ hQ']
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Int.cast_mul, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have key : M ^ 4 = 1 ∨ M ^ 6 = 1 := by
    have h2 : M.trace = -2 ∨ M.trace = -1 ∨ M.trace = 0 ∨ M.trace = 1 ∨ M.trace = 2 := by omega
    rcases h2 with t | t | t | t | t
    · left
      rw [t] at e
      rw [ends (-1) (by norm_num) (by push_cast at e ⊢; linarith), neg_smul, one_smul,
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow]
    · right
      rw [t] at s
      have h3 : M ^ 3 = 1 := by
        rw [pow_succ, s]
        simp only [neg_smul, one_smul, sub_mul, neg_mul, one_mul, ← pow_two, s]
        abel
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
    · left
      rw [t, zero_smul, zero_sub] at s
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, s, neg_one_sq]
    · right
      rw [t, one_smul] at s
      have h3 : M ^ 3 = -1 := by
        rw [pow_succ, s, sub_mul, one_mul, ← pow_two, s]
        abel
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, neg_one_sq]
    · left
      rw [t] at e
      rw [ends 1 (by norm_num) (by push_cast at e ⊢; linarith), one_smul, one_pow]
  rcases key with k | k
  · have h4 : orderOf M ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one k,
      by norm_num⟩
    revert h4
    generalize orderOf M = n
    intro h4
    have : n ∈ ({1, 2, 4} : Finset ℕ) := by rwa [show Nat.divisors 4 = {1, 2, 4} by decide] at h4
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  · have h4 : orderOf M ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one k,
      by norm_num⟩
    revert h4
    generalize orderOf M = n
    intro h4
    have : n ∈ ({1, 2, 3, 6} : Finset ℕ) := by
      rwa [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at h4
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega

end Chemistry3.F7
