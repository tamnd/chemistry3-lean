/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Chemistry3.Core

/-!
# P2 Chapter 1: What Does an Equation Promise?

This module states and proves the Lean boxes of Chapter 1 of the volume P2.

* A reaction equation is balanced when each element has as many atoms on the left as on the right,
  and when the two sides have the same charge. This is the same as a vector of whole numbers in the
  kernel of the composition matrix.
* When the kernel has rank 1, one set of smallest whole numbers balances the equation, and each
  other set is a multiple of it.
* An example: the slow step of the vitamin C clock, where the atoms alone do not fix the
  coefficients and the charge does.
* The amounts of all species follow from one number, the extent of reaction. They keep the atoms and
  the charge, and the species that runs out first sets the largest extent.

The composition matrix `N` has one column for each species and one row for each thing that a
reaction keeps: a row for each element, with the number of its atoms in one particle of the species,
and a row for the charge of the particle. That a reaction keeps atoms and charge is the assumption.
Lean checks the algebra. It does not check that a balanced equation is a reaction that runs.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P2

open Matrix

variable {E S : Type*} [Fintype S]

/-- **Definition (balanced equation).** The number $a_s$ stands before the species $s$ on the left
of a reaction equation, and $b_s$ on the right; it is zero for a species that is not there. The
equation is balanced when the two sides agree in each row of the composition matrix $N$: in the
number of atoms of each element, and in the charge. -/
@[book "def:eqp-balanced"]
def Balanced (N : Matrix E S ℤ) (a b : S → ℕ) : Prop :=
  ∀ e, ∑ s, N e s * a s = ∑ s, N e s * b s

/-- **Derivation (balancing is a kernel).** An equation with the coefficients $a$ on the left and
$b$ on the right is balanced when, and only when, the vector of whole numbers $\nu = b - a$ is in
the kernel of the composition matrix: $N\nu = 0$. In $\nu$ a species that the reaction uses up has a
negative number, and a species that it makes has a positive one. -/
@[book "der:eqp-kernel"]
theorem balanced_iff_mem_ker (N : Matrix E S ℤ) (a b : S → ℕ) :
    Balanced N a b ↔ (fun s => (b s : ℤ) - a s) ∈ LinearMap.ker N.mulVecLin := by
  simp only [Balanced, LinearMap.mem_ker, mulVecLin_apply, funext_iff, mulVec, dotProduct,
    mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

/-- **Derivation (balancing is a kernel).** Each vector of whole numbers $\nu$ in the kernel of the
composition matrix gives a balanced equation: write the species with a negative number on the left,
those with a positive number on the right, and leave out the minus signs. -/
@[book "der:eqp-kernel"]
theorem balanced_of_mem_ker (N : Matrix E S ℤ) (ν : S → ℤ)
    (hν : ν ∈ LinearMap.ker N.mulVecLin) :
    Balanced N (fun s => (-ν s).toNat) fun s => (ν s).toNat := by
  rw [balanced_iff_mem_ker]
  convert hν using 2 with s
  omega

/-- **Proposition (the smallest whole numbers).** Suppose that the balanced vectors of a reaction
have rank 1. Then there is a vector $\nu$ of whole numbers, not zero, such that the balanced vectors
are the whole multiples $m\nu$ and no others. Only $\nu$ and $-\nu$ have this property, and $-\nu$
is the same equation read from right to left. -/
@[book "prop:eqp-smallest"]
theorem exists_smallest_coefficients (N : Matrix E S ℤ)
    (h : Module.finrank ℤ (LinearMap.ker N.mulVecLin) = 1) :
    ∃ ν : S → ℤ, ν ≠ 0 ∧ (∀ μ : S → ℤ, N *ᵥ μ = 0 ↔ ∃ m : ℤ, μ = m • ν) ∧
      ∀ ν' : S → ℤ, (∀ μ : S → ℤ, N *ᵥ μ = 0 ↔ ∃ m : ℤ, μ = m • ν') → ν' = ν ∨ ν' = -ν := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h
  have hker : ∀ μ : S → ℤ, N *ᵥ μ = 0 ↔ ∃ m : ℤ, μ = m • (v : S → ℤ) := by
    intro μ
    constructor
    · intro hμ
      obtain ⟨m, hm⟩ := hv ⟨μ, by simpa using hμ⟩
      exact ⟨m, by simpa using (congrArg Subtype.val hm).symm⟩
    · rintro ⟨m, rfl⟩
      have := v.2
      rw [LinearMap.mem_ker, mulVecLin_apply] at this
      rw [mulVec_smul, this, smul_zero]
  have hv0' : (v : S → ℤ) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  refine ⟨v, hv0', hker, fun ν' hν' => ?_⟩
  obtain ⟨m, hm⟩ := (hker ν').mp ((hν' ν').mpr ⟨1, (one_smul ℤ ν').symm⟩)
  obtain ⟨m', hm'⟩ := (hν' v).mp ((hker v).mpr ⟨1, (one_smul ℤ _).symm⟩)
  have hmm : m' * m = 1 := by
    have h1 : (m' * m - 1) • (v : S → ℤ) = 0 := by
      rw [sub_smul, mul_smul, ← hm, ← hm', one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv0')
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmm with ⟨-, h1⟩ | ⟨-, h1⟩
  · left; rw [hm, h1, one_smul]
  · right; rw [hm, h1, neg_one_smul]

/-! ### One number runs the reaction -/

/-- **Derivation (the extent keeps the atoms and the charge).** The vector of whole numbers $\nu$
balances the equation. The amounts at the start are $n_0$, and the reaction has gone as far as the
extent $\xi$, so the amount of each species $s$ is $n_0(s) + \nu_s\,\xi$. Then each row of the
composition matrix has the same total as at the start: the amount of the atoms of each element, and
the charge. The start and $\xi$ can be any numbers. -/
@[book "der:eqp-extent"]
theorem extent_keeps_atoms (N : Matrix E S ℤ) (ν : S → ℤ) (hν : N *ᵥ ν = 0) (n₀ : S → ℝ) (ξ : ℝ)
    (e : E) : ∑ s, (N e s : ℝ) * (n₀ s + ν s * ξ) = ∑ s, (N e s : ℝ) * n₀ s := by
  have h : ∑ s, N e s * ν s = 0 := congrFun hν e
  have h' : ∑ s, (N e s : ℝ) * ν s = 0 := by exact_mod_cast h
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, h', zero_mul, add_zero]

omit [Fintype S] in
/-- **Derivation (how far a reaction can go).** The amounts $n_0$ at the start are not negative, and
the extent $\xi$ is not negative. No amount $n_0(s) + \nu_s\,\xi$ is below zero when, and only when,
$\xi \le n_0(s)/|\nu_s|$ for each species $s$ that the reaction uses up. So the smallest of these
limits is the largest extent. Whether the reaction goes so far is a question for the flask. -/
@[book "der:eqp-extent"]
theorem extent_le_iff (ν : S → ℤ) {n₀ : S → ℝ} (hn : ∀ s, 0 ≤ n₀ s) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∀ s, 0 ≤ n₀ s + ν s * ξ) ↔ ∀ s, ν s < 0 → ξ ≤ n₀ s / |(ν s : ℝ)| := by
  refine forall_congr' fun s => ?_
  rcases lt_or_ge (ν s) 0 with hs | hs
  · have hs' : (ν s : ℝ) < 0 := by exact_mod_cast hs
    simp only [hs, forall_true_left]
    rw [abs_of_neg hs', le_div_iff₀ (neg_pos.mpr hs')]
    constructor <;> intro h <;> linarith
  · have hs' : (0 : ℝ) ≤ ν s := by exact_mod_cast hs
    have := hn s
    simp only [not_lt.mpr hs, IsEmpty.forall_iff, iff_true]
    positivity

/-! ### An example: the ethanol flame -/

/-- The composition matrix of the ethanol flame. The columns are ethanol $\mathrm{C_2H_6O}$, oxygen
$\mathrm{O_2}$, carbon dioxide $\mathrm{CO_2}$ and water $\mathrm{H_2O}$. The rows are the atoms of
C, H and O. No particle has a charge, so the row of the charge is left out. -/
def ethanolComposition : Matrix (Fin 3) (Fin 4) ℤ :=
  !![2, 0, 1, 0;
     6, 0, 0, 2;
     1, 2, 2, 1]

/-- **Derivation (the equation of the ethanol flame).** Ethanol and oxygen give carbon dioxide and
water. The balanced equation is
$\mathrm{C_2H_6O} + 3\,\mathrm{O_2} \to 2\,\mathrm{CO_2} + 3\,\mathrm{H_2O}$, and each other way to
balance these four species with whole numbers is a whole multiple of it. -/
@[book "der:eqp-kernel"]
theorem ethanol_balanced_iff (ν : Fin 4 → ℤ) :
    ethanolComposition *ᵥ ν = 0 ↔ ∃ m : ℤ, ν = m • ![-1, -3, 2, 3] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [ethanolComposition, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    refine ⟨-ν 0, ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨m, rfl⟩
    ext i
    fin_cases i <;> simp [ethanolComposition, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-! ### An example: the slow step of the vitamin C clock -/

/-- The composition matrix of hydrogen peroxide, iodide, the hydrogen ion, iodine and water. The
columns are $\mathrm{H_2O_2}$, $\mathrm{I^-}$, $\mathrm{H^+}$, $\mathrm{I_2}$ and $\mathrm{H_2O}$.
The rows are the atoms of H, O and I, and the charge. -/
def clockComposition : Matrix (Fin 4) (Fin 5) ℤ :=
  !![2, 0, 1, 0, 2;
     2, 0, 0, 0, 1;
     0, 1, 0, 2, 0;
     0, -1, 1, 0, 0]

/-- **Derivation (the equation of the slow step).** Hydrogen peroxide, iodide and the hydrogen ion
give iodine and water. The balanced equation is
$\mathrm{H_2O_2} + 2\,\mathrm{I^-} + 2\,\mathrm{H^+} \to \mathrm{I_2} + 2\,\mathrm{H_2O}$, and each
other way to balance these five species is a whole multiple of it. -/
@[book "der:eqp-clock"]
theorem clock_balanced_iff (ν : Fin 5 → ℤ) :
    clockComposition *ᵥ ν = 0 ↔ ∃ m : ℤ, ν = m • ![-1, -2, -2, 1, 2] := by
  simp only [clockComposition, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct,
    Fin.sum_univ_succ]
  -- the entry of iodine gives `m = ν 3`, and `simp` puts that in for `m`
  simp
  omega

/-- **Derivation (the atoms alone do not fix the equation).** In
$\mathrm{H_2O_2} + 2\,\mathrm{H^+} \to 2\,\mathrm{H_2O}$ the atoms of H, O and I agree on both
sides, but the charge does not: it is $+2$ on the left and $0$ on the right. So the row of the
charge is necessary. -/
@[book "der:eqp-clock-charge"]
theorem clock_atoms_without_charge :
    (∀ e : Fin 3, (clockComposition *ᵥ ![-1, 0, -2, 0, 2]) e.castSucc = 0) ∧
      (clockComposition *ᵥ ![-1, 0, -2, 0, 2]) 3 = -2 := by
  decide

end Chemistry3.P2
