/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Chemistry3.Core

/-!
# T1 Chapter 4: Balances with Reactions

The table of the atoms is a matrix with a row for each element and a column for each substance. A
reaction is a list of numbers, one for each substance, that keeps each kind of atom. Lean counts
how many of such lists can be independent.
-/

namespace Chemistry3.T1

open Module

variable {E S : Type*} [Fintype E] [Fintype S] [DecidableEq S]

/-- **Theorem (how many new reactions the atoms allow).** There are $n$ substances, and $r$ is the
number of independent rows in the table of the atoms. Reactions that are independent and that keep
all atoms are at most $n - r$ in number. -/
@[book "thm:rxb-count"]
theorem reactions_at_most (A : Matrix E S ℚ) {ι : Type*} [Fintype ι] (v : ι → S → ℚ)
    (hv : ∀ i, A.mulVec (v i) = 0) (hi : LinearIndependent ℚ v) :
    Fintype.card ι ≤ Fintype.card S - A.rank := by
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 : finrank ℚ (S → ℚ) = Fintype.card S := finrank_fintype_fun_eq_card ℚ
  have h3 : A.rank = finrank ℚ (LinearMap.range A.mulVecLin) := rfl
  let w : ι → LinearMap.ker A.mulVecLin := fun i => ⟨v i, hv i⟩
  have hw : LinearIndependent ℚ w :=
    LinearIndependent.of_comp (LinearMap.ker A.mulVecLin).subtype hi
  have h4 := hw.fintype_card_le_finrank
  omega

/-- **Theorem (how many new reactions the atoms allow), the number is reached.** There are $n - r$
independent lists of numbers that keep all atoms. Lean does not say that each of them runs in a
flask. -/
@[book "thm:rxb-count"]
theorem reactions_reached (A : Matrix E S ℚ) :
    ∃ v : Fin (Fintype.card S - A.rank) → S → ℚ,
      (∀ i, A.mulVec (v i) = 0) ∧ LinearIndependent ℚ v := by
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 : finrank ℚ (S → ℚ) = Fintype.card S := finrank_fintype_fun_eq_card ℚ
  have h3 : A.rank = finrank ℚ (LinearMap.range A.mulVecLin) := rfl
  have h4 : finrank ℚ (LinearMap.ker A.mulVecLin) = Fintype.card S - A.rank := by omega
  let b := finBasisOfFinrankEq ℚ (LinearMap.ker A.mulVecLin) h4
  exact ⟨fun i => (b i : S → ℚ), fun i => (b i).2,
    b.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype
      (LinearMap.ker A.mulVecLin).ker_subtype⟩

end Chemistry3.T1
