/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Chemistry3.Core

/-!
# F4 Chapter 5: Skeletons

This module states and proves the Lean box of Chapter 5 of the volume F4: the number of rings and
extra bonds of a molecule follows from its formula.

The atoms of a molecule are the points of a graph, and two atoms with a bond are joined by a line.
The order of a bond is 1 for a single bond, 2 for a double bond and 3 for a triple bond.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F4

open Finset

/-- The kinds of atom in the formula. -/
inductive Kind
  | carbon
  | nitrogen
  | oxygen
  | halogen
  | hydrogen
  deriving DecidableEq

/-- The number of bonds of each kind of atom. -/
def Kind.bonds : Kind → ℕ
  | .carbon => 4
  | .nitrogen => 3
  | .oxygen => 2
  | .halogen => 1
  | .hydrogen => 1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A molecule in which each atom has all its bonds. The lines of `G` say which atoms are joined,
and a line `e` stands for `order e` bonds, at least one. -/
structure FullBonds (G : SimpleGraph V) [DecidableRel G.Adj] (kind : V → Kind)
    (order : Sym2 V → ℕ) : Prop where
  one_le : ∀ e ∈ G.edgeFinset, 1 ≤ order e
  full : ∀ v, ∑ e ∈ G.edgeFinset with v ∈ e, order e = (kind v).bonds

/-- The number of atoms of the kind `k`. -/
def atoms (kind : V → Kind) (k : Kind) : ℕ := #{v | kind v = k}

/-- The number of extra bonds: one for each double bond, two for each triple bond. -/
def extraBonds (G : SimpleGraph V) [DecidableRel G.Adj] (order : Sym2 V → ℕ) : ℕ :=
  ∑ e ∈ G.edgeFinset, (order e - 1)

/-- Each bond has two ends, so the bonds of all atoms together are twice the bonds of the
molecule. -/
theorem FullBonds.ends {G : SimpleGraph V} [DecidableRel G.Adj] {kind : V → Kind}
    {order : Sym2 V → ℕ} (h : FullBonds G kind order) :
    ∑ v, (kind v).bonds = 2 * ∑ e ∈ G.edgeFinset, order e := by
  have h1 : ∀ v ∈ univ, (kind v).bonds = ∑ e ∈ G.edgeFinset, if v ∈ e then order e else 0 :=
    fun v _ => by rw [← h.full v, sum_filter]
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h2 : ({v | v ∈ e} : Finset V) = e.toFinset := by
    ext v
    rw [mem_filter, Sym2.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ v, h⟩⟩
  rw [← sum_filter, sum_const, h2,
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he), smul_eq_mul]

omit [DecidableEq V] in
theorem sum_bonds (kind : V → Kind) :
    ∑ v, (kind v).bonds + atoms kind .halogen + atoms kind .hydrogen =
      2 * Fintype.card V + 2 * atoms kind .carbon + atoms kind .nitrogen := by
  have h (k : Kind) : k.bonds + (if k = .halogen then 1 else 0) +
      (if k = .hydrogen then 1 else 0) =
        2 + 2 * (if k = .carbon then 1 else 0) + (if k = .nitrogen then 1 else 0) := by
    cases k <;> rfl
  have h2 := sum_congr (rfl : (univ : Finset V) = univ) fun v _ => h (kind v)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, smul_eq_mul, ← card_filter, ← card_filter, ← card_filter, ← card_filter,
    mul_comm (Fintype.card V) 2] at h2
  exact h2

/-- **Derivation (rings and extra bonds from a formula).** Open bonds until no ring is left and the
molecule still holds together. The number of lines that you opened is the number of rings. Twice the
number of rings and extra bonds is $2C + 2 + N - H - X$. The oxygens do not count. -/
@[book "der:ske-unsaturation"]
theorem rings_and_extra_bonds {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    {kind : V → Kind} {order : Sym2 V → ℕ} (h : FullBonds G kind order) (hT : T.IsTree)
    (hTG : T ≤ G) :
    2 * (#(G.edgeFinset \ T.edgeFinset) + extraBonds G order) + atoms kind .hydrogen +
        atoms kind .halogen = 2 * atoms kind .carbon + 2 + atoms kind .nitrogen := by
  have h1 := h.ends
  have h2 := sum_bonds kind
  have h3 := hT.card_edgeFinset
  have h4 := card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG)
  have h5 : ∑ e ∈ G.edgeFinset, order e = #G.edgeFinset + extraBonds G order := by
    have e : ∀ e ∈ G.edgeFinset, order e = 1 + (order e - 1) := fun e he => by
      have := h.one_le e he
      omega
    rw [sum_congr rfl e, sum_add_distrib, sum_const, smul_eq_mul, mul_one, extraBonds]
  omega

end Chemistry3.F4
