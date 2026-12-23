/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Chemistry3.Core

/-!
# F4 Chapter 8: Chains and Branches

This module states and proves the Lean box of Chapter 8 of the volume F4.

* An alkane with `n` carbon atoms has `2 n + 2` hydrogen atoms, for every pattern of branches.
* Each ring takes two hydrogen atoms away.

The atoms of a molecule are the points of a graph, and its bonds are the lines. In an alkane there
is one way, and only one, from each atom to each other atom. Such a graph is a tree.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A molecule of carbon and hydrogen with single bonds only. The atoms of `C` are carbon and have
four bonds, and all other atoms are hydrogen and have one. -/
structure SingleBonds (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop where
  carbon : ∀ v ∈ C, G.degree v = 4
  hydrogen : ∀ v ∉ C, G.degree v = 1

/-- Each bond has two ends, so twice the number of bonds is the number of all ends. -/
theorem SingleBonds.ends {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (h : SingleBonds G C) : 2 * G.edgeFinset.card = 4 * C.card + Cᶜ.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_sum_compl C,
    Finset.sum_congr rfl h.carbon,
    Finset.sum_congr rfl fun v hv => h.hydrogen v (Finset.mem_compl.mp hv), Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul]
  omega

/-- **Derivation (an alkane has $2n + 2$ hydrogens).** Take any molecule of carbon and hydrogen
with single bonds and without a ring. It has two hydrogen atoms for each carbon atom, and two
more. -/
@[book "der:chn-two-n-plus-two"]
theorem hydrogens_of_alkane {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (h : SingleBonds G C) (hG : G.IsTree) : Cᶜ.card = 2 * C.card + 2 := by
  have h1 := h.ends
  have h2 := hG.card_edgeFinset
  have h3 := Finset.card_add_card_compl C
  omega

/-- **Derivation (an alkane has $2n + 2$ hydrogens), with rings.** Open bonds until no ring is left
and the molecule still holds together. The number of bonds that you opened is the number of rings,
and each of them costs two hydrogen atoms. -/
@[book "der:chn-two-n-plus-two"]
theorem hydrogens_with_rings {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    {C : Finset V} (h : SingleBonds G C) (hT : T.IsTree) (hTG : T ≤ G) :
    Cᶜ.card + 2 * (G.edgeFinset \ T.edgeFinset).card = 2 * C.card + 2 := by
  have h1 := h.ends
  have h2 := hT.card_edgeFinset
  have h3 := Finset.card_add_card_compl C
  have h4 := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG)
  omega

end Chemistry3.F4
