/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Chemistry3.Core

/-!
# P1 Chapter 14: Sticky Molecules

This module states and proves the Lean box of Chapter 14 of the volume P1: in ice there are two
hydrogen bonds for each molecule.

The molecules are the vertices of a finite graph and the hydrogen bonds are its edges. The graph has
no surface, so it stands for a piece of a crystal that closes on itself. That each molecule in ice
has four neighbours is measured and goes in as an assumption.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

/-- **Derivation (two bonds for each molecule).** When each molecule has a hydrogen bond to exactly
four others, the number of the bonds is two times the number of the molecules. -/
@[book "der:sti-ice-count"]
theorem ice_bonds {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (four : ∀ v, G.degree v = 4) : G.edgeFinset.card = 2 * Fintype.card V := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [four, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

end Chemistry3.P1
