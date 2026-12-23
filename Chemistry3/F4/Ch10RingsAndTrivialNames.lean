/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Chemistry3.Core

/-!
# F4 Chapter 10: Rings and Trivial Names

This module states and proves the Lean box of Chapter 10 of the volume F4.

* Two groups on a flat ring: two drawings show the same molecule exactly when the number of steps
  between the groups is the same. A ring of six corners has three forms, and a ring of `n` equal
  corners has `n / 2`, without the rest of the division.

The corners of a ring with `n` corners are the numbers of `ZMod n`, so that after the last corner
comes the first one again. A turn adds the same number to each corner. A flip takes each corner away
from a fixed number.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F4

/-- A drawing: the corner of the one group and the corner of the other. -/
abbrev TwoGroups (n : ℕ) : Type := ZMod n × ZMod n

/-- Two drawings show the same molecule: a turn or a flip of the ring brings the one to the
other. -/
def SameForm {n : ℕ} (P Q : TwoGroups n) : Prop :=
  ∃ c, Q = (P.1 + c, P.2 + c) ∨ Q = (c - P.1, c - P.2)

/-- The number of steps between the two groups along the ring, the short way. -/
def steps {n : ℕ} (P : TwoGroups n) : ℕ := (P.2 - P.1).valMinAbs.natAbs

/-- **Derivation (three forms, no more and no fewer), the steps.** Two drawings show the same
molecule when, and only when, the two groups are the same number of steps apart. -/
@[book "der:rin-three"]
theorem sameForm_iff {n : ℕ} (P Q : TwoGroups n) : SameForm P Q ↔ steps P = steps Q := by
  rw [steps, steps, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]
  constructor
  · rintro ⟨c, rfl | rfl⟩
    · exact Or.inl (add_sub_add_right_eq_sub _ _ _).symm
    · refine Or.inr ?_
      change P.2 - P.1 = -(c - P.2 - (c - P.1))
      abel
  · rintro (h | h)
    · refine ⟨Q.1 - P.1, Or.inl (Prod.ext ?_ ?_)⟩
      · exact (add_sub_cancel _ _).symm
      · change Q.2 = P.2 + (Q.1 - P.1)
        rw [show P.2 = P.1 + (Q.2 - Q.1) from sub_eq_iff_eq_add'.mp h]
        abel
    · refine ⟨Q.1 + P.1, Or.inr (Prod.ext ?_ ?_)⟩
      · exact (add_sub_cancel_right _ _).symm
      · change Q.2 = Q.1 + P.1 - P.2
        rw [show P.2 = P.1 + -(Q.2 - Q.1) from sub_eq_iff_eq_add'.mp h]
        abel

/-- **Derivation (three forms, no more and no fewer), equal groups.** It does not matter which of
the two groups is which: when they change places, the molecule is the same. So the count is the same
for two equal groups and for two different ones. -/
@[book "der:rin-three"]
theorem sameForm_swap {n : ℕ} (P : TwoGroups n) : SameForm P P.swap :=
  ⟨P.1 + P.2, Or.inr (Prod.ext (add_sub_cancel_left _ _).symm (add_sub_cancel_right _ _).symm)⟩

/-- On a ring with `n` corners the two groups can be 1, 2 and so on up to `n / 2` steps apart. -/
theorem image_steps (n : ℕ) [NeZero n] :
    (Finset.univ.filter fun P : TwoGroups n => P.1 ≠ P.2).image steps = Finset.Icc 1 (n / 2) := by
  ext k
  rw [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨Nat.one_le_iff_ne_zero.mpr fun h => (Finset.mem_filter.mp hP).2 ?_,
      ZMod.natAbs_valMinAbs_le _⟩
    exact (sub_eq_zero.mp ((ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp h))).symm
  · rintro ⟨h1, h2⟩
    have h : steps ((0, k) : TwoGroups n) = k := by
      change ((k : ZMod n) - 0).valMinAbs.natAbs = k
      rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half h2, Int.natAbs_natCast]
    refine ⟨(0, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩, h⟩
    have h3 : (k : ZMod n).valMinAbs = 0 := (ZMod.valMinAbs_eq_zero _).mpr h0.symm
    rw [ZMod.valMinAbs_natCast_of_le_half h2] at h3
    omega

/-- **Derivation (three forms, no more and no fewer), the count.** Two groups on two corners of a
ring with `n` equal corners have `n / 2` forms, without the rest of the division. -/
@[book "der:rin-three"]
theorem card_forms (n : ℕ) [NeZero n] :
    ((Finset.univ.filter fun P : TwoGroups n => P.1 ≠ P.2).image steps).card = n / 2 := by
  rw [image_steps, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Derivation (three forms, no more and no fewer).** On a ring of six corners the two groups are
one, two or three steps apart, and there is no other form. -/
@[book "der:rin-three"]
theorem three_forms :
    (Finset.univ.filter fun P : TwoGroups 6 => P.1 ≠ P.2).image steps = {1, 2, 3} := by
  rw [image_steps]
  decide

end Chemistry3.F4
