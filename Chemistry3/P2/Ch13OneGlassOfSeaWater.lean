/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Chemistry3.Core

/-!
# P2 Chapter 13: One Glass of Sea Water

This module states and proves the Lean boxes of Chapter 13 of the volume P2.

* The total carbon and the alkalinity of a sea water fix its pH: the balance has one positive
  solution, for each pair of values.
* More dissolved carbon dioxide at the same alkalinity means less carbonate.

The assumptions are four equilibria with constants that hold for the amounts as they are, at one
temperature and salinity, and the alkalinity with the members that the chapter keeps. Lean does not
check that the sea obeys them. Ships with bottles do that.

All amounts are pure numbers of mol/kg. Each declaration that carries a statement of the book has
the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Chemistry3.P2

open Set

/-- The seven facts of a sea water with the total carbon `C`, the total boron `B` and the alkalinity
`A`. The constants `K₁` and `K₂` belong to the two protons of carbonic acid, `KB` to boric acid and
`KW` to water. The amounts are those of carbon dioxide, hydrogencarbonate, carbonate, boric acid,
borate, hydroxide, and `h` of the proton in water. -/
structure SeaWater (K₁ K₂ KB KW C B A co2 hco3 co3 boh3 boh4 oh h : ℝ) : Prop where
  /-- The first proton of carbonic acid is at equilibrium. -/
  first_proton : K₁ * co2 = h * hco3
  /-- The second proton of carbonic acid is at equilibrium. -/
  second_proton : K₂ * hco3 = h * co3
  /-- Boric acid is at equilibrium. -/
  boric_acid : KB * boh3 = h * boh4
  /-- The water is at equilibrium. -/
  water : KW = h * oh
  /-- The total carbon is the sum of its three forms. -/
  carbon : C = co2 + hco3 + co3
  /-- The total boron is the sum of its two forms. -/
  boron : B = boh3 + boh4
  /-- The alkalinity counts the protons that the bases can take. -/
  alkalinity : A = hco3 + 2 * co3 + boh4 + oh - h

/-- The alkalinity of a sea water as a function of `h` alone. -/
noncomputable def alkalinityOf (K₁ K₂ KB KW C B h : ℝ) : ℝ :=
  C * ((K₁ * h + 2 * (K₁ * K₂)) / (h ^ 2 + K₁ * h + K₁ * K₂)) + B * KB / (KB + h) + KW / h - h

/-- **Derivation (steps 1 to 3).** For a positive $h$ there are amounts that agree with the seven
facts when, and only when, the alkalinity is the function of $h$ that the chapter finds. -/
@[book "der:sea-carbonate-system"]
theorem seaWater_iff_alkalinity {K₁ K₂ KB KW C B A h : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hKB : 0 < KB) (hh : 0 < h) :
    (∃ co2 hco3 co3 boh3 boh4 oh, SeaWater K₁ K₂ KB KW C B A co2 hco3 co3 boh3 boh4 oh h) ↔
      alkalinityOf K₁ K₂ KB KW C B h = A := by
  have hD : 0 < h ^ 2 + K₁ * h + K₁ * K₂ := by positivity
  have hE : 0 < KB + h := by positivity
  constructor
  · rintro ⟨co2, hco3, co3, boh3, boh4, oh, w⟩
    have h1 : hco3 + 2 * co3 =
        C * ((K₁ * h + 2 * (K₁ * K₂)) / (h ^ 2 + K₁ * h + K₁ * K₂)) := by
      rw [← mul_div_assoc, eq_div_iff hD.ne', w.carbon]
      linear_combination (-(h + 2 * K₂)) * w.first_proton - (K₁ + 2 * h) * w.second_proton
    have h2 : boh4 = B * KB / (KB + h) := by
      rw [eq_div_iff hE.ne', w.boron]
      linear_combination -w.boric_acid
    have h3 : oh = KW / h := by
      rw [eq_div_iff hh.ne', w.water, mul_comm]
    rw [alkalinityOf, w.alkalinity, ← h1, ← h2, ← h3]
  · intro hA
    refine ⟨C * h ^ 2 / (h ^ 2 + K₁ * h + K₁ * K₂), C * (K₁ * h) / (h ^ 2 + K₁ * h + K₁ * K₂),
      C * (K₁ * K₂) / (h ^ 2 + K₁ * h + K₁ * K₂), B * h / (KB + h), B * KB / (KB + h), KW / h,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · rw [mul_div_cancel₀ _ hh.ne']
    · rw [← add_div, ← add_div, eq_div_iff hD.ne']
      ring
    · rw [← add_div, eq_div_iff hE.ne']
      ring
    · rw [← hA, alkalinityOf]
      ring

/-- When `h` grows, each base holds more protons and can take fewer. So the alkalinity falls. -/
theorem alkalinityOf_strictAntiOn {K₁ K₂ KB KW C B : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hKB : 0 < KB) (hKW : 0 < KW) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    StrictAntiOn (alkalinityOf K₁ K₂ KB KW C B) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (K₁ * b + 2 * (K₁ * K₂)) / (b ^ 2 + K₁ * b + K₁ * K₂) ≤
      (K₁ * a + 2 * (K₁ * K₂)) / (a ^ 2 + K₁ * a + K₁ * K₂) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ (b - a) * (K₁ * a * b + 2 * (K₁ * K₂) * (a + b) + K₁ * (K₁ * K₂)) := by
      positivity
    linarith
  have h2 : B * KB / (KB + b) ≤ B * KB / (KB + a) := by gcongr
  have h3 : KW / b ≤ KW / a := by gcongr
  have h4 := mul_le_mul_of_nonneg_left h1 hC
  simp only [alkalinityOf]
  linarith

/-- **Derivation (from the two counts to the pH).** Take positive constants, a total carbon and a
total boron that are not negative, and any alkalinity. Then exactly one positive $h$ agrees with the
seven facts. So the two counts fix the pH, and a search that cuts the space in half finds it. -/
@[book "der:sea-carbonate-system"]
theorem seaWater_unique {K₁ K₂ KB KW C B : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hKB : 0 < KB)
    (hKW : 0 < KW) (hC : 0 ≤ C) (hB : 0 ≤ B) (A : ℝ) :
    ∃! h : ℝ, 0 < h ∧
      ∃ co2 hco3 co3 boh3 boh4 oh, SeaWater K₁ K₂ KB KW C B A co2 hco3 co3 boh3 boh4 oh h := by
  have hanti := alkalinityOf_strictAntiOn hK₁ hK₂ hKB hKW hC hB
  -- near zero the alkalinity is above `A`
  obtain ⟨a, ha⟩ : ∃ a, a = KW / (KW + |A| + 1) := ⟨_, rfl⟩
  have hAabs : 0 ≤ |A| := abs_nonneg A
  have hden : 0 < KW + |A| + 1 := by positivity
  have ha0 : 0 < a := ha ▸ div_pos hKW hden
  have ha1 : a < 1 := by
    rw [ha, div_lt_one hden]
    linarith
  have hKWa : KW / a = KW + |A| + 1 := by
    rw [div_eq_iff ha0.ne', ha, mul_div_cancel₀ _ hden.ne']
  have hlow : A ≤ alkalinityOf K₁ K₂ KB KW C B a := by
    have h1 : 0 ≤ C * ((K₁ * a + 2 * (K₁ * K₂)) / (a ^ 2 + K₁ * a + K₁ * K₂)) := by positivity
    have h2 : 0 ≤ B * KB / (KB + a) := by positivity
    rw [alkalinityOf, hKWa]
    linarith [le_abs_self A]
  -- for a large value it is below `A`
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * C + B + KW + |A| + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hhigh : alkalinityOf K₁ K₂ KB KW C B b ≤ A := by
    have h1 : (K₁ * b + 2 * (K₁ * K₂)) / (b ^ 2 + K₁ * b + K₁ * K₂) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hK₁ hb0, sq_nonneg b]
    have h2 : B * KB / (KB + b) ≤ B := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hB hb0.le]
    have h3 : KW / b ≤ KW := div_le_self hKW.le hb1
    have h4 := mul_le_mul_of_nonneg_left h1 hC
    rw [alkalinityOf]
    linarith [neg_abs_le A]
  have hcont : ContinuousOn (alkalinityOf K₁ K₂ KB KW C B) (Icc a b) := by
    intro x hx
    have hx0 : 0 < x := ha0.trans_le hx.1
    have hD : x ^ 2 + K₁ * x + K₁ * K₂ ≠ 0 := by positivity
    have hE : KB + x ≠ 0 := by positivity
    have hx' : x ≠ 0 := hx0.ne'
    unfold alkalinityOf
    fun_prop (disch := assumption)
  obtain ⟨h, ⟨hah, -⟩, hh⟩ :=
    intermediate_value_Icc' (ha1.le.trans hb1) hcont (show A ∈ Icc _ _ from ⟨hhigh, hlow⟩)
  have hh0 : 0 < h := ha0.trans_le hah
  refine ⟨h, ⟨hh0, (seaWater_iff_alkalinity hK₁ hK₂ hKB hh0).mpr hh⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  have hy' := (seaWater_iff_alkalinity hK₁ hK₂ hKB hy0).mp hy
  exact hanti.injOn hy0 hh0 (hy'.trans hh.symm)

/-- **Derivation (more carbon dioxide, less carbonate).** Two waters have the same boron, the same
alkalinity and the same constants, and the second one has more dissolved carbon dioxide. In the
first one hydrogencarbonate is at least as much as borate, hydroxide and the free protons together,
as it is in the sea. Then the second one has less carbonate. The change may be large or small. -/
@[book "der:sea-why-carbonate-falls"]
theorem carbonate_falls {K₁ K₂ KB KW B A C co2 hco3 co3 boh3 boh4 oh h : ℝ}
    {C' co2' hco3' co3' boh3' boh4' oh' h' : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hKB : 0 < KB)
    (hKW : 0 < KW) (hh : 0 < h) (hh' : 0 < h') (hco2 : 0 < co2) (hboh4 : 0 ≤ boh4)
    (w : SeaWater K₁ K₂ KB KW C B A co2 hco3 co3 boh3 boh4 oh h)
    (w' : SeaWater K₁ K₂ KB KW C' B A co2' hco3' co3' boh3' boh4' oh' h')
    (sea : boh4 + oh + h ≤ hco3) (more : co2 < co2') : co3' < co3 := by
  by_contra hle
  have hy : co3 ≤ co3' := not_lt.mp hle
  have hz : 0 < hco3 := pos_of_mul_pos_right (w.first_proton ▸ mul_pos hK₁ hco2) hh.le
  have ho : 0 < oh := pos_of_mul_pos_right (w.water ▸ hKW) hh.le
  have hoo : h' * oh' = h * oh := w'.water.symm.trans w.water
  have hbb : (KB + h') * boh4' = (KB + h) * boh4 := by
    linear_combination KB * w.boron - KB * w'.boron + w.boric_acid - w'.boric_acid
  have hA := w.alkalinity
  have hA' := w'.alkalinity
  rcases le_or_gt h' h with hcase | hcase
  · -- fewer free protons: each member of the alkalinity is at least as large, and one is larger
    have z1 : h' * hco3 < h' * hco3' := by
      have e1 : K₁ * co2 < K₁ * co2' := by gcongr
      have e2 : h' * hco3 ≤ h * hco3 := by gcongr
      linarith [w.first_proton, w'.first_proton]
    have z2 : hco3 < hco3' := lt_of_mul_lt_mul_left z1 hh'.le
    have o1 : h' * oh ≤ h' * oh' := by
      rw [hoo]
      gcongr
    have o2 : oh ≤ oh' := le_of_mul_le_mul_left o1 hh'
    have b1 : (KB + h') * boh4 ≤ (KB + h') * boh4' := by
      rw [hbb]
      gcongr
    have b2 : boh4 ≤ boh4' := le_of_mul_le_mul_left b1 (by positivity)
    linarith
  · -- more free protons, by the factor `r`
    obtain ⟨r, hr⟩ : ∃ r, h' = r * h := ⟨h' / h, (div_mul_cancel₀ h' hh.ne').symm⟩
    have hr1 : 1 < r := by
      by_contra hn
      have : r * h ≤ 1 * h := mul_le_mul_of_nonneg_right (not_lt.mp hn) hh.le
      linarith
    have hr0 : 0 < r - 1 := sub_pos.mpr hr1
    have z1 : K₂ * (r * hco3) ≤ K₂ * hco3' := by
      have e1 : h' * co3 ≤ h' * co3' := by gcongr
      have e2 : K₂ * (r * hco3) = h' * co3 := by
        rw [hr]
        linear_combination r * w.second_proton
      linarith [w'.second_proton]
    have z2 : r * hco3 ≤ hco3' := le_of_mul_le_mul_left z1 hK₂
    have o1 : r * oh' = oh := by
      refine mul_left_cancel₀ hh.ne' ?_
      rw [hr] at hoo
      linear_combination hoo
    have o2 : 0 < oh' := pos_of_mul_pos_right (o1 ▸ ho) (by linarith)
    have o3 : 0 < (r - 1) * oh' := mul_pos hr0 o2
    have hE : 0 < KB + h' := by positivity
    have b0 : 0 ≤ boh4' := by
      refine (mul_nonneg_iff_of_pos_left hE).mp ?_
      rw [hbb]
      positivity
    have b1 : boh4 ≤ r * boh4' := by
      have e1 : (KB + h) * boh4 ≤ (KB + h) * (r * boh4') := by
        have e2 : 0 ≤ (r - 1) * (KB * boh4') := by positivity
        rw [← hbb, hr]
        linarith
      exact le_of_mul_le_mul_left e1 (by positivity)
    have b2 : (KB + h') * boh4' ≤ (KB + h') * boh4 := by
      rw [hbb]
      gcongr
    have b3 : boh4' ≤ boh4 := le_of_mul_le_mul_left b2 (by positivity)
    have g1 : (r - 1) * (boh4 + oh + h) ≤ (r - 1) * hco3 := by gcongr
    have g2 : (r - 1) * boh4' ≤ (r - 1) * boh4 := by gcongr
    have g3 : (r - 1) * oh' < (r - 1) * oh := by
      refine mul_lt_mul_of_pos_left ?_ hr0
      linarith
    rw [hr] at hA'
    linarith

end Chemistry3.P2
