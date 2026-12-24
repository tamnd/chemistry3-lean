/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# A1 Chapter 4: Speciation

This module states and proves the Lean boxes of Chapter 4 of the volume A1, for an acid with any
number `n` of protons.

* The shares of the forms add up to one, and two neighbours stand in the ratio `K / h`.
* The mean charge grows with each step of the pH.
* The balance of charge closes at one pH, and at no other, for any mixture of acids.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.A1

open Finset Set Ladder

/-- The share of the form that has lost `i` of the `n` protons. The constant `K i` belongs to the
step from the form that has lost `i` protons to the form that has lost `i + 1`. Such a step goes
more easily when `h` is small, so the ladder of `Chemistry3.Ladder` climbs with one over `h`. -/
noncomputable def formShare (n : ℕ) (K : ℕ → ℝ) (h : ℝ) (i : ℕ) : ℝ := share n K h⁻¹ i

/-- The mean number of protons that a molecule has given away. -/
noncomputable def meanCharge (n : ℕ) (K : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), i * formShare n K h i

variable {n : ℕ} {K : ℕ → ℝ} {h : ℝ}

/-- **Derivation (the share of each form), the sum.** The shares of all forms add up to 1, at each
pH. -/
@[book "der:spc-shares"]
theorem shares_sum_one (hK : ∀ i, 0 < K i) (hh : 0 < h) :
    ∑ i ∈ range (n + 1), formShare n K h i = 1 :=
  sum_share hK (inv_pos.mpr hh).le

/-- **Derivation (the share of each form), one rung.** The form that has lost one proton more is
$K/h$ times as common as its neighbour. -/
@[book "der:spc-shares"]
theorem share_next (i : ℕ) : formShare n K h (i + 1) = K i / h * formShare n K h i := by
  rw [formShare, share_succ, div_eq_mul_inv, formShare]

/-- **Derivation (the surplus only falls), the mean charge.** An acid with at least one
proton gives away more protons when $h$ gets smaller, that is, when the pH rises. -/
@[book "der:spc-one-ph"]
theorem mean_charge_grows (hn : 0 < n) (hK : ∀ i, 0 < K i) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    meanCharge n K b < meanCharge n K a :=
  meanRung_lt hn hK (inv_pos.mpr (ha.trans hab)).le ((inv_lt_inv₀ (ha.trans hab) ha).mpr hab)

theorem meanCharge_nonneg (hK : ∀ i, 0 < K i) (hh : 0 < h) : 0 ≤ meanCharge n K h :=
  meanRung_nonneg hK (inv_pos.mpr hh).le

theorem meanCharge_le (hK : ∀ i, 0 < K i) (hh : 0 < h) : meanCharge n K h ≤ n :=
  meanRung_le hK (inv_pos.mpr hh).le

/-- The surplus of plus charge at `h`. The solution holds any number of acids: the acid `k` has
`n k` protons, the constants `K k` and `c k` moles in a litre. The number `s` is the charge of all
ions that do not change with the pH, as sodium with plus and chloride with minus. -/
noncomputable def surplus {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ι → ℕ → ℝ) (c : ι → ℝ)
    (Kw s h : ℝ) : ℝ :=
  s + h - ∑ k, meanCharge (n k) (K k) h * c k - Kw / h

/-- **Derivation (the surplus only falls).** When $h$ gets smaller, the surplus of plus charge gets
smaller, for any mixture of acids. -/
@[book "der:spc-one-ph"]
theorem surplus_falls {ι : Type*} [Fintype ι] {n : ι → ℕ} {K : ι → ℕ → ℝ} {c : ι → ℝ} {Kw s : ℝ}
    (hK : ∀ k i, 0 < K k i) (hKw : 0 < Kw) (hc : ∀ k, 0 ≤ c k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : surplus n K c Kw s a < surplus n K c Kw s b := by
  have h1 : ∑ k, meanCharge (n k) (K k) b * c k ≤ ∑ k, meanCharge (n k) (K k) a * c k := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hc k)
    rcases Nat.eq_zero_or_pos (n k) with h0 | h0
    · simp [meanCharge, h0]
    · exact (mean_charge_grows h0 (hK k) ha hab).le
  have h2 : Kw / b < Kw / a := div_lt_div_of_pos_left hKw ha hab
  simp only [surplus]
  linarith

/-- **Derivation (the surplus only falls), exactly one answer.** For any mixture of acids and of
ions that do not change with the pH, the balance of charge holds for exactly one positive $h$. -/
@[book "der:spc-one-ph"]
theorem one_ph_closes {ι : Type*} [Fintype ι] {n : ι → ℕ} {K : ι → ℕ → ℝ} {c : ι → ℝ} {Kw : ℝ}
    (s : ℝ) (hK : ∀ k i, 0 < K k i) (hKw : 0 < Kw) (hc : ∀ k, 0 ≤ c k) :
    ∃! h, 0 < h ∧ s + h = ∑ k, meanCharge (n k) (K k) h * c k + Kw / h := by
  -- the surplus has both signs
  set a : ℝ := Kw / (|s| + 1 + Kw) with ha
  set b : ℝ := ∑ k, (n k : ℝ) * c k + Kw + 1 + |s| with hb
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have ha0 : 0 < a := div_pos hKw (by linarith)
  have ha1 : a ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hnc : 0 ≤ ∑ k, (n k : ℝ) * c k := sum_nonneg fun k _ => mul_nonneg (n k).cast_nonneg (hc k)
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hgapa : surplus n K c Kw s a ≤ 0 := by
    have h1 : Kw / a = |s| + 1 + Kw := by rw [ha, div_div_cancel₀ hKw.ne']
    have h2 : 0 ≤ ∑ k, meanCharge (n k) (K k) a * c k :=
      sum_nonneg fun k _ => mul_nonneg (meanCharge_nonneg (hK k) ha0) (hc k)
    have h3 := le_abs_self s
    simp only [surplus]
    rw [h1]
    linarith
  have hgapb : 0 ≤ surplus n K c Kw s b := by
    have h1 : Kw / b ≤ Kw := div_le_self hKw.le hb1
    have h2 : ∑ k, meanCharge (n k) (K k) b * c k ≤ ∑ k, (n k : ℝ) * c k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (meanCharge_le (hK k) hb0) (hc k)
    have h3 := neg_abs_le s
    simp only [surplus]
    linarith
  have hcont : ContinuousOn (surplus n K c Kw s) (Icc a b) := by
    have hne (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha0.trans_le hx.1
    have hmean (k : ι) : ContinuousOn (fun x => meanCharge (n k) (K k) x) (Icc a b) :=
      (continuousOn_meanRung (hK k)).comp (continuousOn_id.inv₀ fun x hx => (hne x hx).ne')
        fun x hx => (inv_pos.mpr (hne x hx)).le
    have hall : ContinuousOn (fun x => ∑ k, meanCharge (n k) (K k) x * c k) (Icc a b) :=
      continuousOn_finsetSum _ fun k _ => (hmean k).mul continuousOn_const
    exact ((continuousOn_const.add continuousOn_id).sub hall).sub
      (continuousOn_const.div continuousOn_id fun x hx => (hne x hx).ne')
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (ha1.trans hb1) hcont ⟨hgapa, hgapb⟩
  have hxpos : 0 < x := ha0.trans_le hx.1
  have hzero (y : ℝ) : s + y = ∑ k, meanCharge (n k) (K k) y * c k + Kw / y ↔
      surplus n K c Kw s y = 0 := by
    simp only [surplus]
    constructor <;> intro h <;> linarith
  refine ⟨x, ⟨hxpos, (hzero x).mpr hx0⟩, ?_⟩
  rintro y ⟨hy, hyeq⟩
  rw [hzero] at hyeq
  rcases lt_trichotomy y x with hlt | heq | hlt
  · have := surplus_falls (n := n) (s := s) hK hKw hc hy hlt
    linarith
  · exact heq
  · have := surplus_falls (n := n) (s := s) hK hKw hc hxpos hlt
    linarith

end Chemistry3.A1
