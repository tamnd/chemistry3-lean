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

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.A1

open Finset Set

/-- The product of the first `i` constants of the acid. The constant `K i` belongs to the step
from the form `i` to the form `i + 1`. -/
def ladder (K : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ range i, K j

/-- The term of the form that has lost `i` protons, counted against the whole molecule. -/
noncomputable def term (K : ℕ → ℝ) (h : ℝ) (i : ℕ) : ℝ := ladder K i / h ^ i

/-- The share of the form that has lost `i` of the `n` protons. -/
noncomputable def formShare (n : ℕ) (K : ℕ → ℝ) (h : ℝ) (i : ℕ) : ℝ :=
  term K h i / ∑ j ∈ range (n + 1), term K h j

/-- The mean number of protons that a molecule has given away. -/
noncomputable def meanCharge (n : ℕ) (K : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), i * formShare n K h i

variable {n : ℕ} {K : ℕ → ℝ} {h : ℝ}

theorem ladder_pos (hK : ∀ i, 0 < K i) (i : ℕ) : 0 < ladder K i := prod_pos fun j _ => hK j

theorem term_pos (hK : ∀ i, 0 < K i) (hh : 0 < h) (i : ℕ) : 0 < term K h i :=
  div_pos (ladder_pos hK i) (pow_pos hh i)

theorem terms_pos (hK : ∀ i, 0 < K i) (hh : 0 < h) : 0 < ∑ j ∈ range (n + 1), term K h j :=
  sum_pos (fun i _ => term_pos hK hh i) ⟨0, by simp⟩

/-- **Derivation (the share of each form), the sum.** The shares of all forms add up to 1, at each
pH. -/
@[book "der:spc-shares"]
theorem shares_sum_one (hK : ∀ i, 0 < K i) (hh : 0 < h) :
    ∑ i ∈ range (n + 1), formShare n K h i = 1 := by
  simp only [formShare]
  rw [← sum_div, div_self (terms_pos hK hh).ne']

/-- **Derivation (the share of each form), one rung.** The form that has lost one proton more is
$K/h$ times as common as its neighbour. -/
@[book "der:spc-shares"]
theorem share_next (hK : ∀ i, 0 < K i) (hh : 0 < h) (i : ℕ) :
    formShare n K h (i + 1) = K i / h * formShare n K h i := by
  have h1 : term K h (i + 1) = K i / h * term K h i := by
    rw [term, term, ladder, ladder, prod_range_succ, pow_succ]
    have := hh.ne'
    field_simp
  rw [formShare, formShare, h1, mul_div_assoc]

/-- The mean charge as a quotient of two sums. -/
theorem meanCharge_eq : meanCharge n K h =
    (∑ i ∈ range (n + 1), i * term K h i) / ∑ j ∈ range (n + 1), term K h j := by
  simp only [meanCharge, formShare]
  rw [sum_div]
  exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

/-- Two forms at two values of `h`: the form with fewer protons gains when `h` gets smaller. -/
theorem terms_cross (hK : ∀ i, 0 < K i) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {i j : ℕ}
    (hij : j ≤ i) : term K b i * term K a j ≤ term K a i * term K b j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : 0 < b := ha.trans_le hab
  have h1 : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha.le hab k
  have h2 : 0 < ladder K (j + k) * ladder K j := mul_pos (ladder_pos hK _) (ladder_pos hK _)
  simp only [term]
  rw [div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_left h2.le (by positivity) ?_
  calc a ^ (j + k) * b ^ j = a ^ j * b ^ j * a ^ k := by ring
    _ ≤ a ^ j * b ^ j * b ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = b ^ (j + k) * a ^ j := by ring

/-- **Derivation (the surplus only falls), the mean charge.** An acid with at least one
proton gives away more protons when $h$ gets smaller, that is, when the pH rises. -/
@[book "der:spc-one-ph"]
theorem mean_charge_grows (hn : 0 < n) (hK : ∀ i, 0 < K i) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    meanCharge n K b < meanCharge n K a := by
  have hb : 0 < b := ha.trans hab
  rw [meanCharge_eq, meanCharge_eq, div_lt_div_iff₀ (terms_pos hK hb) (terms_pos hK ha), ← sub_pos]
  -- the difference as a sum over pairs of forms
  set f : ℕ → ℕ → ℝ := fun i j => i * (term K a i * term K b j - term K b i * term K a j) with hf
  have h1 : (∑ i ∈ range (n + 1), i * term K a i) * ∑ j ∈ range (n + 1), term K b j -
      (∑ i ∈ range (n + 1), i * term K b i) * ∑ j ∈ range (n + 1), term K a j =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [hf]; ring
  have h2 : 2 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (f i j + f j i) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i), two_mul]
  have h3 (i j : ℕ) : f i j + f j i =
      ((i : ℝ) - j) * (term K a i * term K b j - term K b i * term K a j) := by
    simp only [hf]
    ring
  have h4 (i j : ℕ) : 0 ≤ f i j + f j i := by
    rw [h3]
    rcases le_total j i with hij | hij
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))
        (sub_nonneg.mpr (terms_cross hK ha hab.le hij))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij)) ?_
      have := terms_cross hK ha hab.le hij
      linarith
  have h5 : 0 < f 1 0 + f 0 1 := by
    rw [h3]
    have h6 : term K b 1 * term K a 0 < term K a 1 * term K b 0 := by
      simp only [term, pow_zero, pow_one, div_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_lt_div_of_pos_left (mul_pos (ladder_pos hK _) (ladder_pos hK _)) ha hab
    rw [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
    linarith
  have h7 : 0 < ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (f i j + f j i) :=
    sum_pos' (fun i _ => sum_nonneg fun j _ => h4 i j)
      ⟨1, by simp [hn], sum_pos' (fun j _ => h4 1 j) ⟨0, by simp, h5⟩⟩
  rw [h1]
  linarith

theorem meanCharge_nonneg (hK : ∀ i, 0 < K i) (hh : 0 < h) : 0 ≤ meanCharge n K h :=
  sum_nonneg fun i _ => mul_nonneg i.cast_nonneg (div_pos (term_pos hK hh i) (terms_pos hK hh)).le

theorem meanCharge_le (hK : ∀ i, 0 < K i) (hh : 0 < h) : meanCharge n K h ≤ n := by
  have h1 : ∑ i ∈ range (n + 1), (i : ℝ) * formShare n K h i ≤
      ∑ i ∈ range (n + 1), (n : ℝ) * formShare n K h i := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
      (div_pos (term_pos hK hh i) (terms_pos hK hh)).le
    exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  rwa [← mul_sum, shares_sum_one hK hh, mul_one] at h1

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
    have hterm (k : ι) (i : ℕ) : ContinuousOn (fun x => term (K k) x i) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow i) fun x hx => (pow_pos (hne x hx) i).ne'
    have hsum (k : ι) :
        ContinuousOn (fun x => ∑ j ∈ range (n k + 1), term (K k) x j) (Icc a b) :=
      continuousOn_finset_sum _ fun j _ => hterm k j
    have hmean (k : ι) : ContinuousOn (fun x => meanCharge (n k) (K k) x) (Icc a b) :=
      continuousOn_finset_sum _ fun i _ => continuousOn_const.mul
        ((hterm k i).div (hsum k) fun x hx => (terms_pos (hK k) (hne x hx)).ne')
    have hall : ContinuousOn (fun x => ∑ k, meanCharge (n k) (K k) x * c k) (Icc a b) :=
      continuousOn_finset_sum _ fun k _ => (hmean k).mul continuousOn_const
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
