/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Chemistry3.F3.Ch09ALineThroughPoints

/-!
# F3 Chapter 10: Outliers

This module states and proves the Lean boxes of Chapter 10 of the volume F3.

* The median of an odd number of readings. When `j` readings change, and `j` is less than half of
  all, the median does not go farther than `j` places along the row. When more than half go beyond
  a bound, the median goes with them.
* No reading of `N` is farther from the mean than `(N - 1) / √N` standard deviations. A reading is
  just so far away when all others are equal.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F3

open Finset Real

/-! ### The value in the middle -/

section Median

variable {k : ℕ} {x y : Fin (2 * k + 1) → ℝ} {m m' : ℝ}

/-- The number `m` is the median of the `2 k + 1` readings `x`: it is one of them, at most `k`
readings are smaller, and at most `k` are larger. -/
structure IsMedian (x : Fin (2 * k + 1) → ℝ) (m : ℝ) : Prop where
  reading : ∃ i, x i = m
  below : #{i | x i < m} ≤ k
  above : #{i | m < x i} ≤ k

/-- The place in the middle of a row of `2 k + 1`, when the count begins with 0. -/
def middle (k : ℕ) : Fin (2 * k + 1) := ⟨k, by omega⟩

/-- When the readings stand in the order of their size, the one in the middle is the median. -/
theorem isMedian_middle (hx : Monotone x) : IsMedian x (x (middle k)) where
  reading := ⟨middle k, rfl⟩
  below := by
    have h : #(Iio (middle k)) = k := Fin.card_Iio _
    exact (card_le_card fun i hi => mem_Iio.mpr (hx.reflect_lt (mem_filter.mp hi).2)).trans h.le
  above := by
    have h : #(Ioi (middle k)) = 2 * k + 1 - 1 - k := Fin.card_Ioi _
    refine (card_le_card fun i hi => mem_Ioi.mpr (hx.reflect_lt (mem_filter.mp hi).2)).trans ?_
    omega

theorem IsMedian.le (h : IsMedian x m) (h' : IsMedian x m') : m' ≤ m := by
  by_contra hcon
  have hlt : m < m' := not_le.mp hcon
  have h1 : #{i | ¬ m < x i} ≤ k :=
    (card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ i, (not_lt.mp (mem_filter.mp hi).2).trans_lt hlt⟩).trans h'.below
  have h2 := card_filter_add_card_filter_not (s := univ) fun i => m < x i
  have h3 := h.above
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- There is only one median. -/
theorem IsMedian.unique (h : IsMedian x m) (h' : IsMedian x m') : m = m' :=
  le_antisymm (h'.le h) (h.le h')

/-- The order in which the readings came does not count. -/
theorem IsMedian.of_comp {σ : Equiv.Perm (Fin (2 * k + 1))} (h : IsMedian (x ∘ σ) m) :
    IsMedian x m where
  reading := by
    obtain ⟨i, hi⟩ := h.reading
    exact ⟨σ i, hi⟩
  below := by
    have e : #{i | (x ∘ σ) i < m} = #{i | x i < m} := card_equiv σ fun i => by simp
    exact e.symm.le.trans h.below
  above := by
    have e : #{i | m < (x ∘ σ) i} = #{i | m < x i} := card_equiv σ fun i => by simp
    exact e.symm.le.trans h.above

/-- The rule of the book: put the readings in the order of their size, and take the one in the
middle. -/
theorem isMedian_iff : IsMedian x m ↔ (x ∘ Tuple.sort x) (middle k) = m := by
  have h := (isMedian_middle (Tuple.monotone_sort x)).of_comp
  exact ⟨fun hm => h.unique hm, fun e => e ▸ h⟩

/-- **Derivation (why one far value cannot pull the median away).** The readings $x$ stand in the
order of their size. Change up to $j$ of them in any way, with $j \le k$ and $2k + 1$ readings in
all. The new median is not below the reading $j$ places under the old median, and not above the one
$j$ places over it. For five readings and one change it lies from $x_2$ to $x_4$. -/
@[book "der:odd-median"]
theorem median_between (hx : Monotone x) {S : Finset (Fin (2 * k + 1))} {j : ℕ} (hS : #S ≤ j)
    (hj : j ≤ k) (hy : ∀ i ∉ S, y i = x i) (hm : IsMedian y m) :
    x ⟨k - j, by omega⟩ ≤ m ∧ m ≤ x ⟨k + j, by omega⟩ := by
  constructor
  · by_contra hcon
    have hlt := not_le.mp hcon
    have h1 : Ici (⟨k - j, by omega⟩ : Fin (2 * k + 1)) \ S ⊆
        ({i | m < y i} : Finset _) := fun i hi => by
      obtain ⟨h2, h3⟩ := mem_sdiff.mp hi
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rw [hy i h3]
      exact hlt.trans_le (hx (mem_Ici.mp h2))
    have h4 := (le_card_sdiff S _).trans ((card_le_card h1).trans hm.above)
    have h5 : #(Ici (⟨k - j, by omega⟩ : Fin (2 * k + 1))) = 2 * k + 1 - (k - j) := Fin.card_Ici _
    omega
  · by_contra hcon
    have hlt := not_le.mp hcon
    have h1 : Iic (⟨k + j, by omega⟩ : Fin (2 * k + 1)) \ S ⊆
        ({i | y i < m} : Finset _) := fun i hi => by
      obtain ⟨h2, h3⟩ := mem_sdiff.mp hi
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rw [hy i h3]
      exact (hx (mem_Iic.mp h2)).trans_lt hlt
    have h4 := (le_card_sdiff S _).trans ((card_le_card h1).trans hm.below)
    have h5 : #(Iic (⟨k + j, by omega⟩ : Fin (2 * k + 1))) = k + j + 1 := Fin.card_Iic _
    omega

/-- **Derivation (why one far value cannot pull the median away), step 5.** When more than half of
the readings lie beyond a bound, the median lies beyond it too. -/
@[book "der:odd-median"]
theorem median_lost {B : ℝ} (h : k < #{i | B < y i}) (hm : IsMedian y m) : B < m := by
  by_contra hcon
  have hle := not_lt.mp hcon
  exact absurd h (not_lt.mpr ((card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ i, hle.trans_lt (mem_filter.mp hi).2⟩).trans hm.above))

end Median

variable {ι : Type*} [Fintype ι]

/-- **Derivation (why one far value cannot pull the median away), step 4.** When one reading of $N$
moves by $t$, the mean moves by $t/N$. There is no end to this. -/
@[book "der:odd-median"]
theorem average_move [DecidableEq ι] (x : ι → ℝ) (i : ι) (t : ℝ) :
    average (Function.update x i (x i + t)) = average x + t / Fintype.card ι := by
  have e : ∑ j, Function.update x i (x i + t) j = ∑ j, x j + t := by
    rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, ← add_sum_erase univ x
      (mem_univ i)]
    ring
  rw [average, average, e, add_div]

/-! ### A ceiling for every test -/

/-- The standard deviation of the readings `x`, with one less than their number. -/
noncomputable def standardDeviation (x : ι → ℝ) : ℝ :=
  √((∑ i, fromMean x i ^ 2) / (Fintype.card ι - 1))

theorem standardDeviation_pos {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) : 0 < standardDeviation x := by
  obtain ⟨i, j, hij⟩ := hx
  have h1 : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, fun h => hij (h ▸ rfl)⟩
  have h2 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast h1
  exact sqrt_pos.mpr (div_pos (sum_sq_fromMean_pos ⟨i, j, hij⟩) (sub_pos.mpr h2))

/-- The other readings together lie as far on the opposite side, and their squares are the least
when all of them are equal. -/
theorem card_mul_sq_fromMean_le (x : ι → ℝ) (i : ι) :
    Fintype.card ι * fromMean x i ^ 2 ≤ (Fintype.card ι - 1) * ∑ j, fromMean x j ^ 2 := by
  classical
  have : Nonempty ι := ⟨i⟩
  have h1 := sum_fromMean x
  rw [← add_sum_erase univ (fromMean x) (mem_univ i)] at h1
  have h2 := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := fromMean x)
  rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_pred Fintype.card_pos,
    eq_neg_of_add_eq_zero_right h1, neg_sq] at h2
  rw [← add_sum_erase univ (fun j => fromMean x j ^ 2) (mem_univ i)]
  linear_combination h2

theorem ceiling_mul {n S : ℝ} (hn : 1 < n) :
    (n - 1) / √n * √(S / (n - 1)) = √((n - 1) * S / n) := by
  have h1 : 0 < n - 1 := sub_pos.mpr hn
  have h0 : 0 < n := one_pos.trans hn
  have e : (n - 1) * S / n = ((n - 1) / √n) ^ 2 * (S / (n - 1)) := by
    rw [div_pow, sq_sqrt h0.le]
    field_simp
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]

/-- **Derivation (no reading can be farther than this).** Take $N$ readings that are not all equal.
The distance of each reading from the mean, in units of the standard deviation, is at most
$(N-1)/\sqrt{N}$. -/
@[book "der:odd-ceiling"]
theorem far_reading_le {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (i : ι) :
    |fromMean x i| / standardDeviation x ≤ (Fintype.card ι - 1) / √(Fintype.card ι) := by
  obtain ⟨a, b, hab⟩ := hx
  have h1 : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨a, b, fun h => hab (h ▸ rfl)⟩
  have h2 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast h1
  rw [div_le_iff₀ (standardDeviation_pos ⟨a, b, hab⟩), standardDeviation, ceiling_mul h2]
  refine abs_le_sqrt ?_
  rw [le_div_iff₀ (one_pos.trans h2), mul_comm]
  exact card_mul_sq_fromMean_le x i

/-- **Derivation (no reading can be farther than this), the least case.** When all other readings
are equal, the far one lies exactly at the ceiling, whether it is near or on the moon. -/
@[book "der:odd-ceiling"]
theorem far_reading_eq {x : ι → ℝ} {i : ι} {a : ℝ} (hN : 1 < Fintype.card ι) (hi : x i ≠ a)
    (ha : ∀ j, j ≠ i → x j = a) :
    |fromMean x i| / standardDeviation x = (Fintype.card ι - 1) / √(Fintype.card ι) := by
  classical
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hN i
  have hs := standardDeviation_pos (x := x) ⟨i, j, by rw [ha j hj]; exact hi⟩
  have h2 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hc (l : ι) (hl : l ∈ univ.erase i) : fromMean x l = a - average x := by
    rw [fromMean, ha l (ne_of_mem_erase hl)]
  have h3 := sum_fromMean x
  rw [← add_sum_erase univ (fromMean x) (mem_univ i), sum_congr rfl hc, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_pred Fintype.card_pos] at h3
  have h4 : ∑ l ∈ univ.erase i, fromMean x l ^ 2 =
      (Fintype.card ι - 1) * (a - average x) ^ 2 := by
    have e : ∀ l ∈ univ.erase i, fromMean x l ^ 2 = (a - average x) ^ 2 := fun l hl => by
      rw [hc l hl]
    rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_pred Fintype.card_pos]
  have h5 : (Fintype.card ι - 1) * ∑ l, fromMean x l ^ 2 =
      Fintype.card ι * fromMean x i ^ 2 := by
    rw [← add_sum_erase univ (fun l => fromMean x l ^ 2) (mem_univ i), h4]
    linear_combination ((Fintype.card ι - 1) * (a - average x) - fromMean x i) * h3
  rw [div_eq_iff hs.ne', standardDeviation, ceiling_mul h2, h5,
    mul_div_cancel_left₀ _ (one_pos.trans h2).ne', sqrt_sq_eq_abs]

end Chemistry3.F3
