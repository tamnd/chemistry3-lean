/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Chemistry3.Core

/-!
# I2 Chapter 10: Stability Constants

A metal ion takes one ligand after the other. The ladder of `Chemistry3.Core.Ladder` has the
mathematics: `K i` is the constant of the step from `i` to `i + 1` ligands, `ladder K i` is the
overall constant $\beta_i$, `share` is the share of an ion, and `meanRung` is the mean number of
ligands.
-/

namespace Chemistry3.I2

open Finset Chemistry3.Ladder

/-- **Derivation (the fall that comes from counting), the balance.** There are `N` equal places. An
ion with `n - 1` ligands, in the amount `a`, takes a ligand with a rate that is proportional to its
free places and to the free ligand `x`. An ion with `n` ligands, in the amount `b`, loses one with a
rate that is proportional to `n`. The two rates are equal when, and only when, the constant of the
step is $k (N - n + 1)/n$, where `k` is the quotient of the two rate constants. All places are
alike, and no ligand feels its neighbours. The number `n`, the amounts `a` and `x`, and the rate
constant of going are above zero. -/
@[book "der:stb-seats-and-guests"]
theorem equal_places_iff {N n kc kg a b x : ℝ} (hn : 0 < n) (hg : 0 < kg) (ha : 0 < a)
    (hx : 0 < x) :
    kc * (N - (n - 1)) * x * a = kg * n * b ↔ b / (a * x) = kc / kg * ((N - n + 1) / n) := by
  rw [div_mul_div_comm, div_eq_div_iff (mul_pos ha hx).ne' (mul_pos hg hn).ne']
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- **Derivation (the fall that comes from counting), two steps after each other.** The constant
`k` of one place is not zero. It falls out of the quotient, which is
$(N - n)n/((n + 1)(N - n + 1))$. The number `n` is above zero and below `N`. -/
@[book "der:stb-seats-and-guests"]
theorem two_steps {N n k : ℝ} (hk : k ≠ 0) (hn : 0 < n) (hN : n < N) :
    k * ((N - (n + 1) + 1) / (n + 1)) / (k * ((N - n + 1) / n)) =
      (N - n) * n / ((n + 1) * (N - n + 1)) := by
  have h1 : N - n + 1 ≠ 0 := by linarith
  have h2 : n + 1 ≠ 0 := by linarith
  have h3 : N - (n + 1) + 1 = N - n := by ring
  rw [h3]
  field_simp

/-- With `N` equal places the overall constant counts the ways to choose the places. -/
theorem ladder_equal_places (N : ℕ) (k : ℝ) (i : ℕ) :
    ladder (fun j => k * (((N : ℝ) - j) / (j + 1))) i = N.choose i * k ^ i := by
  induction i with
  | zero => simp [ladder]
  | succ i ih =>
    have h0 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (N.choose (i + 1) : ℝ) * (i + 1) = N.choose i * ((N : ℝ) - i) := by
      rcases le_or_gt i N with h | h
      · have := Nat.choose_succ_right_eq N i
        rw [← Nat.cast_sub h]
        exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self i))]
        simp
    have h2 : ladder (fun j => k * (((N : ℝ) - j) / (j + 1))) (i + 1) =
        ladder (fun j => k * (((N : ℝ) - j) / (j + 1))) i * (k * (((N : ℝ) - i) / (i + 1))) := by
      simp only [ladder, prod_range_succ]
    rw [h2, ih, pow_succ]
    field_simp
    linear_combination (-(k ^ i * k)) * h1

/-- With `N` equal places, and no other chemistry between the ligands, the share of the ion with
`i` ligands is the binomial one. -/
theorem equal_seats_binomial (N : ℕ) (k x : ℝ) (i : ℕ) :
    share N (fun j => k * (((N : ℝ) - j) / (j + 1))) x i =
      N.choose i * (k * x) ^ i / (1 + k * x) ^ N := by
  have h (j : ℕ) : weight (fun j => k * (((N : ℝ) - j) / (j + 1))) x j =
      N.choose j * (k * x) ^ j := by
    rw [weight, ladder_equal_places, mul_pow, mul_assoc]
  have hs : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (k * x) ^ j = (1 + k * x) ^ N := by
    rw [add_comm 1 (k * x), add_pow]
    exact sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
  simp only [share, h, hs]

/-- **Derivation (the share of each ion).** The amounts `c i` of the ions with `i` ligands belong to
a ladder: each step has its constant `K i`, so $c_{i+1} = K_i\,[L]\,c_i$. There is some bare metal.
Then the share of the ion with `i` ligands is $\beta_i [L]^i / \sum_j \beta_j [L]^j$, where
$\beta_i$ is the product of the first `i` constants. The amount of the metal is not in it. -/
@[book "der:stb-share-of-each"]
theorem share_of_each {n : ℕ} {K c : ℕ → ℝ} {L : ℝ} (h0 : c 0 ≠ 0)
    (hc : ∀ i, c (i + 1) = K i * L * c i) (i : ℕ) :
    c i / ∑ j ∈ range (n + 1), c j =
      ladder K i * L ^ i / ∑ j ∈ range (n + 1), ladder K j * L ^ j := by
  have h (j : ℕ) : c j = ladder K j * L ^ j * c 0 := by
    induction j with
    | zero => simp [ladder]
    | succ j ih =>
      have h2 : ladder K (j + 1) = ladder K j * K j := by simp only [ladder, prod_range_succ]
      rw [hc, ih, h2, pow_succ]
      ring
  have hs : ∑ j ∈ range (n + 1), c j = (∑ j ∈ range (n + 1), ladder K j * L ^ j) * c 0 := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => h j
  rw [hs, h i, mul_div_mul_right _ _ h0]

/-- **Law (one answer), the left side grows.** All constants are above zero, and the amount of the
metal is not below zero. Then the free ligand plus the held ligand grows with the free ligand, from
zero on. -/
@[book "law:stb-one-solution"]
theorem left_side_grows {n : ℕ} {K : ℕ → ℝ} {cM : ℝ} (hK : ∀ i, 0 < K i) (hM : 0 ≤ cM) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : a + cM * meanRung n K a < b + cM * meanRung n K b := by
  have h : meanRung n K a ≤ meanRung n K b := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [meanRung]
    · exact (meanRung_lt hn hK ha hab).le
  have := mul_le_mul_of_nonneg_left h hM
  linarith

/-- **Law (one answer).** All constants are above zero, the amount of the metal is not below zero,
and the total of the ligand is above zero. Then exactly one free concentration
fits among the numbers that are not below zero. -/
@[book "law:stb-one-solution"]
theorem one_free_ligand {n : ℕ} {K : ℕ → ℝ} {cM cL : ℝ} (hK : ∀ i, 0 < K i) (hM : 0 ≤ cM)
    (hL : 0 < cL) : ∃! x, 0 ≤ x ∧ x + cM * meanRung n K x = cL := by
  have h0 : meanRung n K 0 = 0 := by
    rw [meanRung]
    refine sum_eq_zero fun i _ => ?_
    rcases i with _ | i
    · simp
    · simp [share, weight]
  have hcont : ContinuousOn (fun x => x + cM * meanRung n K x) (Set.Icc 0 cL) :=
    continuousOn_id.add (continuousOn_const.mul
      ((continuousOn_meanRung hK).mono Set.Icc_subset_Ici_self))
  have hend : cL ≤ cL + cM * meanRung n K cL := by
    have := mul_nonneg hM (meanRung_nonneg (n := n) hK hL.le)
    linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hL.le hcont
    (show cL ∈ Set.Icc _ _ from ⟨by simp only [h0]; linarith, hend⟩)
  refine ⟨x, ⟨hx.1, hx0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  simp only at hx0
  rcases lt_trichotomy y x with h | h | h
  · have := left_side_grows (n := n) hK hM hy h
    linarith
  · exact h
  · have := left_side_grows (n := n) hK hM hx.1 h
    linarith

end Chemistry3.I2
