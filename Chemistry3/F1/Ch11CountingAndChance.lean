/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Sym.Card
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# F1 Chapter 11: Counting and Chance

This module states and proves the Lean boxes of Chapter 11 of the volume F1.

* The number of choices, and the chance of `k` heavy atoms on `N` places.
* The mean and the spread of a count, and the law for rare events.
* The logarithm of a factorial, with bounds for the error of the short formula.
* The packets of energy: how many ways there are, and why a large store gives the same factor at
  each step.
* The bell curve: bounds for the shape at every number of coins, and the height in the middle.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Filter Real Topology

open scoped Nat

/-! ### Choices -/

/-- **Derivation (choose $k$ of $N$ places), the orders.** Put $k$ marks on $N$ places, one after
the other, with no two on one place. The number of ways to do it is the number of choices of
$k$ places times the $k!$ orders of the marks. -/
@[book "der:cha-binomial"]
theorem marks_on_places (N k : ℕ) :
    Fintype.card (Fin k ↪ Fin N) =
      (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card * k ! := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- The chance to find `k` heavy atoms on `N` places, when each place is heavy with the
chance `p`. -/
noncomputable def binomialChance (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  N.choose k * p ^ k * (1 - p) ^ (N - k)

/-- **Derivation (choose $k$ of $N$ places), the chance.** Each pattern of heavy and light atoms has
a chance: one factor $p$ for each heavy place and one factor $1 - p$ for each light place. The
chances of all patterns with $k$ heavy places add up to $\binom{N}{k}p^k(1 - p)^{N - k}$. -/
@[book "der:cha-binomial"]
theorem sum_of_patterns (N k : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
      ∏ i, (if i ∈ s then p else 1 - p) = binomialChance N p k := by
  have h (s : Finset (Fin N)) (hs : s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N))) :
      ∏ i, (if i ∈ s then p else 1 - p) = p ^ k * (1 - p) ^ (N - k) := by
    have hk : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have h1 : ∏ i ∈ s, (if i ∈ s then p else 1 - p) = p ^ k := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left hi, Finset.prod_const, hk]
    have h2 : ∏ i ∈ sᶜ, (if i ∈ s then p else 1 - p) = (1 - p) ^ (N - k) := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi), Finset.prod_const,
        Finset.card_compl, Fintype.card_fin, hk]
    rw [← Finset.prod_mul_prod_compl s, h1, h2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, binomialChance, mul_assoc]

/-! ### Mean and spread -/

theorem eval_bernstein (N k : ℕ) (p : ℝ) :
    (bernsteinPolynomial ℝ N k).eval p = binomialChance N p k := by
  simp [bernsteinPolynomial, binomialChance]

/-- **Derivation (the spread of a count).** The mean of the count is $Np$, and the mean of the
squared distance from it is $Np(1 - p)$. -/
@[book "der:cha-spread"]
theorem mean_and_spread (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), k * binomialChance N p k = N * p ∧
      ∑ k ∈ Finset.range (N + 1), (k - N * p) ^ 2 * binomialChance N p k = N * p * (1 - p) := by
  constructor
  · have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ N)
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_natCast,
      eval_bernstein, nsmul_eq_mul, Polynomial.eval_X] using h
  · have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ N)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_one, eval_bernstein,
      nsmul_eq_mul, Polynomial.eval_X] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **Derivation (the law for rare events).** Let the number of places $N$ grow, and let the chance
$p$ of each place shrink, so that $Np$ comes to the mean $\lambda$. Then the chance of the count $k$
comes to $\frac{\lambda^k}{k!}\mathrm{e}^{-\lambda}$. -/
@[book "der:cha-rare"]
theorem rare_events {p : ℕ → ℝ} {mean : ℝ}
    (hp : Tendsto (fun N : ℕ => N * p N) atTop (𝓝 mean)) (k : ℕ) :
    Tendsto (fun N => binomialChance N (p N) k) atTop
      (𝓝 (mean ^ k / (k ! : ℝ) * exp (-mean))) := by
  have h := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k hp
  rwa [mul_div_assoc, mul_comm (exp (-mean))] at h

/-! ### The logarithm of a factorial -/

/-- **Derivation ($\ln N!$ as an area).** The strips are more than the area $N\ln N - N + 1$, and
they miss it by at most $\ln N$. -/
@[book "der:cha-stirling"]
theorem log_factorial_between {N : ℕ} (hN : 1 ≤ N) :
    N * log N - N + 1 ≤ log (N ! : ℝ) ∧ log (N ! : ℝ) ≤ N * log N - N + 1 + log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hx : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx1 : (0 : ℝ) < n + 1 := by linarith
    have hf : log ((n + 1)! : ℝ) = log (n + 1) + log (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        log_mul hx1.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have h1 : n * (log (n + 1) - log n) ≤ 1 := by
      have h := log_le_sub_one_of_pos (div_pos hx1 hx)
      rw [log_div hx1.ne' hx.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h hx.le
      have e : (n : ℝ) * ((n + 1) / n - 1) = 1 := by
        field_simp
        ring
      rwa [e] at h'
    have h2 : 1 ≤ (n + 1) * (log (n + 1) - log n) := by
      have h := log_le_sub_one_of_pos (div_pos hx hx1)
      rw [log_div hx.ne' hx1.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h hx1.le
      have e : ((n : ℝ) + 1) * (n / (n + 1) - 1) = -1 := by
        field_simp
        ring
      rw [e] at h'
      linarith
    rw [hf, Nat.cast_succ]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

/-- **Derivation ($\ln N!$ as an area), the error as a share.** From $N = 8$ on, the short formula
$N\ln N - N$ is too low, and by at most the share $3/N$ of itself. For a mole of places this share
is smaller than any measurement can see. -/
@[book "der:cha-stirling"]
theorem stirling_share {N : ℕ} (hN : 8 ≤ N) :
    N * log N - N < log (N ! : ℝ) ∧
      log (N ! : ℝ) - (N * log N - N) ≤ 3 / N * (N * log N - N) := by
  have hx : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2 : 2 ≤ log (N : ℝ) := by
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, Nat.cast_ofNat]
    have h := log_le_log (by norm_num) (show (8 : ℝ) ≤ N by exact_mod_cast hN)
    linarith [log_two_gt_d9]
  obtain ⟨h3, h4⟩ := log_factorial_between (show 1 ≤ N by omega)
  refine ⟨by linarith, ?_⟩
  have e : 3 / (N : ℝ) * (N * log N - N) = 3 * log N - 3 := by
    field_simp
  rw [e]
  linarith

/-! ### Packets of energy -/

/-- **Derivation (the price of energy), the ways.** The number of ways to share $q$ packets among
$N$ places is $\binom{N + q - 1}{q}$: a row of $q$ dots and $N - 1$ bars. -/
@[book "der:cha-boltzmann"]
theorem ways_to_share (N q : ℕ) :
    Nat.card {P : Fin N → ℕ // ∑ i, P i = q} = (N + q - 1).choose q := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin N) q), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Give `j` packets to the first place. The other places share the rest. -/
def firstPlace {N q j : ℕ} (hj : j ≤ q) :
    {P : Fin (N + 1) → ℕ // P 0 = j ∧ ∑ i, P i = q} ≃ {P : Fin N → ℕ // ∑ i, P i = q - j} where
  toFun P := ⟨fun i => P.1 i.succ, by
    have h := P.2.2
    rw [Fin.sum_univ_succ, P.2.1] at h
    change ∑ i : Fin N, P.1 i.succ = q - j
    omega⟩
  invFun P := ⟨Fin.cons j P.1, Fin.cons_zero _ _, by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [P.2]
    omega⟩
  left_inv P := Subtype.ext <| funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact P.2.1.symm
    · rfl
  right_inv P := rfl

/-- The chance to find `j` packets on the first of `N` places that share `q` packets, when all ways
are equally likely. -/
noncomputable def packetChance (N q j : ℕ) : ℝ :=
  Nat.card {P : Fin (N + 1) → ℕ // P 0 = j ∧ ∑ i, P i = q} /
    Nat.card {P : Fin (N + 1) → ℕ // ∑ i, P i = q}

/-- The chance, written with choices. The store has `n + 1` places. -/
theorem packetChance_eq {n q j : ℕ} (hj : j ≤ q) :
    packetChance (n + 1) q j = ((n + (q - j)).choose (q - j) : ℝ) / ((n + 1 + q).choose q : ℝ) := by
  rw [packetChance, Nat.card_congr (firstPlace hj), ways_to_share, ways_to_share,
    show n + 1 + (q - j) - 1 = n + (q - j) by omega, show n + 1 + 1 + q - 1 = n + 1 + q by omega]

/-- **Derivation (the price of energy), one more packet.** A place and a store of $N - 1$ places
share $q$ packets. The chance of $j + 1$ packets on the place is the chance of $j$ packets times
$\frac{q - j}{q - j + N - 2}$. In a large store the $j$ does not matter, and the factor is always
the same. Here $N$ is `n + 2`. -/
@[book "der:cha-boltzmann"]
theorem one_more_packet {n q j : ℕ} (hj : j < q) :
    packetChance (n + 1) q (j + 1) =
      packetChance (n + 1) q j * (((q : ℝ) - j) / ((q : ℝ) - j + n)) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = j + 1 + r := ⟨q - (j + 1), by omega⟩
  rw [packetChance_eq (by omega), packetChance_eq (by omega),
    show j + 1 + r - (j + 1) = r by omega, show j + 1 + r - j = r + 1 by omega]
  have h1 : ((n + r + 1 : ℕ) : ℝ) * ((n + r).choose r : ℝ) =
      ((n + (r + 1)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + r) r
  have h2 : ((j + 1 + r : ℕ) : ℝ) - j = r + 1 := by
    push_cast
    ring
  have h3 : (r : ℝ) + 1 + n ≠ 0 := by positivity
  rw [h2, div_mul_div_comm, mul_comm (((n + 1 + (j + 1 + r)).choose (j + 1 + r) : ℕ) : ℝ),
    ← div_div]
  congr 1
  rw [eq_div_iff h3]
  push_cast at h1
  linear_combination h1

/-- The chance that the first place is empty. -/
theorem packetChance_zero (n q : ℕ) :
    packetChance (n + 1) q 0 = ((n : ℝ) + 1) / (n + 1 + q) := by
  rw [packetChance_eq (Nat.zero_le q), Nat.sub_zero]
  have h1 : ((n + q).choose q : ℝ) * ((n + q + 1 : ℕ) : ℝ) =
      ((n + q + 1).choose q : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h := Nat.choose_mul_succ_eq (n + q) q
    rw [show n + q + 1 - q = n + 1 by omega] at h
    exact_mod_cast h
  have h2 : ((n + 1 + q).choose q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [div_eq_div_iff h2 (by positivity), show n + 1 + q = n + q + 1 by omega]
  push_cast at h1
  linear_combination h1

/-- **Derivation (the price of energy), a large store.** Let the number of places grow, and let
there be $m$ packets for each place on average. Then the chance to find $j$ packets on one place
comes to $x^j(1 - x)$ with $x = \frac{m}{m + 1}$. So each packet costs the same factor $x$. For one
packet on each place, $x$ is one half. -/
@[book "der:cha-boltzmann"]
theorem large_store {q : ℕ → ℕ} {m : ℝ} (hm : 0 < m)
    (hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 m)) (j : ℕ) :
    Tendsto (fun n => packetChance (n + 1) (q n) j) atTop
      (𝓝 ((m / (m + 1)) ^ j * (1 - m / (m + 1)))) := by
  have hm1 : m + 1 ≠ 0 := by linarith
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- the store never runs out of packets
  have hlarge : ∀ᶠ n in atTop, j < q n := by
    have h1 : Tendsto (fun n => (q n : ℝ) / n * n) atTop atTop :=
      hq.pos_mul_atTop hm tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually_gt_atTop (j : ℝ), eventually_gt_atTop 0] with n hn hn0
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn0.ne')] at hn
    exact_mod_cast hn
  induction j with
  | zero =>
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) / (1 + 1 / (n : ℝ) + (q n : ℝ) / n)) atTop
        (𝓝 ((1 + 0) / (1 + 0 + m))) :=
      (tendsto_const_nhds.add hinv).div ((tendsto_const_nhds.add hinv).add hq) (by linarith)
    have e : (m / (m + 1)) ^ 0 * (1 - m / (m + 1)) = (1 + 0) / (1 + 0 + m) := by
      rw [pow_zero, one_mul, add_zero, one_sub_div hm1, add_sub_cancel_left, add_comm m]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [packetChance_zero, ← mul_div_mul_left _ _ hn, mul_add, mul_add, mul_add, mul_one,
      mul_one_div_cancel hn, mul_div_cancel₀ _ hn]
  | succ j ih =>
    have h0 := ih (hlarge.mono fun n hn => (Nat.lt_succ_self j).trans hn)
    have hj : Tendsto (fun n : ℕ => (j : ℝ) * (1 / n)) atTop (𝓝 0) := by
      have h := hinv.const_mul (j : ℝ)
      rwa [mul_zero] at h
    have h1 : Tendsto (fun n : ℕ => ((q n : ℝ) / n - j * (1 / n)) /
        ((q n : ℝ) / n - j * (1 / n) + 1)) atTop (𝓝 ((m - 0) / (m - 0 + 1))) :=
      (hq.sub hj).div ((hq.sub hj).add tendsto_const_nhds) (by linarith)
    have e : (m / (m + 1)) ^ (j + 1) * (1 - m / (m + 1)) =
        (m / (m + 1)) ^ j * (1 - m / (m + 1)) * ((m - 0) / (m - 0 + 1)) := by
      rw [sub_zero]
      ring
    rw [e]
    refine (h0.mul h1).congr' ?_
    filter_upwards [hlarge, eventually_gt_atTop 0] with n hjq hn0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [one_more_packet (by omega), ← mul_div_mul_left _ _ hn, mul_add, mul_sub, mul_one,
      mul_div_cancel₀ _ hn, mul_left_comm, mul_one_div_cancel hn, mul_one]

/-- **Derivation (the price of energy), only the exponential.** Let all values of a row be above
zero. Its neighbours have one fixed ratio when, and only when, the row is an exponential. -/
@[book "der:cha-boltzmann"]
theorem fixed_ratio_iff {f : ℕ → ℝ} (hf : ∀ j, 0 < f j) :
    (∃ x, ∀ j, f (j + 1) = x * f j) ↔ ∃ b, ∀ j : ℕ, f j = f 0 * exp (-(b * j)) := by
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : 0 < x := by
      refine (mul_pos_iff_of_pos_right (hf 0)).mp ?_
      rw [← hx 0]
      exact hf 1
    refine ⟨-log x, fun j => ?_⟩
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hx, ih, Nat.cast_succ, show -(-log x * ((j : ℝ) + 1)) = -(-log x * j) + log x by ring,
        exp_add, exp_log hx0]
      ring
  · rintro ⟨b, hb⟩
    refine ⟨exp (-b), fun j => ?_⟩
    rw [hb (j + 1), hb j, Nat.cast_succ, show -(b * ((j : ℝ) + 1)) = -b + -(b * j) by ring, exp_add]
    ring

/-! ### The bell curve -/

/-- The chance of `n + j` heads with `2 n` coins, as a share of the chance in the middle. -/
noncomputable def bellShare (n j : ℕ) : ℝ := ((2 * n).choose (n + j) : ℝ) / ((2 * n).choose n : ℝ)

theorem bellShare_zero (n : ℕ) : bellShare n 0 = 1 :=
  div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

/-- One more head: the factor of the text, without leaving out the 1. -/
theorem bellShare_succ {n i : ℕ} (hi : i ≤ n) :
    bellShare n (i + 1) = bellShare n i * (((n : ℝ) - i) / (n + i + 1)) := by
  have h : ((2 * n).choose (n + i + 1) : ℝ) * (n + i + 1) =
      ((2 * n).choose (n + i) : ℝ) * ((n : ℝ) - i) := by
    have h1 := Nat.choose_succ_right_eq (2 * n) (n + i)
    rw [show 2 * n - (n + i) = n - i by omega] at h1
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi] at h2
    push_cast at h2
    exact h2
  have h3 : (n : ℝ) + i + 1 ≠ 0 := by positivity
  rw [bellShare, bellShare, ← add_assoc, eq_div_iff h3 |>.mpr h]
  ring

/-- For all steps up to `j` at the same time. -/
theorem bellShare_between {n j : ℕ} (hj : j < n) {i : ℕ} (hi : i ≤ j) :
    exp (-((i : ℝ) ^ 2 / (n - j))) ≤ bellShare n i ∧
      bellShare n i ≤ exp (-((i : ℝ) ^ 2 / (n + j))) := by
  have hjn : (j : ℝ) < n := Nat.cast_lt.mpr hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  induction i with
  | zero =>
    rw [bellShare_zero, Nat.cast_zero, zero_pow two_ne_zero, zero_div, zero_div, neg_zero, exp_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hd1 : (0 : ℝ) < n - i := by linarith
    have hd2 : (0 : ℝ) < n + i + 1 := by linarith
    have hd3 : (0 : ℝ) < n - j := by linarith
    have hd4 : (0 : ℝ) < n + j := by linarith
    have ho : (0 : ℝ) ≤ 2 * i + 1 := by linarith
    rw [bellShare_succ (by omega), Nat.cast_succ]
    -- the factor of one step lies between two exponentials
    have hup : ((n : ℝ) - i) / (n + i + 1) ≤ exp (-((2 * i + 1) / (n + j))) := by
      have e : ((n : ℝ) - i) / (n + i + 1) = -((2 * i + 1) / (n + i + 1)) + 1 := by
        field_simp
        ring
      rw [e]
      refine (add_one_le_exp _).trans (exp_le_exp.mpr (neg_le_neg ?_))
      exact div_le_div_of_nonneg_left ho hd2 (by linarith)
    have hlow : exp (-((2 * i + 1) / (n - j))) ≤ ((n : ℝ) - i) / (n + i + 1) := by
      have hd5 : (0 : ℝ) < (2 * i + 1) / (n - i) + 1 :=
        add_pos_of_nonneg_of_pos (div_nonneg ho hd1.le) one_pos
      have e : ((n : ℝ) - i) / (n + i + 1) = ((2 * (i : ℝ) + 1) / (n - i) + 1)⁻¹ := by
        rw [div_add_one hd1.ne', inv_div]
        congr 1
        ring
      rw [e, exp_neg]
      refine inv_anti₀ hd5 ((add_one_le_exp _).trans (exp_le_exp.mpr ?_))
      exact div_le_div_of_nonneg_left ho hd3 (by linarith)
    have hsum (d : ℝ) : exp (-(((i : ℝ) + 1) ^ 2 / d)) =
        exp (-((i : ℝ) ^ 2 / d)) * exp (-((2 * i + 1) / d)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hsum, hsum]
    exact ⟨mul_le_mul h1 hlow (exp_pos _).le ((exp_pos _).le.trans h1),
      mul_le_mul h2 hup (div_pos hd1 hd2).le (exp_pos _).le⟩

/-- **Derivation (the logarithm is a parabola), the shape.** Take $N = 2n$ coins, and let $j < n$.
The chance of $n + j$ heads, as a share of the chance of $n$ heads, lies between
$\mathrm{e}^{-j^2/(n - j)}$ and $\mathrm{e}^{-j^2/(n + j)}$. The bell curve has
$\mathrm{e}^{-j^2/n}$, which is $\mathrm{e}^{-2j^2/N}$, between the two. -/
@[book "der:cha-gauss"]
theorem bell_shape {n j : ℕ} (hj : j < n) :
    exp (-((j : ℝ) ^ 2 / (n - j))) ≤
        binomialChance (2 * n) (1 / 2) (n + j) / binomialChance (2 * n) (1 / 2) n ∧
      binomialChance (2 * n) (1 / 2) (n + j) / binomialChance (2 * n) (1 / 2) n ≤
        exp (-((j : ℝ) ^ 2 / (n + j))) := by
  have h (k : ℕ) (hk : k ≤ 2 * n) :
      binomialChance (2 * n) (1 / 2) k = ((2 * n).choose k : ℝ) * (1 / 2) ^ (2 * n) := by
    rw [binomialChance, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hk]
  rw [h _ (by omega), h _ (by omega), mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))]
  exact bellShare_between hj le_rfl

/-- **Derivation (the logarithm is a parabola), the height.** With $N = 2n$ coins the spread is
$\sigma = \sqrt{N}/2$, so that $\sigma\sqrt{2\pi} = \sqrt{\pi n}$. The chance in the middle times
this number comes to 1 when the number of coins grows. -/
@[book "der:cha-gauss"]
theorem bell_height :
    Tendsto (fun n : ℕ => √(π * n) * binomialChance (2 * n) (1 / 2) n) atTop (𝓝 1) := by
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have h1 : Tendsto (fun n : ℕ => √π * Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2)
      atTop (𝓝 (√π * √π / √π ^ 2)) :=
    ((hS.comp h2).const_mul √π).div (hS.pow 2) (pow_ne_zero 2 hpi)
  rw [← sq, div_self (pow_ne_zero 2 hpi)] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hs : 0 < √(n : ℝ) := sqrt_pos.mpr hn
  have hs2 : √(n : ℝ) ^ 2 = n := sq_sqrt hn.le
  have h22 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have h20 : 0 < √(2 : ℝ) := sqrt_pos.mpr two_pos
  have he : exp 1 ≠ 0 := exp_ne_zero 1
  have hf0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc : ((2 * n).choose n : ℝ) = ((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ)) := by
    rw [Nat.cast_choose ℝ (show n ≤ 2 * n by omega), show 2 * n - n = n by omega]
  have hr1 : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √(n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, sqrt_mul (by norm_num),
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hr2 : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := sqrt_mul zero_le_two _
  have hp : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) = 2 ^ (2 * n) * ((n / exp 1) ^ n) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow, ← pow_mul, mul_comm n 2]
  have hw : ((n : ℝ) / exp 1) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero hn.ne' he)
  rw [binomialChance, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
    show n + (2 * n - n) = 2 * n by omega, hc, sqrt_mul pi_pos.le, Stirling.stirlingSeq,
    Stirling.stirlingSeq, hr1, hr2, hp, one_div, inv_pow]
  generalize ((n : ℝ) / exp 1) ^ n = w at *
  have hpow : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  rw [h22]

end Chemistry3.F1
