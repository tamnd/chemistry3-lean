/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Chemistry3.Core

/-!
# P2 Chapter 4: Why Does Anything Happen?

This module states and proves the Lean boxes of Chapter 4 of the volume P2.

* The number of ways of a split of particles over two halves. The even split has the most ways, and
  its ways alone give nearly the entropy of all arrangements together.
* The temperature at which the sign of the Gibbs energy of a change turns, and the two cases in
  which it never turns.

That each arrangement is equally likely, that the entropy is `kB ln W`, and that the enthalpy and
the entropy of a change do not depend on the temperature are assumptions of the chapter. Lean does
not check them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P2

open Finset Real

/-! ### The number of ways -/

/-- **Definition (arrangement, split and ways).** An arrangement of `N` numbered particles in the
two halves of a box is the set of the particles in the left half. A split says only how many there
are, here `k`. The number of ways of the split is the number of its arrangements. -/
@[book "def:why-ways"]
def ways (N k : ℕ) : ℕ := #{s : Finset (Fin N) | #s = k}

/-- The number of ways is the binomial coefficient `N! / (k! (N - k)!)`. -/
theorem ways_eq_choose (N k : ℕ) : ways N k = N.choose k := by
  rw [ways, univ_filter_card_eq, card_powersetCard, card_univ, Fintype.card_fin]

/-- The ways of all splits of `N` particles together are the `2 ^ N` arrangements. -/
theorem sum_ways (N : ℕ) : ∑ k ∈ range (N + 1), ways N k = 2 ^ N := by
  simp only [ways_eq_choose, Nat.sum_range_choose]

/-- No split of `2n` particles has more ways than the even split. -/
theorem ways_le_even (n k : ℕ) : ways (2 * n) k ≤ ways (2 * n) n := by
  rw [ways_eq_choose, ways_eq_choose, ← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.choose_le_centralBinom k n

/-- There are `2n + 1` splits, and the even one has the most ways. So its ways are at least the part
`1 / (2n + 1)` of all arrangements. -/
theorem all_le_mul_even (n : ℕ) : 2 ^ (2 * n) ≤ (2 * n + 1) * ways (2 * n) n := by
  calc 2 ^ (2 * n) = ∑ k ∈ range (2 * n + 1), ways (2 * n) k := (sum_ways _).symm
    _ ≤ ∑ _k ∈ range (2 * n + 1), ways (2 * n) n := sum_le_sum fun k _ => ways_le_even n k
    _ = (2 * n + 1) * ways (2 * n) n := by rw [sum_const, card_range, smul_eq_mul]

/-- **Model (entropy counts the ways).** Put $2n$ particles into two equal halves. The entropy
$k_B \ln W$ of all $2^{2n}$ arrangements is $2n\,k_B \ln 2$. The entropy of the even split alone is
not larger, and it is smaller by at most $k_B \ln(2n + 1)$. For a mole of particles this is
$55\,k_B$, beside $4 \cdot 10^{23}\,k_B$. -/
@[book "mod:why-boltzmann"]
theorem ways_ratio {kB : ℝ} (hk : 0 < kB) (n : ℕ) :
    kB * log (2 ^ (2 * n)) = 2 * n * (kB * log 2) ∧
      kB * log (ways (2 * n) n) ≤ kB * log (2 ^ (2 * n)) ∧
      kB * log (2 ^ (2 * n)) - kB * log (ways (2 * n) n) ≤ kB * log (2 * n + 1) := by
  have h1 : ways (2 * n) n ≤ 2 ^ (2 * n) := by
    rw [ways_eq_choose]
    exact Nat.choose_le_two_pow _ _
  have h2 := all_le_mul_even n
  have h0 : 0 < ways (2 * n) n := by
    rw [ways_eq_choose]
    exact Nat.choose_pos (by omega)
  have h0' : (0 : ℝ) < ways (2 * n) n := by exact_mod_cast h0
  have h1' : (ways (2 * n) n : ℝ) ≤ 2 ^ (2 * n) := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ (2 * n) ≤ (2 * n + 1) * ways (2 * n) n := by exact_mod_cast h2
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  refine ⟨?_, mul_le_mul_of_nonneg_left (log_le_log h0' h1') hk.le, ?_⟩
  · rw [log_pow]
    push_cast
    ring
  · have h3 := log_le_log (by positivity) h2'
    rw [log_mul hn.ne' h0'.ne'] at h3
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hk.le

/-! ### The turning temperature -/

/-- **Derivation (the turning temperature).** The Gibbs energy of a change is zero at one
temperature only, $\Delta H/\Delta S$, when the entropy of the change is not zero. -/
@[book "der:why-turning-temperature"]
theorem gibbs_zero_iff {ΔH ΔS T : ℝ} (hS : ΔS ≠ 0) : ΔH - T * ΔS = 0 ↔ T = ΔH / ΔS := by
  rw [eq_div_iff hS, sub_eq_zero, eq_comm]

/-- **Derivation (which side can run).** A change that gains entropy can run by itself above the
temperature $\Delta H/\Delta S$ and at no other. A change that loses entropy can run by itself below
this temperature and at no other. -/
@[book "der:why-turning-temperature"]
theorem gibbs_turns {ΔH ΔS T : ℝ} :
    (0 < ΔS → (ΔH - T * ΔS < 0 ↔ ΔH / ΔS < T)) ∧
      (ΔS < 0 → (ΔH - T * ΔS < 0 ↔ T < ΔH / ΔS)) :=
  ⟨fun hS => by rw [div_lt_iff₀ hS, sub_neg], fun hS => by rw [lt_div_iff_of_neg hS, sub_neg]⟩

/-- **Derivation (when the answer never turns).** Let the enthalpy and the entropy of a change have
different signs. A change that gives out heat and gains entropy can run by itself at each
temperature above zero kelvin. A change that takes in heat and loses entropy cannot run by itself at
any of them. -/
@[book "der:why-turning-temperature"]
theorem gibbs_never_turns {ΔH ΔS T : ℝ} (hT : 0 < T) :
    (ΔH < 0 → 0 < ΔS → ΔH - T * ΔS < 0) ∧ (0 < ΔH → ΔS < 0 → 0 < ΔH - T * ΔS) := by
  constructor
  · intro hH hS
    linarith [mul_pos hT hS]
  · intro hH hS
    linarith [mul_neg_of_pos_of_neg hT hS]

end Chemistry3.P2
