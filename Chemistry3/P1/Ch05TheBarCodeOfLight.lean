/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Chemistry3.Core

/-!
# P1 Chapter 5: The Bar Code of Light

This module states and proves the Lean box of Chapter 5 of the volume P1: from the rule for the
lines of hydrogen to the ladder of its levels, and why the lines of a series crowd at a limit.

The rule for the lines is an empirical law, and it goes in as an assumption. That a line is the
difference of two levels goes in as well. Lean does not check that hydrogen obeys them. The measured
lines show that.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Filter Topology

/-- The level with the number `n` on the ladder of hydrogen. The constant `C` stands for `h c R`,
13.598 eV. -/
noncomputable def level (C : ℝ) (n : ℕ) : ℝ := -C / (n : ℝ) ^ 2

/-- The part `C / n²` goes to zero for large numbers. -/
theorem tendsto_part (C : ℝ) : Tendsto (fun n : ℕ => C / (n : ℝ) ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

/-- **Derivation (the ladder of hydrogen).** Each line belongs to a jump between two levels, and its
energy is $C/n_1^2 - C/n_2^2$ for each pair of whole numbers $1 \le n_1 < n_2$. Choose the zero so
that the levels come as near to it as you like for large $n$. Then each level is $E_n = -C/n^2$. No
other ladder with this zero has the same lines. -/
@[book "der:lin-ladder"]
theorem ladder_of_lines {C : ℝ} {E : ℕ → ℝ}
    (lines : ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → n₁ < n₂ →
      E n₂ - E n₁ = C / (n₁ : ℝ) ^ 2 - C / (n₂ : ℝ) ^ 2)
    (zero : Tendsto E atTop (𝓝 0)) {n : ℕ} (hn : 1 ≤ n) : E n = level C n := by
  have h1 : Tendsto (fun m : ℕ => E m + C / (m : ℝ) ^ 2) atTop (𝓝 (0 + 0)) :=
    zero.add (tendsto_part C)
  have h2 : (fun _ : ℕ => E n + C / (n : ℝ) ^ 2) =ᶠ[atTop] fun m => E m + C / (m : ℝ) ^ 2 :=
    (eventually_gt_atTop n).mono fun m hm => by linarith [lines n m hn hm]
  have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' h2) h1
  rw [level, neg_div]
  linarith

/-- **Derivation (the crowd at the end of a series).** Take the jumps down to one level $n_1$, as
those to the level 2 in the Balmer series. A jump from a higher level gives more energy. Each jump
gives less than $C/n_1^2$, the energy that frees the electron from the level $n_1$. For large
numbers the jumps come as near to this limit as you like. So a series has no last line, and its
lines crowd below the limit. -/
@[book "der:lin-ladder"]
theorem balmer_increasing {C : ℝ} (hC : 0 < C) (n₁ : ℕ) :
    (∀ m k : ℕ, 1 ≤ m → m < k → level C m - level C n₁ < level C k - level C n₁) ∧
      (∀ m : ℕ, 1 ≤ m → level C m - level C n₁ < C / (n₁ : ℝ) ^ 2) ∧
      Tendsto (fun m => level C m - level C n₁) atTop (𝓝 (C / (n₁ : ℝ) ^ 2)) := by
  simp only [level, neg_div, sub_neg_eq_add]
  refine ⟨fun m k hm hmk => ?_, fun m hm => ?_, ?_⟩
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
    have h := div_lt_div_of_pos_left hC (pow_pos hm0 2) (pow_lt_pow_left₀ hmk' hm0.le two_ne_zero)
    linarith
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    linarith [div_pos hC (pow_pos hm0 2)]
  · simpa using (tendsto_part C).neg.add_const (C / (n₁ : ℝ) ^ 2)

end Chemistry3.P1
