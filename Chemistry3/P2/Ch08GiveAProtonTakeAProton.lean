/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Chemistry3.Core

/-!
# P2 Chapter 8: Give a Proton, Take a Proton

This module states and proves the Lean boxes of Chapter 8 of the volume P2.

* The four facts of a weak acid in water (no acid is lost, no charge is left over, and two
  equilibria) are the same as one cubic equation for the concentration of the oxonium ion.
* The cubic equation has one positive solution, for each acid and each concentration.
* The short formula `h = √(Ka c)` is always too high, and its relative error lies between two
  bounds.

The assumptions are the two equilibria with constants that hold for the concentrations as they are.
That is right for a dilute solution. Lean checks what follows from them. It does not check that a
glass of vinegar obeys them. A pH meter does that.

All concentrations are pure numbers of mol/L. Each declaration that carries a statement of the book
has the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Chemistry3.P2

open Real Set

/-- The four facts of a weak acid HA in water, with the constants `Ka` of the acid and `Kw` of
water. The number `c` is all the acid that was put in, `h` is the concentration of the oxonium ion,
`ha` that of the whole acid, `a` that of its base, and `oh` that of hydroxide. -/
structure WeakAcid (Ka Kw c h ha a oh : ℝ) : Prop where
  /-- No acid is lost: a molecule is whole or split. -/
  acid : ha + a = c
  /-- The solution has no charge: for each plus there is a minus. -/
  charge : h = a + oh
  /-- The acid is at equilibrium. -/
  acid_equilibrium : Ka * ha = h * a
  /-- The water is at equilibrium. -/
  water_equilibrium : Kw = h * oh

/-- **Derivation (the equation of a weak acid).** Take a positive number $h$ and the constants
$K_\mathrm{a} > 0$ and $K_\mathrm{w}$. There are concentrations of the whole acid, of its base and
of hydroxide that agree with the four facts (no acid is lost, no charge is left over, the acid and
the water are at equilibrium) when, and only when,
$h^3 + K_\mathrm{a} h^2 - (K_\mathrm{w} + K_\mathrm{a} c)\,h - K_\mathrm{a} K_\mathrm{w} = 0$.
The constants hold for the concentrations as they are, which is right for a dilute solution. -/
@[book "der:pro-cubic"]
theorem weakAcid_iff_cubic {Ka Kw c h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    (∃ ha a oh, WeakAcid Ka Kw c h ha a oh) ↔
      h ^ 3 + Ka * h ^ 2 - (Kw + Ka * c) * h - Ka * Kw = 0 := by
  constructor
  · rintro ⟨ha, a, oh, h1, h2, h3, h4⟩
    have e1 : ha = c - a := by linarith
    have e2 : oh = h - a := by linarith
    subst e1 e2
    linear_combination (-h) * h3 - (h + Ka) * h4
  · intro hc
    have hd : h + Ka ≠ 0 := by positivity
    refine ⟨c - Ka * c / (h + Ka), Ka * c / (h + Ka), h - Ka * c / (h + Ka), ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · field_simp
      ring
    · field_simp
      linear_combination -hc

/-- **Derivation (only one answer).** For each weak acid, each concentration $c \ge 0$ and
$K_\mathrm{w} > 0$, the cubic equation of the weak acid has exactly one positive solution $h$. The
other solutions of the cubic equation are not positive, and no concentration is negative. So the
four facts fix the pH. -/
@[book "der:pro-cubic"]
theorem weakAcid_root {Ka Kw c : ℝ} (hKa : 0 < Ka) (hKw : 0 < Kw) (hc : 0 ≤ c) :
    ∃! h : ℝ, 0 < h ∧ h ^ 3 + Ka * h ^ 2 - (Kw + Ka * c) * h - Ka * Kw = 0 := by
  have hKc : 0 ≤ Ka * c := mul_nonneg hKa.le hc
  have hKK : 0 < Ka * Kw := mul_pos hKa hKw
  -- existence: the left side is negative at `0` and positive at `M`
  have hcont : Continuous fun h : ℝ =>
      h ^ 3 + Ka * h ^ 2 - (Kw + Ka * c) * h - Ka * Kw := by fun_prop
  obtain ⟨M, hM⟩ : ∃ M, M = Kw + Ka * c + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by linarith
  have hsq : M ≤ M ^ 2 := by nlinarith
  have hend : 0 ≤ M ^ 3 + Ka * M ^ 2 - (Kw + Ka * c) * M - Ka * Kw := by
    have h1 : 0 ≤ M * (M ^ 2 - (Kw + Ka * c)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ Ka * (M ^ 2 - Kw) := mul_nonneg hKa.le (by linarith)
    linarith
  obtain ⟨h, ⟨h0, -⟩, hh⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hKK.le, hend⟩)
  have hh' : h ^ 3 + Ka * h ^ 2 - (Kw + Ka * c) * h - Ka * Kw = 0 := hh
  have hpos : 0 < h := by
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1] at hh'
      linarith
    · exact h1
  refine ⟨h, ⟨hpos, hh'⟩, ?_⟩
  -- uniqueness: subtract the two equations, each times the other solution
  rintro y ⟨hy, hy'⟩
  have hprod : (y - h) * (y * h * (y + h) + Ka * (y * h) + Ka * Kw) = 0 := by
    linear_combination h * hy' - y * hh'
  have hne : y * h * (y + h) + Ka * (y * h) + Ka * Kw ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

/-- **Derivation (the error of the short formula).** Leave the hydroxide of the water out. Then the
concentration $h > 0$ of the oxonium ion obeys $h\,(h + K_\mathrm{a}) = K_\mathrm{a} c$. The short
formula puts $s = \sqrt{K_\mathrm{a} c}$ in its place. With
$\varepsilon = \frac{1}{2}\sqrt{K_\mathrm{a}/c}$ the relative error lies between two bounds:
$\varepsilon \le (s - h)/h \le \varepsilon + \varepsilon^2/2$. So the short formula is always too
high. The bounds say nothing about an acid that is so dilute that the ions of the water count. -/
@[book "der:pro-short-formula"]
theorem weakAcid_short_formula {Ka c h : ℝ} (hKa : 0 < Ka) (hc : 0 < c) (hh : 0 < h)
    (heq : h * (h + Ka) = Ka * c) :
    √(Ka / c) / 2 ≤ (√(Ka * c) - h) / h ∧
      (√(Ka * c) - h) / h ≤ √(Ka / c) / 2 + (√(Ka / c) / 2) ^ 2 / 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = √(Ka * c) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = √(Ka / c) / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ sqrt_pos.mpr (mul_pos hKa hc)
  have hε0 : 0 < ε := hε ▸ half_pos (sqrt_pos.mpr (div_pos hKa hc))
  have hs2 : s ^ 2 = Ka * c := hs ▸ sq_sqrt (mul_pos hKa hc).le
  have hKs : 2 * ε * s = Ka := by
    have h1 : Ka / c * (Ka * c) = Ka ^ 2 := by field_simp
    rw [hε, hs, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← sqrt_mul (div_pos hKa hc).le, h1,
      sqrt_sq hKa.le]
  rw [← hs, ← hε, le_div_iff₀ hh, div_le_iff₀ hh]
  -- the quadratic equation as a square
  have hsq : (s - ε * h) ^ 2 = (1 + ε ^ 2) * h ^ 2 := by
    linear_combination hs2 - heq - h * hKs
  have hpos : 0 ≤ s - ε * h := by
    have h1 : 0 < s * (s - 2 * ε * h) := by
      have : s * (s - 2 * ε * h) = h ^ 2 := by linear_combination hs2 - heq - h * hKs
      rw [this]
      positivity
    have h2 : 0 < s - 2 * ε * h := pos_of_mul_pos_of_pos_left h1 hs0.le
    nlinarith [mul_pos hε0 hh]
  constructor
  · have : h ≤ s - ε * h := by
      rw [← sq_le_sq₀ hh.le hpos, hsq]
      nlinarith [mul_pos (pow_pos hε0 2) (pow_pos hh 2)]
    linarith
  · have : s - ε * h ≤ (1 + ε ^ 2 / 2) * h := by
      rw [← sq_le_sq₀ hpos (by positivity), hsq]
      nlinarith [mul_pos (pow_pos hε0 4) (pow_pos hh 2)]
    linarith

end Chemistry3.P2
