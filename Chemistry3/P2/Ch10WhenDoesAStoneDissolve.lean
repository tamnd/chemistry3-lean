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
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Chemistry3.Core

/-!
# P2 Chapter 10: When Does a Stone Dissolve?

This module states and proves the Lean boxes of Chapter 10 of the volume P2.

* A salt that gives one ion of each kind has one solubility in water that holds one of the ions
  already. More of this ion means less of the salt.
* Limestone in water under a gas with carbon dioxide has one pH.

The assumptions are the equilibria, with constants that hold for the concentrations as they are, and
the balance of the charges. Nothing else in the water takes the ions away. In water with much salt
this is false for silver chloride, as the chapter shows.

All concentrations are pure numbers of mol/L. Each declaration that carries a statement of the book
has the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Chemistry3.P2

open Real Set

/-- More of the common ion makes the salt less soluble, always. Here `x` and `x'` are the
concentrations of the ion before the salt dissolves, and `s` and `s'` are the two solubilities. -/
@[book "der:sto-common-ion"]
theorem commonIon_less {K x x' s s' : ℝ} (hx : 0 ≤ x) (hxx' : x < x') (hs : 0 < s) (hs' : 0 < s')
    (h : s * (x + s) = K) (h' : s' * (x' + s') = K) : s' < s := by
  by_contra hle
  have hle' : s ≤ s' := not_lt.mp hle
  have h1 : s * (x + s) ≤ s' * (x + s') := by gcongr
  have h2 : s' * (x + s') < s' * (x' + s') := by gcongr
  linarith

/-- The short formula $K_\mathrm{sp}/x$ is always too large. -/
@[book "der:sto-common-ion"]
theorem commonIon_lt_short {K x s : ℝ} (hx : 0 < x) (hs : 0 < s) (h : s * (x + s) = K) :
    s < K / x := by
  rw [lt_div_iff₀ hx]
  nlinarith [mul_pos hs hs]

/-- **Derivation (the solubility with one ion there already).** The water holds the concentration
$x$ of one ion of the salt before the salt dissolves. Then there is one positive $s$ with
$s\,(x + s) = K_\mathrm{sp}$, and it is $\frac{1}{2}(-x + \sqrt{x^2 + 4K_\mathrm{sp}})$. -/
@[book "der:sto-common-ion"]
theorem commonIon_iff {K x s : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    (0 < s ∧ s * (x + s) = K) ↔ s = (-x + √(x ^ 2 + 4 * K)) / 2 := by
  have hr : √(x ^ 2 + 4 * K) ^ 2 = x ^ 2 + 4 * K := sq_sqrt (by positivity)
  have hxr : x < √(x ^ 2 + 4 * K) := (lt_sqrt hx).mpr (by linarith)
  generalize √(x ^ 2 + 4 * K) = r at hr hxr ⊢
  constructor
  · rintro ⟨hs, h⟩
    have h0 : (2 * s + x - r) * (2 * s + x + r) = 0 := by linear_combination 4 * h - hr
    have h1 : 0 < 2 * s + x + r := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_right h1.ne']
  · intro h
    subst h
    exact ⟨by linarith, by linear_combination hr / 4⟩

/-- The six facts of water with limestone under a gas with carbon dioxide at the pressure `p`. The
constants are `KH` for the gas in the water, `Ka₁` and `Ka₂` for the two protons, `Ksp` for the
stone and `Kw` for water. -/
structure LimestoneWater (p KH Ka₁ Ka₂ Ksp Kw co2 hco3 co3 ca oh h : ℝ) : Prop where
  /-- The gas and the water are at equilibrium. -/
  gas : co2 = KH * p
  /-- The first proton is at equilibrium. -/
  first_proton : hco3 = Ka₁ * co2 / h
  /-- The second proton is at equilibrium. -/
  second_proton : co3 = Ka₂ * hco3 / h
  /-- The water is at equilibrium with the stone. -/
  stone : ca = Ksp / co3
  /-- The water is at equilibrium with its own ions. -/
  water : oh = Kw / h
  /-- The solution has no charge. -/
  charge : 2 * ca + h = hco3 + 2 * co3 + oh

/-- An equation of the fourth degree with this pattern of signs has one positive solution. -/
private lemma quartic_root {a q b c : ℝ} (ha : 0 < a) (hq : 0 < q) (hb : 0 < b) (hc : 0 < c) :
    ∃! h : ℝ, 0 < h ∧ a * h ^ 4 + q * h ^ 3 - b * h - c = 0 := by
  have hcont : Continuous fun h : ℝ => a * h ^ 4 + q * h ^ 3 - b * h - c := by fun_prop
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + (b + c) / q := ⟨_, rfl⟩
  have hqt : q * t = q + b + c := by
    rw [ht]
    field_simp
    ring
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (b + c) / q := by positivity
    linarith
  have hend : 0 ≤ a * t ^ 4 + q * t ^ 3 - b * t - c := by
    have h1 : 0 ≤ a * t ^ 4 := by positivity
    have h2 : q * t ^ 3 = (q + b + c) * t ^ 2 := by linear_combination t ^ 2 * hqt
    have h3 : t ≤ t ^ 2 := by nlinarith
    have h4 : 0 ≤ (b + c) * (t ^ 2 - t) := mul_nonneg (by positivity) (by linarith)
    have h5 : 0 ≤ c * (t - 1) := mul_nonneg hc.le (by linarith)
    have h6 : 0 ≤ q * t ^ 2 := by positivity
    linarith
  obtain ⟨h, ⟨h0, -⟩, hh⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ t) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hc.le, hend⟩)
  have hh' : a * h ^ 4 + q * h ^ 3 - b * h - c = 0 := hh
  have hpos : 0 < h := by
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1] at hh'
      linarith
    · exact h1
  refine ⟨h, ⟨hpos, hh'⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have hprod : (y - h) * (a * (h ^ 2 * y ^ 2 * (y + h)) + q * (h ^ 2 * y ^ 2) + b * (h * y) +
      c * (y + h)) = 0 := by
    linear_combination h ^ 2 * hy' - y ^ 2 * hh'
  have hne : a * (h ^ 2 * y ^ 2 * (y + h)) + q * (h ^ 2 * y ^ 2) + b * (h * y) +
      c * (y + h) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

/-- **Derivation (limestone under carbon dioxide).** Take positive constants and a positive pressure
of carbon dioxide. Then exactly one positive concentration $h$ of the oxonium ion agrees with the
six facts: the gas, the two protons, the stone and the water are at equilibrium, and the solution
has no charge. So the pressure of the gas fixes the pH, and with it the calcium. -/
@[book "der:sto-calcite-co2"]
theorem limestoneWater_unique {p KH Ka₁ Ka₂ Ksp Kw : ℝ} (hp : 0 < p) (hKH : 0 < KH)
    (hKa₁ : 0 < Ka₁) (hKa₂ : 0 < Ka₂) (hKsp : 0 < Ksp) (hKw : 0 < Kw) :
    ∃! h : ℝ, 0 < h ∧
      ∃ co2 hco3 co3 ca oh, LimestoneWater p KH Ka₁ Ka₂ Ksp Kw co2 hco3 co3 ca oh h := by
  obtain ⟨d, hd⟩ : ∃ d, d = KH * p := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ mul_pos hKH hp
  have key (h : ℝ) (hh : 0 < h) :
      2 * (Ksp / (Ka₂ * (Ka₁ * d / h) / h)) + h -
          (Ka₁ * d / h + 2 * (Ka₂ * (Ka₁ * d / h) / h) + Kw / h) =
        (2 * Ksp * h ^ 4 + Ka₁ * Ka₂ * d * h ^ 3 - Ka₁ * Ka₂ * d * (Ka₁ * d + Kw) * h -
          2 * (Ka₁ * Ka₂ * d) ^ 2) / (Ka₁ * Ka₂ * d * h ^ 2) := by
    field_simp
    ring
  have hiff (h : ℝ) :
      (0 < h ∧ ∃ co2 hco3 co3 ca oh, LimestoneWater p KH Ka₁ Ka₂ Ksp Kw co2 hco3 co3 ca oh h) ↔
        (0 < h ∧ 2 * Ksp * h ^ 4 + Ka₁ * Ka₂ * d * h ^ 3 - Ka₁ * Ka₂ * d * (Ka₁ * d + Kw) * h -
          2 * (Ka₁ * Ka₂ * d) ^ 2 = 0) := by
    refine and_congr_right fun hh => ?_
    have hden : Ka₁ * Ka₂ * d * h ^ 2 ≠ 0 := by positivity
    constructor
    · rintro ⟨co2, hco3, co3, ca, oh, f1, f2, f3, f4, f5, f6⟩
      rw [← hd] at f1
      subst f1 f2 f3 f4 f5
      have h1 := key h hh
      rw [f6, sub_self] at h1
      exact (div_eq_zero_iff.mp h1.symm).resolve_right hden
    · intro h0
      refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
      rw [← hd]
      have h1 := key h hh
      rw [h0, zero_div] at h1
      exact sub_eq_zero.mp h1
  exact (existsUnique_congr hiff).mpr
    (quartic_root (by positivity) (by positivity) (by positivity) (by positivity))

end Chemistry3.P2
