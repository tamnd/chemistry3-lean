/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P2 Chapter 7: The Way over the Hill

This module states and proves the Lean boxes of Chapter 7 of the volume P2: the rate of an enzyme
with one pocket, and the rate on a surface where two guests need the same places.

* The balance of the free and the busy enzymes gives the equation of Michaelis and Menten.
* The rate stays below the highest rate, it grows with the substrate, and it is one half of the
  highest rate exactly when the concentration of the substrate is the Michaelis constant.
* On a surface with two guests the rate has one best amount of the first guest. More of it makes the
  reaction slower.

For the enzyme the assumptions are the lines of the model: one pocket, far more substrate than enzyme, no product
in the way, and as many pockets that fill in a second as become empty. Lean checks what follows from
them. It does not check that an enzyme obeys them.

All quantities are pure numbers, in units that fit together, such as mol/L and s. Each declaration
that carries a statement of the book has the attribute `@[book "<label>"]` with the label of the
book.
-/

namespace Chemistry3.P2

/-- **Model (one pocket).** An enzyme takes a substrate into its pocket with the rate constant
`k₁`. The substrate comes out unchanged with `kBack`, or as products with `kCat`. The enzymes were
put in with the concentration `E₀`, and the substrate has the concentration `s`. Then `free` and
`busy` are the concentrations of the enzymes with an empty and with a full pocket. -/
@[book "mod:cat-one-pocket"]
structure OnePocket (k₁ kBack kCat E₀ s free busy : ℝ) : Prop where
  /-- As many pockets fill in a second as become empty. -/
  balance : k₁ * free * s = (kBack + kCat) * busy
  /-- Each enzyme is free or busy. -/
  total : free + busy = E₀

/-- The rate of an enzyme with the highest rate `rmax` and the Michaelis constant `KM`, when the
substrate has the concentration `s`. -/
noncomputable def enzymeRate (rmax KM s : ℝ) : ℝ :=
  rmax * s / (KM + s)

/-- The rate of an enzyme grows with the substrate: more substrate always gives a higher rate. -/
@[book "der:cat-saturation"]
theorem enzymeRate_strictMonoOn {rmax KM : ℝ} (hr : 0 < rmax) (hK : 0 < KM) :
    StrictMonoOn (enzymeRate rmax KM) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have h1 : 0 < KM + a := by linarith
  have h2 : 0 < KM + b := by linarith
  unfold enzymeRate
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos (mul_pos hr hK) (sub_pos.2 hab)]

/-- The rate of an enzyme never reaches the highest rate. It is one half of the highest rate when,
and only when, the concentration of the substrate is the Michaelis constant. -/
@[book "der:cat-saturation"]
theorem enzymeRate_saturation {rmax KM s : ℝ} (hr : 0 < rmax) (hK : 0 < KM) (hs : 0 ≤ s) :
    enzymeRate rmax KM s < rmax ∧ (enzymeRate rmax KM s = rmax / 2 ↔ s = KM) := by
  have hpos : 0 < KM + s := by linarith
  unfold enzymeRate
  constructor
  · rw [div_lt_iff₀ hpos]
    nlinarith [mul_pos hr hK]
  · rw [div_eq_div_iff hpos.ne' two_ne_zero]
    constructor
    · intro h
      have h0 : rmax * (s - KM) = 0 := by linear_combination h
      have h1 : s - KM = 0 := (mul_eq_zero.mp h0).resolve_left hr.ne'
      linarith
    · intro h
      rw [h]
      ring

/-- **Derivation (the rate of an enzyme).** Each enzyme is free or busy, and as many pockets fill in
a second as become empty. Then the rate $k_\mathrm{cat}\,[\mathrm{ES}]$ is
$r_\mathrm{max}\,[\mathrm{S}]/(K_\mathrm{M} + [\mathrm{S}])$ with
$r_\mathrm{max} = k_\mathrm{cat}\,[\mathrm{E}]_0$ and
$K_\mathrm{M} = (k_{-1} + k_\mathrm{cat})/k_1$. -/
@[book "der:cat-saturation"]
theorem onePocket_rate {k₁ kBack kCat E₀ s free busy : ℝ} (hk₁ : 0 < k₁) (hBack : 0 ≤ kBack)
    (hCat : 0 < kCat) (hs : 0 ≤ s) (h : OnePocket k₁ kBack kCat E₀ s free busy) :
    kCat * busy = kCat * E₀ * s / ((kBack + kCat) / k₁ + s) := by
  have hK : k₁ * ((kBack + kCat) / k₁) = kBack + kCat := by field_simp
  have hpos : 0 < (kBack + kCat) / k₁ + s := by positivity
  rw [eq_div_iff hpos.ne']
  refine mul_left_cancel₀ hk₁.ne' ?_
  linear_combination kCat * busy * hK - kCat * h.balance + kCat * k₁ * s * h.total

/-- **Model (two guests).** Each place of a surface is empty or holds one CO or one O. As many CO
land in a second as leave, so the share of the places with CO is a multiple `b` of the empty share.
In the same way the share with O is `o` times the empty share. -/
@[book "mod:cat-two-guests"]
structure TwoGuests (b o empty withCO withO : ℝ) : Prop where
  /-- The landing and the leaving of CO are in balance. -/
  balance_CO : withCO = b * empty
  /-- The landing and the leaving of O are in balance. -/
  balance_O : withO = o * empty
  /-- The three shares together are 1. -/
  total : empty + withCO + withO = 1

/-- With the oxygen as it is, the rate has one best amount of CO, at $b = 1 + o$. With less CO and
with more CO the reaction is slower. -/
@[book "der:cat-two-guests"]
theorem twoGuests_best {b o : ℝ} (hb : 0 ≤ b) (ho : 0 < o) :
    b * o / (1 + b + o) ^ 2 ≤ o / (4 * (1 + o)) ∧
      (b * o / (1 + b + o) ^ 2 = o / (4 * (1 + o)) ↔ b = 1 + o) := by
  have h1 : 0 < (1 + b + o) ^ 2 := by positivity
  have h2 : 0 < 4 * (1 + o) := by positivity
  constructor
  · rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_nonneg ho.le (sq_nonneg (b - (1 + o)))]
  · rw [div_eq_div_iff h1.ne' h2.ne']
    constructor
    · intro h
      have h0 : o * (b - (1 + o)) ^ 2 = 0 := by linear_combination -h
      have h3 : (b - (1 + o)) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left ho.ne'
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
    · intro h
      rw [h]
      ring

/-- **Derivation (too many guests of one kind).** The guests lie on the places by chance, so the
rate goes as the product of the two shares. Then it is $k\,b\,o/(1 + b + o)^2$. -/
@[book "der:cat-two-guests"]
theorem twoGuests_rate {k b o empty withCO withO : ℝ} (hb : 0 ≤ b) (ho : 0 ≤ o)
    (h : TwoGuests b o empty withCO withO) :
    k * (withCO * withO) = k * (b * o) / (1 + b + o) ^ 2 := by
  have hpos : 0 < 1 + b + o := by positivity
  have he : empty = 1 / (1 + b + o) := by
    rw [eq_div_iff hpos.ne']
    linear_combination h.total - h.balance_CO - h.balance_O
  rw [h.balance_CO, h.balance_O, he]
  field_simp

end Chemistry3.P2
