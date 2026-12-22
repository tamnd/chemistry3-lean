/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P2 Chapter 9: The Mixture That Refuses to Change

This module states and proves the Lean boxes of Chapter 9 of the volume P2.

* The capacity of a buffer is the derivative of the strong base in it with respect to the pH.
* The part of the capacity that belongs to the buffer is largest when the concentration of the
  oxonium ion is the acid constant, that is, when the pH is the pKa.
* An open buffer, in which the acid partner stays fixed, has a capacity that belongs to its base
  partner alone, and it is larger than that of the closed one.

The assumptions are the balance of the charges and two equilibria with constants that hold for the
concentrations as they are. That is right for a dilute solution. Lean does not check that a buffer
in a glass obeys them.

All concentrations are pure numbers of mol/L. Each declaration that carries a statement of the book
has the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Chemistry3.P2

/-- The strong base in a buffer, as a function of the concentration `h` of the oxonium ion. The
buffer has the concentration `c` of both partners together, the acid has the constant `Ka`, and
water has `Kw`. The formula is the balance of the charges `strongBase + h = Kw / h + [A⁻]`, with
the share `Ka / (Ka + h)` of the base form. -/
noncomputable def strongBase (c Ka Kw h : ℝ) : ℝ :=
  c * Ka / (Ka + h) - h + Kw / h

/-- The part of the capacity that belongs to the buffer has one highest point. The fraction
$K_\mathrm{a}h/(K_\mathrm{a} + h)^2$ is never more than $\frac{1}{4}$, and it is $\frac{1}{4}$ when,
and only when, $h = K_\mathrm{a}$. Then the pH is the p$K_\mathrm{a}$, for every weak acid. -/
@[book "der:buf-capacity"]
theorem buffer_best {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    Ka * h / (Ka + h) ^ 2 ≤ 1 / 4 ∧ (Ka * h / (Ka + h) ^ 2 = 1 / 4 ↔ h = Ka) := by
  have h1 : 0 < (Ka + h) ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ h1 (by norm_num)]
    nlinarith [sq_nonneg (Ka - h)]
  · rw [div_eq_div_iff h1.ne' (by norm_num)]
    constructor
    · intro e
      have h0 : (h - Ka) ^ 2 = 0 := by linear_combination -e
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)
    · intro e
      rw [e]
      ring

/-- The concentration of the oxonium ion as a function of the pH, and its derivative. -/
private theorem hasDerivAt_oxonium {pH h : ℝ} (hh : h = (10 : ℝ) ^ (-pH)) :
    HasDerivAt (fun p : ℝ => (10 : ℝ) ^ (-p)) (-(Real.log 10 * h)) pH :=
  ((hasDerivAt_neg pH).const_rpow (by norm_num)).congr_deriv (by rw [← hh]; ring)

/-- **Derivation (the capacity of a buffer).** Write $h = 10^{-\mathrm{pH}}$. The strong base in the
solution has a derivative with respect to the pH at each pH, and it is
$\ln 10\,\bigl(c\,K_\mathrm{a}\,h/(K_\mathrm{a} + h)^2 + h + K_\mathrm{w}/h\bigr)$. -/
@[book "der:buf-capacity"]
theorem buffer_capacity {c Ka Kw : ℝ} (hKa : 0 < Ka) (pH h : ℝ) (hh : h = (10 : ℝ) ^ (-pH)) :
    HasDerivAt (fun p : ℝ => strongBase c Ka Kw ((10 : ℝ) ^ (-p)))
      (Real.log 10 * (c * Ka * h / (Ka + h) ^ 2 + h + Kw / h)) pH := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hpos : 0 < h := hh ▸ Real.rpow_pos_of_pos h10 _
  have hu : HasDerivAt (fun p : ℝ => (10 : ℝ) ^ (-p)) (-(Real.log 10 * h)) pH :=
    hasDerivAt_oxonium hh
  have hF : HasDerivAt (strongBase c Ka Kw) (-(c * Ka / (Ka + h) ^ 2) - 1 - Kw / h ^ 2) h := by
    have e1 : HasDerivAt (fun y : ℝ => Ka + y) 1 h := (hasDerivAt_id h).const_add Ka
    have e2 := (hasDerivAt_const h (c * Ka)).div e1 (by positivity)
    have e3 := (hasDerivAt_const h Kw).div (hasDerivAt_id h) hpos.ne'
    exact ((e2.sub (hasDerivAt_id h)).add e3).congr_deriv (by simp only [id]; ring)
  rw [hh] at hF
  refine (hF.comp pH hu).congr_deriv ?_
  rw [← hh]
  field_simp
  ring

/-- The open buffer and the closed one, side by side. Both hold the acid partner at the
concentration `s` and the base partner at `b`, with $K_\mathrm{a} = h\,b/s$. The capacity of the
closed buffer is $\ln 10\,(s + b)K_\mathrm{a}h/(K_\mathrm{a} + h)^2$, without the part of water. The
capacity $\ln 10\,b$ of the open one is larger by the factor $(b + s)/s$. -/
@[book "der:buf-open"]
theorem openBuffer_better {Ka h s b : ℝ} (hh : 0 < h) (hs : 0 < s) (hb : 0 < b)
    (acid : h * b = Ka * s) :
    Real.log 10 * b =
      (b + s) / s * (Real.log 10 * ((s + b) * Ka * h / (Ka + h) ^ 2)) := by
  have hKa : Ka = h * b / s := by rw [acid, mul_div_cancel_right₀ _ hs.ne']
  have h1 : Ka + h = h * (b + s) / s := by rw [hKa]; field_simp
  have h2 : b + s ≠ 0 := by positivity
  rw [h1, hKa]
  field_simp
  ring

/-- **Derivation (the capacity of an open buffer).** The concentration $s$ of the acid partner stays
fixed, so the base partner is $K_\mathrm{a}s/h$ with $h = 10^{-\mathrm{pH}}$. The strong base in the
solution is this and a constant $d$ for the other ions, which stay as they are. Then the derivative
of the strong base with respect to the pH is $\ln 10$ times the concentration of the base partner. -/
@[book "der:buf-open"]
theorem openBuffer_capacity (Ka s d : ℝ) (pH h : ℝ) (hh : h = (10 : ℝ) ^ (-pH)) :
    HasDerivAt (fun p : ℝ => Ka * s / (10 : ℝ) ^ (-p) + d) (Real.log 10 * (Ka * s / h)) pH := by
  have hpos : 0 < h := hh ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hne : (10 : ℝ) ^ (-pH) ≠ 0 := hh ▸ hpos.ne'
  refine (((hasDerivAt_const pH (Ka * s)).div (hasDerivAt_oxonium hh) hne).add_const
    d).congr_deriv ?_
  rw [← hh]
  field_simp
  ring

end Chemistry3.P2
