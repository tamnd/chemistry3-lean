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
    ((hasDerivAt_neg pH).const_rpow h10).congr_deriv (by rw [← hh]; ring)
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

end Chemistry3.P2
