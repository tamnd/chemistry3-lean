/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Chemistry3.Core

/-!
# P7 Chapter 8: Walls That Choose

The voltage of a wall that three ions cross. The fluxes of a wall with a constant field are the
input. They belong to a model. Lean checks that no net current crosses the wall at one voltage
only, and that this is the voltage of the equation of Goldman. With two plus ions it lies between
the balance voltages of the two.

The letter `u` stands for the voltage in units of $RT/F$.
-/

namespace Chemistry3.P7

open Real

/-- The common factor $u/(1 - e^{-u})$ of the fluxes. At $u = 0$ it is 1, the value of a wall with
no voltage on it. -/
noncomputable def fieldFactor (u : ℝ) : ℝ := if u = 0 then 1 else u / (1 - exp (-u))

/-- The flux out of the cell of an ion with the charge +1, with the permeability `P` and the
concentrations inside and outside. -/
noncomputable def fluxPlus (P cIn cOut u : ℝ) : ℝ := P * fieldFactor u * (cIn - cOut * exp (-u))

/-- The flux out of the cell of an ion with the charge -1. -/
noncomputable def fluxMinus (P cIn cOut u : ℝ) : ℝ := P * fieldFactor u * (cIn * exp (-u) - cOut)

theorem fieldFactor_ne_zero (u : ℝ) : fieldFactor u ≠ 0 := by
  unfold fieldFactor
  split_ifs with h
  · exact one_ne_zero
  · refine div_ne_zero h (sub_ne_zero.mpr fun e => h ?_)
    have := exp_eq_one_iff (-u) |>.mp e.symm
    linarith

variable {Pk Pn Pc ki ko ni no ci co u : ℝ}

/-- **Law (the equation of Goldman).** Potassium, sodium and chloride cross a wall with a constant
field. The two sums of the equation are above zero. Then no net current crosses the wall when, and
only when, the voltage in units of $RT/F$ is the logarithm of the quotient of the two sums. -/
@[book "law:wal-goldman"]
theorem goldman_iff (hO : 0 < Pk * ko + Pn * no + Pc * ci)
    (hI : 0 < Pk * ki + Pn * ni + Pc * co) :
    fluxPlus Pk ki ko u + fluxPlus Pn ni no u - fluxMinus Pc ci co u = 0 ↔
      u = log ((Pk * ko + Pn * no + Pc * ci) / (Pk * ki + Pn * ni + Pc * co)) := by
  have e : fluxPlus Pk ki ko u + fluxPlus Pn ni no u - fluxMinus Pc ci co u =
      fieldFactor u * ((Pk * ki + Pn * ni + Pc * co)
        - (Pk * ko + Pn * no + Pc * ci) * exp (-u)) := by
    unfold fluxPlus fluxMinus
    ring
  rw [e, mul_eq_zero, or_iff_right (fieldFactor_ne_zero u), sub_eq_zero]
  generalize Pk * ko + Pn * no + Pc * ci = O at hO ⊢
  generalize Pk * ki + Pn * ni + Pc * co = I at hI ⊢
  have k : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  constructor
  · intro h
    have e1 : O / I = exp u := by
      rw [div_eq_iff hI.ne']
      linear_combination (-exp u) * h - O * k
    rw [e1, log_exp]
  · intro h
    have e1 : exp u = O / I := by rw [h, exp_log (div_pos hO hI)]
    have hO0 : O ≠ 0 := hO.ne'
    rw [exp_neg, e1, inv_div]
    field_simp

/-- **Law (the equation of Goldman), between the two marks.** Two ions with the charge +1 cross the
wall, both permeabilities are above zero, and chloride does not cross. All four concentrations are
above zero, and the balance voltage of the first ion is lower than the one of the second ion. Then
the voltage lies strictly between these two. -/
@[book "law:wal-goldman"]
theorem goldman_between (hk : 0 < Pk) (hn : 0 < Pn) (hki : 0 < ki) (hko : 0 < ko) (hni : 0 < ni)
    (hno : 0 < no) (h : log (ko / ki) < log (no / ni)) :
    log (ko / ki) < log ((Pk * ko + Pn * no) / (Pk * ki + Pn * ni)) ∧
      log ((Pk * ko + Pn * no) / (Pk * ki + Pn * ni)) < log (no / ni) := by
  have hO : 0 < Pk * ko + Pn * no := by positivity
  have hI : 0 < Pk * ki + Pn * ni := by positivity
  have h' : ko * ni < no * ki :=
    (div_lt_div_iff₀ hki hni).mp ((log_lt_log_iff (div_pos hko hki) (div_pos hno hni)).mp h)
  constructor
  · refine log_lt_log (div_pos hko hki) ((div_lt_div_iff₀ hki hI).mpr ?_)
    linarith [mul_lt_mul_of_pos_left h' hn]
  · refine log_lt_log (div_pos hO hI) ((div_lt_div_iff₀ hI hni).mpr ?_)
    linarith [mul_lt_mul_of_pos_left h' hk]

end Chemistry3.P7
