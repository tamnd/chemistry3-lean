/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.F1.Ch05Areas

/-!
# P3 Chapter 2: Where Did the Energy Go?

This module states and proves the Lean boxes of Chapter 2 of the volume P3.

* The work on the slowest path of an ideal gas, and that one step against the last pressure gives
  less.
* Temperature, volume and pressure of an ideal gas when no heat goes in or out.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Real Set

/-! ### The slowest path -/

/-- **Derivation (the work on the slowest path).** The gas is ideal and stays at one temperature,
and the pressure outside is the pressure of the gas at each volume on the way. Then the work that
goes into the gas is $-nRT\ln\frac{V_2}{V_1}$. -/
@[book "der:acc-slow-work"]
theorem slow_work {n R T V₁ V₂ : ℝ} {p : ℝ → ℝ} (h₁ : 0 < V₁) (h₂ : 0 < V₂)
    (hp : ∀ V, 0 < V → p V * V = n * R * T) :
    -∫ V in V₁..V₂, p V = -(n * R * T) * log (V₂ / V₁) :=
  F1.isothermal_work h₁ h₂ hp

/-- **Derivation (the work on the slowest path), against one step.** Let the gas grow from $V_1$ to
$V_2$ in one step, against the pressure $nRT/V_2$ that it has at the end. The work that it gives is
smaller than on the slowest path. -/
@[book "der:acc-slow-work"]
theorem one_step_gives_less {nRT V₁ V₂ : ℝ} (hnRT : 0 < nRT) (h₁ : 0 < V₁) (h : V₁ < V₂) :
    nRT / V₂ * (V₂ - V₁) < nRT * log (V₂ / V₁) := by
  have h₂ : 0 < V₂ := h₁.trans h
  have h3 := log_lt_sub_one_of_pos (div_pos h₁ h₂) ((div_lt_one h₂).mpr h).ne
  have h4 : log (V₂ / V₁) = -log (V₁ / V₂) := by rw [← log_inv, inv_div]
  have h5 : nRT / V₂ * (V₂ - V₁) = nRT * (1 - V₁ / V₂) := by field_simp
  rw [h4, h5]
  exact mul_lt_mul_of_pos_left (by linarith) hnRT

/-! ### No heat gets in -/

/-- **Derivation (temperature and volume without heat).** On the way from $V_1$ to $V_2$ no heat
goes in or out. So in each small step the energy of the gas changes by the work,
$nC_V\,\mathrm{d}T = -p\,\mathrm{d}V$ with $p = nRT/V$. Then $TV^{\gamma - 1}$ is the same at both
ends, with $\gamma = C_p/C_V$. The gas may grow or shrink on the way. -/
@[book "der:acc-adiabat"]
theorem adiabat_temperature {n R CV Cp V₁ V₂ : ℝ} {T T' : ℝ → ℝ} (hn : 0 < n) (hCV : 0 < CV)
    (hCp : Cp = CV + R) (h₁ : 0 < V₁) (h₂ : 0 < V₂)
    (hT : ∀ V ∈ uIcc V₁ V₂, HasDerivAt T (T' V) V)
    (hstep : ∀ V ∈ uIcc V₁ V₂, n * CV * T' V = -(n * R * T V / V)) :
    T V₁ * V₁ ^ (Cp / CV - 1) = T V₂ * V₂ ^ (Cp / CV - 1) := by
  have hg : Cp / CV - 1 = R / CV := by
    rw [hCp]
    field_simp
    ring
  rw [hg]
  have hd : ∀ V ∈ uIcc V₁ V₂, HasDerivAt (fun V => T V * V ^ (R / CV)) 0 V := by
    intro V hV
    have hV0 : 0 < V := (lt_min h₁ h₂).trans_le hV.1
    refine ((hT V hV).mul (hasDerivAt_rpow_const (p := R / CV) (Or.inl hV0.ne'))).congr_deriv ?_
    have h3 : T' V = -(R / CV * T V / V) := by
      refine mul_left_cancel₀ (mul_pos hn hCV).ne' ?_
      rw [hstep V hV]
      field_simp
    rw [rpow_sub_one hV0.ne', h3]
    ring
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ)) hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h4
  linarith

/-- **Derivation (temperature and volume without heat), pressure and volume.** When
$TV^{\gamma - 1}$ is the same at both ends and the gas is ideal, then $pV^\gamma$ is the same
too. -/
@[book "der:acc-adiabat"]
theorem adiabat_pressure {n R g T₁ T₂ V₁ V₂ p₁ p₂ : ℝ} (h₁ : 0 < V₁) (h₂ : 0 < V₂)
    (hgas₁ : p₁ * V₁ = n * R * T₁) (hgas₂ : p₂ * V₂ = n * R * T₂)
    (h : T₁ * V₁ ^ (g - 1) = T₂ * V₂ ^ (g - 1)) : p₁ * V₁ ^ g = p₂ * V₂ ^ g := by
  have e {V : ℝ} (hV : 0 < V) : V ^ g = V * V ^ (g - 1) := by
    rw [rpow_sub_one hV.ne', mul_div_cancel₀ _ hV.ne']
  rw [e h₁, e h₂, ← mul_assoc, ← mul_assoc, hgas₁, hgas₂, mul_assoc (n * R), h, ← mul_assoc]

end Chemistry3.P3
