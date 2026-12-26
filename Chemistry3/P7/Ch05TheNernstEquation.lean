/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Chemistry3.Core

/-!
# P7 Chapter 5: The Nernst Equation

An ion that crosses the border of a metal and its solution has the same electrochemical potential
on both sides at rest. This is the input, and it is a law of nature. Lean checks what follows from
it for the step of the potential.
-/

namespace Chemistry3.P7

open Real

variable {R T F z a a₁ a₂ muW muM φW φM : ℝ}

/-- **Derivation (the law of Nernst from one border).** The ion has the charge number $z ≠ 0$. Its
electrochemical potentials in the water and in the metal are equal when, and only when, the step
of the potential is a constant plus $(RT/zF) \ln a$. The Faraday constant is above zero. In the
book the activity `a` is above zero too, for only then does its logarithm have a sense. -/
@[book "der:nst-from-one-border"]
theorem nernst_iff (hF : 0 < F) (hz : z ≠ 0) :
    muW + R * T * log a + z * F * φW = muM + z * F * φM ↔
      φM - φW = (muW - muM) / (z * F) + R * T / (z * F) * log a := by
  have h : z * F ≠ 0 := mul_ne_zero hz hF.ne'
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  constructor <;> intro e <;> linear_combination -e

/-- The electrode potential of a metal in its ions, with the constant part $E°$ (here `E₀`). -/
noncomputable def electrodePotential (E₀ R T F z a : ℝ) : ℝ := E₀ + R * T / (z * F) * log a

/-- **Derivation (the law of Nernst from one border), reading the result.** At the activity 1 the
potential is $E°$. Between two activities above zero the potential changes by
$(RT/zF) \ln(a_2/a_1)$, so only their quotient counts. -/
@[book "der:nst-from-one-border"]
theorem only_the_quotient_counts (E₀ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    electrodePotential E₀ R T F z 1 = E₀ ∧
      electrodePotential E₀ R T F z a₂ - electrodePotential E₀ R T F z a₁ =
        R * T / (z * F) * log (a₂ / a₁) := by
  constructor
  · simp [electrodePotential]
  · rw [electrodePotential, electrodePotential, log_div h₂.ne' h₁.ne']
    ring

end Chemistry3.P7
