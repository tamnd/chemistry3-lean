/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# I2 Chapter 11: The Chelate Effect

The gain from two constants, and what happens to it when another concentration counts as 1. That the
standard free energy is $-RT \ln K$ is an input here.
-/

namespace Chemistry3.I2

open Finset Real

/-- **Derivation (the gain from two constants), the exchange.** The concentrations of the free
nickel, of the two free ligands and of the ammonia complex are above zero, and both constants belong
to the same free nickel. The quotient of the two overall constants is the constant of the exchange,
and the free nickel is not in it. -/
@[book "der:che-gain"]
theorem exchange_constant {ni en am c₃ c₆ : ℝ} (hni : 0 < ni) (hen : 0 < en) (ham : 0 < am)
    (h6 : 0 < c₆) :
    c₃ / (ni * en ^ 3) / (c₆ / (ni * am ^ 6)) = c₃ * am ^ 6 / (c₆ * en ^ 3) := by
  field_simp

/-- **Derivation (the gain from two constants), the free energy.** For two constants above zero the
gain is $-RT \ln 10$ times the difference of their logarithms to the base 10. -/
@[book "der:che-gain"]
theorem gain_from_logs {R T β₃ β₆ : ℝ} (h3 : 0 < β₃) (h6 : 0 < β₆) :
    -(R * T * log (β₃ / β₆)) = -(R * T * log 10 * (logb 10 β₃ - logb 10 β₆)) := by
  have h10 : log 10 ≠ 0 := (log_pos (by norm_num)).ne'
  have a : log 10 * logb 10 β₃ = log β₃ := mul_div_cancel₀ _ h10
  have b : log 10 * logb 10 β₆ = log β₆ := mul_div_cancel₀ _ h10
  rw [log_div h3.ne' h6.ne']
  linear_combination R * T * a - R * T * b

/-- The logarithm of a constant of equilibrium when the concentration `c` counts as 1. The substance
`i` has the concentration `a i` and the number `ν i`, above zero for what is formed and below zero
for what is used up. -/
theorem log_constant {ι : Type*} {s : Finset ι} {a : ι → ℝ} (ν : ι → ℤ) {c : ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hc : 0 < c) :
    log (∏ i ∈ s, (a i / c) ^ ν i) = ∑ i ∈ s, ν i * log (a i) - (∑ i ∈ s, (ν i : ℝ)) * log c := by
  rw [log_prod fun i hi => (zpow_pos (div_pos (ha i hi) hc) _).ne', sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [log_zpow, log_div (ha i hi).ne' hc.ne', mul_sub]

/-- **Law (the gain needs its unit).** A reaction makes `n` more particles than it uses up, where
`n` is the sum of the numbers `ν i`. All concentrations are above zero. When `c'` counts as 1 in
place of `c`, the standard free energy $-RT \ln K$ changes by $n\,RT \ln(c'/c)$. The two last
sentences of the law, on the heat and the entropy, are not in this proof. -/
@[book "law:che-unit-is-a-choice"]
theorem standard_choice {ι : Type*} {s : Finset ι} {a : ι → ℝ} (ν : ι → ℤ) {R T c c' : ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hc : 0 < c) (hc' : 0 < c') :
    -(R * T * log (∏ i ∈ s, (a i / c') ^ ν i)) - -(R * T * log (∏ i ∈ s, (a i / c) ^ ν i)) =
      (∑ i ∈ s, (ν i : ℝ)) * (R * T * log (c' / c)) := by
  rw [log_constant ν ha hc, log_constant ν ha hc', log_div hc'.ne' hc.ne']
  ring

end Chemistry3.I2
