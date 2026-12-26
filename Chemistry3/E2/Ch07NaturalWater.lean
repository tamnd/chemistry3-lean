/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNRpow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# E2 Chapter 7: Natural Water

The hydrogen ions of clean rain. The law of Henry, the constant of the acid and the balance of the
charges are inputs here.
-/

namespace Chemistry3.E2

/-- **Derivation (the hydrogen ions of a water that has nothing else in it).** The gas gives the
water $K_H\,p$ of carbon dioxide, a part of it gives away a proton with the constant $K_a$, and each
hydrogen ion `h` has its hydrogencarbonate `b`. The hydroxide is left out. The two constants, the
pressure and `h` are above zero. The conditions hold for some `b` when, and only when,
$h^2 = K_a K_H p$, and this is so for one `h` only, the square root. -/
@[book "der:rvr-root"]
theorem clean_rain {Ka KH p h : ℝ} (hK : 0 < KH) (hp : 0 < p) (hh : 0 < h) :
    ((∃ b, h = b ∧ Ka = h * b / (KH * p)) ↔ h ^ 2 = Ka * KH * p) ∧
      (h ^ 2 = Ka * KH * p ↔ h = √(Ka * KH * p)) := by
  have hq : KH * p ≠ 0 := (mul_pos hK hp).ne'
  refine ⟨⟨?_, fun e => ⟨h, rfl, ?_⟩⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
  · rintro ⟨b, rfl, e⟩
    rw [eq_div_iff hq] at e
    linear_combination -e
  · rw [eq_div_iff hq]
    linear_combination -e
  · rw [← e, Real.sqrt_sq hh.le]
  · have h0 : 0 < √(Ka * KH * p) := e ▸ hh
    have h1 := Real.sq_sqrt (Real.sqrt_pos.mp h0).le
    rwa [← e] at h1

end Chemistry3.E2
