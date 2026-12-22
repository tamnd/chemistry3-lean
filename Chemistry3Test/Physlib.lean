/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Physlib.Units.LTMCTDimensionBase
import Chemistry3.Core

/-!
# A tie to a statement on Physlib

This module checks that the package builds on Physlib. It imports one narrow module of Physlib,
the dimensions over length, time, mass, charge and temperature, and ties one theorem with
`@[book]`. The golden file `tests/golden/physlib.json` holds the expected output of
`lake exe bookexport --no-git --out build/physlib.json Chemistry3Test.Physlib`, and
`lake exe checkaxioms Chemistry3Test.Physlib` finds no `sorry` and no new axiom.
-/

namespace Chemistry3Test

open Dimension

/-- **Proposition (work and kinetic energy).** Work, a force times a distance, has the dimension
of kinetic energy, a mass times the square of a speed: $(M L T^{-2}) L = M (L T^{-1})^2$. -/
@[book "prop:work-energy-dimension"]
theorem work_dimension_eq_kineticEnergy_dimension :
    (M𝓭 * L𝓭 / T𝓭 ^ 2) * L𝓭 = M𝓭 * (L𝓭 / T𝓭) ^ 2 := by
  ext b
  simp only [mul_exponent, div_exponent, epow_exponent]
  ring

end Chemistry3Test
