/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Chemistry3.F1.Ch06ManyVariables

/-!
# P3 Chapter 1: What a Thermometer Tells

This module states and proves the Lean box of Chapter 1 of the volume P3: no quantity of
temperature and volume has the heat of an ideal gas as its change. F1 Chapter 6 proves the same for
the work, with temperature and pressure. A quantity for the heat would give one for the work.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Set

/-- **Derivation (no function has the heat as its change).** Take any rectangle of temperatures and
volumes, as small as you like. There is no quantity $q(T, V)$ on it with the slope $c$ in the
direction of the temperature and the slope $nRT/V$ in the direction of the volume. The number $c$
is $\frac{3}{2}nR$ for a gas of single atoms, and the statement holds for any other number too. -/
@[book "der:zer-heat-not-exact"]
theorem no_heat_function {nR c T₁ T₂ V₁ V₂ : ℝ} (hnR : 0 < nR) (hT : T₁ < T₂) (hV₁ : 0 < V₁)
    (hV : V₁ < V₂) :
    ¬∃ q : ℝ → ℝ → ℝ, ∀ T ∈ Ioo T₁ T₂, ∀ V ∈ Ioo V₁ V₂,
      HasDerivAt (fun s => q s V) c T ∧ HasDerivAt (fun v => q T v) (nR * T / V) V := by
  rintro ⟨q, hq⟩
  refine F1.no_work_function hnR hT hV₁ hV
    ⟨fun T V => (c + nR) * T - q T V, fun T hT V hV => ⟨?_, ?_⟩⟩
  · exact (((hasDerivAt_id' T).const_mul (c + nR)).sub (hq T hT V hV).1).congr_deriv (by ring)
  · exact (hq T hT V hV).2.const_sub ((c + nR) * T)

end Chemistry3.P3
