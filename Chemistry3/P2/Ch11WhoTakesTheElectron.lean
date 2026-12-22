/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Chemistry3.Core

/-!
# P2 Chapter 11: Who Takes the Electron?

This module states and proves the Lean box of Chapter 11 of the volume P2: the voltage of a cell is
zero when, and only when, its mixture is at equilibrium.

The assumptions are the Nernst equation and the tie between the standard voltage and the equilibrium
constant. Lean checks what follows from the two. It does not check that a cell obeys them. A
voltmeter does that.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P2

open Real

/-- **Derivation (a flat cell is at equilibrium).** The reaction of a cell moves $z$ electrons and
has the equilibrium constant $K$. The voltage follows the Nernst equation
$E = E^\circ - \frac{RT}{zF}\ln Q$, with the quotient $Q$ of the mixture, and the standard voltage
is $E^\circ = \frac{RT}{zF}\ln K$. Then the voltage is zero exactly when $Q = K$. It is positive
exactly when $Q$ is smaller than $K$, and negative exactly when $Q$ is larger. The voltage is that
of a cell with no current. -/
@[book "der:ele-flat"]
theorem cell_flat_iff_equilibrium {E E₀ R T z F K Q : ℝ} (hR : 0 < R) (hT : 0 < T) (hz : 0 < z)
    (hF : 0 < F) (hK : 0 < K) (hQ : 0 < Q) (nernst : E = E₀ - R * T / (z * F) * log Q)
    (standard : E₀ = R * T / (z * F) * log K) :
    (E = 0 ↔ Q = K) ∧ (0 < E ↔ Q < K) ∧ (E < 0 ↔ K < Q) := by
  have hf : 0 < R * T / (z * F) := by positivity
  have hE : E = R * T / (z * F) * (log K - log Q) := by
    rw [nernst, standard, mul_sub]
  have h0 : E = 0 ↔ Q = K := by
    rw [hE, mul_eq_zero, or_iff_right hf.ne', sub_eq_zero]
    exact ⟨fun h => (log_injOn_pos hK hQ h).symm, fun h => by rw [h]⟩
  have h1 : 0 < E ↔ Q < K := by
    rw [hE, mul_pos_iff_of_pos_left hf, sub_pos, log_lt_log_iff hQ hK]
  have h2 : E < 0 ↔ K < Q := by
    rw [hE, ← neg_pos, ← mul_neg, neg_sub, mul_pos_iff_of_pos_left hf, sub_pos,
      log_lt_log_iff hK hQ]
  exact ⟨h0, h1, h2⟩

end Chemistry3.P2
