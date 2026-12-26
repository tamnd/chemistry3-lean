/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Chemistry3.Core

/-!
# P7 Chapter 7: How Fast Does an Electron Cross?

The equation of Butler and Volmer as a function of the overpotential. The equation is the input. It
belongs to a model, one step with one electron. Lean checks what the equation says: the current
grows with the overpotential, it is zero only at rest, and near rest it is a straight line.
-/

namespace Chemistry3.P7

open Real Filter Topology

/-- The current density of Butler and Volmer, with the exchange current density `j₀`, the transfer
coefficient `α`, `f` for $F/RT$ and the overpotential `η`. -/
noncomputable def butlerVolmer (j₀ α f η : ℝ) : ℝ :=
  j₀ * (exp ((1 - α) * f * η) - exp (-(α * f * η)))

variable {j₀ α f : ℝ}

/-- **Law (Butler and Volmer), more push gives more current.** For $j_0 > 0$, $F/RT > 0$ and
$0 ≤ α ≤ 1$ the current grows strictly with the overpotential. It is zero only at the
overpotential zero. -/
@[book "law:btv-butler-volmer"]
theorem current_grows (hj : 0 < j₀) (hf : 0 < f) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    StrictMono (butlerVolmer j₀ α f) ∧ ∀ η, butlerVolmer j₀ α f η = 0 ↔ η = 0 := by
  have hm : StrictMono (butlerVolmer j₀ α f) := by
    intro x y hxy
    refine mul_lt_mul_of_pos_left ?_ hj
    have a1 : (1 - α) * f * x ≤ (1 - α) * f * y :=
      mul_le_mul_of_nonneg_left hxy.le (mul_nonneg (by linarith) hf.le)
    have a2 : -(α * f * y) ≤ -(α * f * x) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hxy.le (mul_nonneg h0 hf.le))
    have b1 := exp_le_exp.mpr a1
    have b2 := exp_le_exp.mpr a2
    rcases h0.eq_or_lt with h | h
    · have a3 : (1 - α) * f * x < (1 - α) * f * y :=
        mul_lt_mul_of_pos_left hxy (mul_pos (by linarith) hf)
      linarith [exp_lt_exp.mpr a3]
    · have a3 : -(α * f * y) < -(α * f * x) :=
        neg_lt_neg (mul_lt_mul_of_pos_left hxy (mul_pos h hf))
      linarith [exp_lt_exp.mpr a3]
  refine ⟨hm, fun η => ?_⟩
  have hz : butlerVolmer j₀ α f 0 = 0 := by simp [butlerVolmer]
  exact ⟨fun h => hm.injective (h.trans hz.symm), fun h => by rw [h, hz]⟩

/-- **Law (Butler and Volmer), each current has one overpotential.** For $j_0 > 0$, $F/RT > 0$ and
$0 < α < 1$ each current density, in both directions and however large, belongs to exactly one
overpotential. -/
@[book "law:btv-butler-volmer"]
theorem one_overpotential (hj : 0 < j₀) (hf : 0 < f) (h0 : 0 < α) (h1 : α < 1) (j : ℝ) :
    ∃! η, butlerVolmer j₀ α f η = j := by
  have hc : Continuous (butlerVolmer j₀ α f) := by
    unfold butlerVolmer
    fun_prop
  have p1 : 0 < (1 - α) * f := mul_pos (by linarith) hf
  have p2 : 0 < α * f := mul_pos h0 hf
  have t1 : Tendsto (fun η : ℝ => (1 - α) * f * η) atTop atTop := tendsto_id.const_mul_atTop p1
  have t2 : Tendsto (fun η : ℝ => (1 - α) * f * η) atBot atBot := tendsto_id.const_mul_atBot p1
  have t3 : Tendsto (fun η : ℝ => -(α * f * η)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop p2)
  have t4 : Tendsto (fun η : ℝ => -(α * f * η)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot p2)
  have hup : Tendsto (butlerVolmer j₀ α f) atTop atTop := by
    refine Tendsto.const_mul_atTop hj ?_
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      (tendsto_exp_atTop.comp t1).atTop_add (tendsto_exp_atBot.comp t3).neg
  have hdown : Tendsto (butlerVolmer j₀ α f) atBot atBot := by
    refine Tendsto.const_mul_atBot hj ?_
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      (tendsto_exp_atBot.comp t2).add_atBot (tendsto_neg_atTop_atBot.comp
        (tendsto_exp_atTop.comp t4))
  obtain ⟨η, hη⟩ := hc.surjective hup hdown j
  exact ⟨η, hη, fun y hy =>
    (current_grows hj hf h0.le h1.le).1.injective (hy.trans hη.symm)⟩

/-- **Derivation (the straight part).** At rest the slope of the current against the overpotential
is $j_0 F/RT$. The transfer coefficient falls out. -/
@[book "der:btv-small"]
theorem slope_at_rest (j₀ α f : ℝ) : HasDerivAt (butlerVolmer j₀ α f) (j₀ * f) 0 := by
  have e1 : HasDerivAt (fun η : ℝ => exp ((1 - α) * f * η))
      (exp ((1 - α) * f * 0) * ((1 - α) * f * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul ((1 - α) * f)).exp
  have e2 : HasDerivAt (fun η : ℝ => exp (-(α * f * η)))
      (exp (-(α * f * 0)) * (-(α * f * 1))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (α * f)).neg.exp
  refine ((e1.sub e2).const_mul j₀).congr_deriv ?_
  simp only [mul_zero, neg_zero, exp_zero]
  ring

end Chemistry3.P7
