/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.F1.Ch06ManyVariables

/-!
# P3 Chapter 6: Two Energies

This module states and proves the Lean boxes of Chapter 6 of the volume P3.

* The two relations of Maxwell, from the equality of the mixed slopes.
* The slope of `G / T` against `1 / T` is the enthalpy.
* The energy as a function of the entropy comes back from the lowest values of `U - T S`, so the
  change of the variable loses nothing.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Filter Set Topology

/-! ### The relations of Maxwell -/

/-- The mixed slopes are equal. Around `x` the quantity `G` has the slopes `A` and `B`, and these
have slopes of their own at `x`. Then the slope of `A` with the second variable is the slope of `B`
with the first one. -/
theorem mixed_slopes {G A B : ℝ × ℝ → ℝ} {a b c d : ℝ} {x : ℝ × ℝ}
    (hG : ∀ᶠ y in 𝓝 x, F1.HasSlopes G (A y) (B y) y) (hA : F1.HasSlopes A a b x)
    (hB : F1.HasSlopes B c d x) : b = c := by
  have h := second_derivative_symmetric_of_eventually hG
    ((HasFDerivAt.smul_const hA (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (HasFDerivAt.smul_const hB (ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 1) (1, 0)
  simpa using h

/-- **Derivation (a relation of Maxwell), from the Gibbs energy.** Near a state the Gibbs energy
$G(T, p)$ has the slopes $-S$ and $V$. The entropy has the slope $s_p$ with the pressure, and the
volume has the slope $v_T$ with the temperature. Then $s_p = -v_T$. -/
@[book "der:gib-maxwell"]
theorem maxwell_gibbs {G S V : ℝ × ℝ → ℝ} {sT sp vT vp : ℝ} {x : ℝ × ℝ}
    (hG : ∀ᶠ y in 𝓝 x, F1.HasSlopes G (-S y) (V y) y) (hS : F1.HasSlopes S sT sp x)
    (hV : F1.HasSlopes V vT vp x) : sp = -vT := by
  have hS' : F1.HasSlopes (fun y => -S y) (-sT) (-sp) x := by
    refine (HasFDerivAt.neg hS).congr_fderiv ?_
    ext <;> simp
  linear_combination -mixed_slopes hG hS' hV

/-- **Derivation (a relation of Maxwell), from the Helmholtz energy.** Near a state the Helmholtz
energy $A(T, V)$ has the slopes $-S$ and $-p$. Then the slope of the entropy with the volume is the
slope of the pressure with the temperature. -/
@[book "der:gib-maxwell"]
theorem maxwell_helmholtz {A S p : ℝ × ℝ → ℝ} {sT sV pT pV : ℝ} {x : ℝ × ℝ}
    (hA : ∀ᶠ y in 𝓝 x, F1.HasSlopes A (-S y) (-p y) y) (hS : F1.HasSlopes S sT sV x)
    (hp : F1.HasSlopes p pT pV x) : sV = pT := by
  have hneg {f : ℝ × ℝ → ℝ} {a b : ℝ} (h : F1.HasSlopes f a b x) :
      F1.HasSlopes (fun y => -f y) (-a) (-b) x := by
    refine (HasFDerivAt.neg h).congr_fderiv ?_
    ext <;> simp
  linear_combination -mixed_slopes hA (hneg hS) (hneg hp)

/-! ### A heat without a calorimeter -/

/-- **Derivation (a heat without a calorimeter), against the temperature.** At constant pressure
$G$ has the slope $-S$. Then $G/T$ has the slope $-H/T^2$, with $H = G + TS$. -/
@[book "der:gib-gibbs-helmholtz"]
theorem slope_of_ratio {G : ℝ → ℝ} {S T : ℝ} (hT : T ≠ 0) (hG : HasDerivAt G (-S) T) :
    HasDerivAt (fun t => G t / t) (-(G T + T * S) / T ^ 2) T := by
  refine (hG.div (hasDerivAt_id' T) hT).congr_deriv ?_
  ring

/-- **Derivation (a heat without a calorimeter), against one over the temperature.** Draw $G/T$
against $u = 1/T$. The slope of this curve is $H = G + TS$. -/
@[book "der:gib-gibbs-helmholtz"]
theorem gibbs_helmholtz {G : ℝ → ℝ} {S T : ℝ} (hT : T ≠ 0) (hG : HasDerivAt G (-S) T) :
    HasDerivAt (fun u => G u⁻¹ / u⁻¹) (G T + T * S) T⁻¹ := by
  have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(T ^ 2)) T⁻¹ := by
    refine (hasDerivAt_inv (inv_ne_zero hT)).congr_deriv ?_
    rw [inv_pow, inv_inv]
  have h2 : HasDerivAt (fun t => G t / t) (-(G T + T * S) / T ^ 2) (T⁻¹)⁻¹ := by
    rw [inv_inv]
    exact slope_of_ratio hT hG
  refine (h2.comp T⁻¹ h1).congr_deriv ?_
  field_simp

/-! ### Nothing is lost when the variable changes -/

/-- A curve that bends upward lies above each of its tangents. -/
theorem above_tangent {D : Set ℝ} {U : ℝ → ℝ} {T s r : ℝ} (hU : ConvexOn ℝ D U) (hs : s ∈ D)
    (hr : r ∈ D) (hT : HasDerivAt U T s) : U s + T * (r - s) ≤ U r := by
  rcases lt_trichotomy s r with h | rfl | h
  · have h1 := hU.le_slope_of_hasDerivAt hs hr h hT
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h1
    linarith
  · simp
  · have h1 := hU.slope_le_of_hasDerivAt hr hs h hT
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h1
    linarith

/-- **Law (the fundamental equations), from the energy to the Helmholtz energy.** At one volume the
energy $U(S)$ bends upward, and its slope is the temperature. At the entropy $s$ with the slope $T$
the quantity $U - TS$ has its lowest value, and that value is $A(T)$. -/
@[book "law:gib-fundamental"]
theorem lowest_at_slope {D : Set ℝ} {U : ℝ → ℝ} {T s : ℝ} (hU : ConvexOn ℝ D U) (hs : s ∈ D)
    (hT : HasDerivAt U T s) : IsLeast ((fun r => U r - T * r) '' D) (U s - T * s) := by
  refine ⟨mem_image_of_mem _ hs, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have := above_tangent hU hs hr hT
  change _ ≤ U r - T * r
  linarith

/-- **Law (the fundamental equations), and back.** Somebody has only the lowest values $A(T)$ for
all temperatures that occur. Then $U(S)$ at any entropy $s$ is the highest value of $A(T) + Ts$. So
the Helmholtz energy holds the same knowledge as the energy. -/
@[book "law:gib-fundamental"]
theorem energy_comes_back {D : Set ℝ} {U T A : ℝ → ℝ} (hU : ConvexOn ℝ D U)
    (hT : ∀ r ∈ D, HasDerivAt U (T r) r)
    (hA : ∀ r ∈ D, IsLeast ((fun q => U q - T r * q) '' D) (A (T r))) {s : ℝ} (hs : s ∈ D) :
    IsGreatest ((fun r => A (T r) + T r * s) '' D) (U s) := by
  have hval (r : ℝ) (hr : r ∈ D) : A (T r) = U r - T r * r :=
    (hA r hr).unique (lowest_at_slope hU hr (hT r hr))
  refine ⟨⟨s, hs, ?_⟩, ?_⟩
  · change A (T s) + T s * s = U s
    rw [hval s hs]
    ring
  · rintro _ ⟨r, hr, rfl⟩
    have := above_tangent hU hr hs (hT r hr)
    change A (T r) + T r * s ≤ U s
    rw [hval r hr]
    linarith

end Chemistry3.P3
