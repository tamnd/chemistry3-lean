/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.RealVectorSpace
import Chemistry3.Core

/-!
# S13 Chapter 12: Unstable Hearts

This module states and proves the Lean box of Chapter 12 of the volume S13: the law "half and half
again".

An atom does not age. So the share that is left after two times is the product of the two shares.
This is a fact of experience. Lean proves what follows from it for all atoms together.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.S13

open Real

/-- The share `s t` of the atoms that is left after the time `t`, when an atom does not age: the
share after two times is the product, it is never zero, and it changes without a jump. -/
structure NoAge (s : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < s t
  mul : ∀ a b, 0 ≤ a → 0 ≤ b → s (a + b) = s a * s b
  cont : ContinuousOn s (Set.Ici 0)

/-- The logarithm of the share, carried over to the times before the start. -/
theorem NoAge.log_eq {s : ℝ → ℝ} (h : NoAge s) {t : ℝ} (ht : 0 ≤ t) :
    log (s t) = t * log (s 1) := by
  have hf : ContinuousOn (fun t => log (s t)) (Set.Ici 0) := h.cont.log fun t ht => (h.pos t ht).ne'
  have hadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : log (s (a + b)) = log (s a) + log (s b) := by
    rw [h.mul a b ha hb, log_mul (h.pos a ha).ne' (h.pos b hb).ne']
  have h00 : log (s 0) = 0 := by
    have := hadd 0 0 le_rfl le_rfl
    rw [add_zero] at this
    linarith
  let G : ℝ → ℝ := fun t => log (s (max t 0)) - log (s (max (-t) 0))
  have hG : ∀ t, 0 ≤ t → G t = log (s t) := fun t ht => by
    change log (s (max t 0)) - log (s (max (-t) 0)) = _
    rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), h00, sub_zero]
  have hGadd (a b : ℝ) : G (a + b) = G a + G b := by
    have p (c : ℝ) : 0 ≤ max c 0 := le_max_right c 0
    have e (c : ℝ) : max c 0 - max (-c) 0 = c := max_zero_sub_max_neg_zero_eq_self c
    have k : max (a + b) 0 + (max (-a) 0 + max (-b) 0) =
        max a 0 + max b 0 + max (-(a + b)) 0 := by
      linear_combination e (a + b) - e a - e b
    have k1 := congrArg (fun t => log (s t)) k
    simp only at k1
    rw [hadd _ _ (p _) (add_nonneg (p _) (p _)), hadd _ _ (p _) (p _),
      hadd _ _ (add_nonneg (p _) (p _)) (p _), hadd _ _ (p _) (p _)] at k1
    change _ - _ = (_ - _) + (_ - _)
    linarith
  have hGc : Continuous G :=
    (hf.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0).sub
      (hf.comp_continuous (continuous_neg.max continuous_const) fun t => le_max_right (-t) 0)
  have hlin := map_real_smul (AddMonoidHom.mk' G hGadd) hGc t 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at hlin
  change G t = t * G 1 at hlin
  rwa [hG t ht, hG 1 zero_le_one] at hlin

/-- **Law (half and half again).** An atom does not age, and after the half-life $T$ one half of the
atoms is left. Then after $n = t/T$ half-lives the share $(1/2)^n$ is left. The number $n$ need not
be a whole number. -/
@[book "law:dec-half"]
theorem share_left {s : ℝ → ℝ} (h : NoAge s) {T : ℝ} (hT : 0 < T) (hhalf : s T = 1 / 2) {t : ℝ}
    (ht : 0 ≤ t) : s t = (1 / 2) ^ (t / T) := by
  have h1 := h.log_eq hT.le
  have h2 := h.log_eq ht
  have h3 : log (s 1) = log (1 / 2) / T := by
    rw [eq_div_iff hT.ne', ← hhalf, h1, mul_comm]
  rw [rpow_def_of_pos (by norm_num), ← exp_log (h.pos t ht), h2, h3]
  congr 1
  ring

/-- **Law (half and half again), from any start.** Read the curve at any time $t$, and once more
after one half-life. The second value is one half of the first. -/
@[book "law:dec-half"]
theorem half_from_any_start {s : ℝ → ℝ} (h : NoAge s) {T : ℝ} (hT : 0 < T) (hhalf : s T = 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) : s (t + T) = s t / 2 := by
  rw [h.mul t T ht hT.le, hhalf, mul_one_div]

end Chemistry3.S13
