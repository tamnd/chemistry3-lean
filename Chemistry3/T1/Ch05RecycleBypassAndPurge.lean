/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# T1 Chapter 5: Recycle, Bypass and Purge

A loop: fresh feed comes in, a part reacts in each pass, and a part of the rest comes back. The
shares are the same in each round. This is the input. Lean checks what the whole plant uses, and
that a substance which does not react needs a purge.
-/

namespace Chemistry3.T1

open Filter Topology

variable {X r n f p : ℝ}

theorem loop_pos (hX : 0 < X) (hX1 : X ≤ 1) (hr1 : r ≤ 1) : 0 < 1 - (1 - X) * r := by
  have := mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hX1)
  linarith

/-- **Theorem (what the whole plant uses), the stream into the reactor.** One mole of fresh feed
comes in. The share $X$ of what enters the reactor reacts, with $0 < X ≤ 1$, and the share $r ≤ 1$
of the rest comes back. The loop is steady for exactly one stream $n$ into the reactor. The plant
uses $Xn$ of the mole, and this is $X/(1 - (1 - X)r)$. -/
@[book "thm:rec-rounds"]
theorem plant_uses (hX : 0 < X) (hX1 : X ≤ 1) (hr1 : r ≤ 1) :
    (n = 1 + r * (1 - X) * n ↔ n = 1 / (1 - (1 - X) * r)) ∧
      (n = 1 + r * (1 - X) * n → X * n = X / (1 - (1 - X) * r)) := by
  have h := (loop_pos hX hX1 hr1).ne'
  have e : n = 1 + r * (1 - X) * n ↔ n = 1 / (1 - (1 - X) * r) := by
    rw [eq_div_iff h]
    constructor <;> intro e <;> linear_combination e
  exact ⟨e, fun hn => by rw [e.mp hn, mul_one_div]⟩

/-- **Theorem (what the whole plant uses), round by round.** In round $k$, counted from 0, the
share $X((1 - X)r)^k$ of the fresh feed reacts. The sum of all rounds is the same
$X/(1 - (1 - X)r)$. -/
@[book "thm:rec-rounds"]
theorem rounds_add_up (hX : 0 < X) (hX1 : X ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun k : ℕ => X * ((1 - X) * r) ^ k) (X / (1 - (1 - X) * r)) := by
  have h0 : 0 ≤ (1 - X) * r := mul_nonneg (sub_nonneg.mpr hX1) hr
  have h1 : (1 - X) * r < 1 := by linarith [loop_pos hX hX1 hr1]
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one h0 h1).mul_left X

/-- **Theorem (what the whole plant uses), the two ends.** With $r = 0$ the plant uses the share of
one pass. With $r = 1$ it uses all, for each $X$ above zero. -/
@[book "thm:rec-rounds"]
theorem plant_ends (hX : 0 < X) :
    X / (1 - (1 - X) * 0) = X ∧ X / (1 - (1 - X) * 1) = 1 := by
  refine ⟨by simp, ?_⟩
  rw [mul_one, sub_sub_cancel, div_self hX.ne']

/-- **Theorem (what does not react leaves with the purge).** The feed brings `f` of a substance
that does not react, with `f` above zero. The purge is the stream `W`, and the share `x` of it is
this substance. In minus out is zero when, and only when, `x` is not zero and the purge is $f/x$. -/
@[book "thm:rec-inert"]
theorem purge_iff {W x : ℝ} (hf : 0 < f) : f - W * x = 0 ↔ x ≠ 0 ∧ W = f / x := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      linarith
    exact ⟨hx, by rw [eq_div_iff hx]; linarith⟩
  · rintro ⟨hx, rfl⟩
    rw [div_mul_cancel₀ _ hx, sub_self]

/-- **Theorem (what does not react leaves with the purge), no purge, no rest.** In each round `f`
comes in, with `f` above zero, and the share `p` of what is there leaves with the purge. For `p`
equal to zero there is no steady amount. For each other `p` there is exactly one. -/
@[book "thm:rec-inert"]
theorem inert_rests (hf : 0 < f) :
    (p = 0 → ¬∃ m : ℝ, (1 - p) * (m + f) = m) ∧
      (p ≠ 0 → ∃! m : ℝ, (1 - p) * (m + f) = m) := by
  refine ⟨?_, fun hp => ⟨(1 - p) * f / p, ?_, fun m hm => ?_⟩⟩
  · rintro rfl ⟨m, hm⟩
    linarith
  · change (1 - p) * ((1 - p) * f / p + f) = (1 - p) * f / p
    field_simp
    ring
  · have e : (1 - p) * (m + f) = m := hm
    rw [eq_div_iff hp]
    linear_combination -e

/-- **Theorem (what does not react leaves with the purge), what piles up.** Without a purge the
amount in the loop grows by `f` in each round, and it goes over every bound. -/
@[book "thm:rec-inert"]
theorem inert_piles_up {m : ℕ → ℝ} (hf : 0 < f) (h : ∀ k, m (k + 1) = m k + f) :
    (∀ k : ℕ, m k = m 0 + k * f) ∧ Tendsto m atTop atTop := by
  have e : ∀ k : ℕ, m k = m 0 + k * f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [h, ih]; push_cast; ring
  refine ⟨e, ?_⟩
  rw [funext e]
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hf)

end Chemistry3.T1
