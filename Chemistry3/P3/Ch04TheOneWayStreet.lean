/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# P3 Chapter 4: The One-Way Street

This module states and proves the Lean boxes of Chapter 4 of the volume P3.

* From the sentence of Kelvin follows the sentence of Clausius.
* The share of the round of Carnot with an ideal gas.
* No engine between the two baths has a larger share than a round that can run backward.

The second law itself is a statement on nature. Here it stands as a hypothesis, `SecondLaw`.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P3

open Real

/-! ### The law as a hypothesis -/

/-- The set `M` of all things that machines can do in whole rounds between a hot and a cold bath.
Each member is the pair of the heat from the hot bath and the heat from the cold bath. The energy
of the machine is as before, so the work that it gives is the sum of the two.

* `add`: two machines can stand side by side.
* `kelvin`: a machine that gives work must give some heat to the cold bath. -/
structure SecondLaw (M : Set (ℝ × ℝ)) : Prop where
  add : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ M
  kelvin : ∀ a ∈ M, 0 < a.1 + a.2 → a.2 < 0

/-- A machine can run for more than one round. -/
theorem SecondLaw.rounds {M : Set (ℝ × ℝ)} (h : SecondLaw M) {a : ℝ × ℝ} (ha : a ∈ M) {m : ℕ}
    (hm : 0 < m) : m • a ∈ M := by
  induction m, hm using Nat.le_induction with
  | base => rwa [zero_add, one_smul]
  | succ k _ ih =>
    rw [succ_nsmul]
    exact h.add _ ih _ ha

/-- **Derivation (if one falls, the other falls).** The sentence of Kelvin holds, and there is some
engine that gives work. Then no machine carries heat from the cold bath to the hot one with nothing
else happening. The numbers of the engine and of the machine do not matter. -/
@[book "der:one-kelvin-from-clausius"]
theorem clausius_of_kelvin {M : Set (ℝ × ℝ)} (h : SecondLaw M) {a : ℝ × ℝ} (ha : a ∈ M)
    (hwork : 0 < a.1 + a.2) {q : ℝ} (hq : 0 < q) : (-q, q) ∉ M := by
  intro hb
  obtain ⟨m, hm⟩ := exists_nat_gt (-a.2 / q)
  have hneg := h.kelvin a ha hwork
  have hm0 : 0 < m := by
    have h1 : (0 : ℝ) < m := (div_pos (neg_pos.mpr hneg) hq).trans hm
    exact_mod_cast h1
  rw [div_lt_iff₀ hq] at hm
  have h2 := h.kelvin _ (h.add _ ha _ (h.rounds hb hm0))
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul] at h2
  have h3 := h2 (by linarith)
  linarith

/-! ### The round of Carnot -/

/-- **Derivation (the largest share), the two heats.** The four strokes of the round with an ideal
gas: heat goes in at $T_\mathrm{h}$ from $V_1$ to $V_2$, and out at $T_\mathrm{c}$ from $V_3$ to
$V_4$. The two strokes without heat link the volumes, with $k = R/C_V$. Then
$q_\mathrm{c}/q_\mathrm{h} = -T_\mathrm{c}/T_\mathrm{h}$, and the share of the heat that becomes
work is $1 - T_\mathrm{c}/T_\mathrm{h}$. -/
@[book "der:one-carnot"]
theorem carnot_round {nR k Th Tc V₁ V₂ V₃ V₄ qh qc : ℝ} (hnR : 0 < nR) (hk : 0 < k) (hTh : 0 < Th)
    (hTc : 0 < Tc) (h₁ : 0 < V₁) (h₁₂ : V₁ < V₂) (h₃ : 0 < V₃) (h₄ : 0 < V₄)
    (hqh : qh = nR * Th * log (V₂ / V₁)) (hqc : qc = nR * Tc * log (V₄ / V₃))
    (h₂₃ : Th * V₂ ^ k = Tc * V₃ ^ k) (h₁₄ : Th * V₁ ^ k = Tc * V₄ ^ k) :
    qc / qh = -(Tc / Th) ∧ (qh + qc) / qh = 1 - Tc / Th := by
  have h₂ : 0 < V₂ := h₁.trans h₁₂
  have e {T V : ℝ} (hT : 0 < T) (hV : 0 < V) : log (T * V ^ k) = log T + k * log V := by
    rw [log_mul hT.ne' (rpow_pos_of_pos hV k).ne', log_rpow hV]
  have h5 := congrArg log h₂₃
  have h6 := congrArg log h₁₄
  rw [e hTh h₂, e hTc h₃] at h5
  rw [e hTh h₁, e hTc h₄] at h6
  have h7 : log V₂ - log V₁ = log V₃ - log V₄ :=
    mul_left_cancel₀ hk.ne' (by linear_combination h5 - h6)
  have h8 : 0 < log (V₂ / V₁) := log_pos ((one_lt_div h₁).mpr h₁₂)
  have h9 : log (V₄ / V₃) = -log (V₂ / V₁) := by
    rw [log_div h₄.ne' h₃.ne', log_div h₂.ne' h₁.ne']
    linear_combination -h7
  have hqh0 : qh ≠ 0 := by
    rw [hqh]
    exact (mul_pos (mul_pos hnR hTh) h8).ne'
  have h10 : qc / qh = -(Tc / Th) := by
    rw [div_eq_iff hqh0, hqh, hqc, h9]
    field_simp
  refine ⟨h10, ?_⟩
  rw [add_div, div_self hqh0, h10, ← sub_eq_add_neg]

/-! ### No engine is better -/

/-- Between two positive numbers there is a quotient of two whole numbers. -/
theorem exists_quotient_between {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ x * k < m ∧ m < y * k := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  have hq : (0 : ℝ) < q := hx.trans h1
  have hq' : 0 < q := by exact_mod_cast hq
  have hnum : 0 < q.num := Rat.num_pos.mpr hq'
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hcast : ((q.num.toNat : ℕ) : ℝ) = q * q.den := by
    have h3 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by rw [Int.toNat_of_nonneg hnum.le]
    have h4 : ((q * q.den : ℚ) : ℝ) = ((q.num : ℚ) : ℝ) := by rw [Rat.mul_den_eq_num]
    push_cast at h3 h4
    rw [h3, h4]
  refine ⟨q.num.toNat, q.den, by omega, q.den_pos, ?_, ?_⟩
  · rw [hcast]
    exact mul_lt_mul_of_pos_right h1 hden
  · rw [hcast]
    exact mul_lt_mul_of_pos_right h2 hden

/-- The share of the heat from the hot bath that becomes work. -/
noncomputable def share (a : ℝ × ℝ) : ℝ := (a.1 + a.2) / a.1

/-- **Derivation (the largest share), no engine is better.** The sentence of Kelvin holds. The
engine $b$ gives work and can run backward. Then no engine $a$ between the same two baths has a
larger share. The proof lets $a$ run for $m$ rounds and $b$ backward for $k$ rounds. -/
@[book "der:one-carnot"]
theorem no_engine_is_better {M : Set (ℝ × ℝ)} (h : SecondLaw M) {a b : ℝ × ℝ} (ha : a ∈ M)
    (hb : b ∈ M) (hback : -b ∈ M) (hwa : 0 < a.1 + a.2) (hwb : 0 < b.1 + b.2) :
    share a ≤ share b := by
  have ha2 := h.kelvin a ha hwa
  have hb2 := h.kelvin b hb hwb
  by_contra hlt
  rw [not_le, share, share, div_lt_div_iff₀ (by linarith) (by linarith)] at hlt
  -- the work of `b` over the work of `a` is smaller than the same ratio of the lost heats
  have h1 : (b.1 + b.2) / (a.1 + a.2) < b.2 / a.2 := by
    rw [← neg_div_neg_eq b.2 a.2, div_lt_div_iff₀ hwa (neg_pos.mpr ha2)]
    linarith
  obtain ⟨m, k, hm, hk, h2, h3⟩ := exists_quotient_between (div_pos hwb hwa) h1
  rw [div_mul_eq_mul_div, div_lt_iff₀ hwa] at h2
  rw [div_mul_eq_mul_div, ← neg_div_neg_eq, lt_div_iff₀ (neg_pos.mpr ha2)] at h3
  have h4 := h.kelvin _ (h.add _ (h.rounds ha hm) _ (h.rounds hback hk))
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
    nsmul_eq_mul] at h4
  have h5 := h4 (by linarith)
  linarith

/-- **Derivation (the largest share), one share for all.** Two engines between the same baths, and
both can run backward. Then they have the same share, whatever is inside. -/
@[book "der:one-carnot"]
theorem carnot_share {M : Set (ℝ × ℝ)} (h : SecondLaw M) {a b : ℝ × ℝ} (ha : a ∈ M) (hb : b ∈ M)
    (ha' : -a ∈ M) (hb' : -b ∈ M) (hwa : 0 < a.1 + a.2) (hwb : 0 < b.1 + b.2) :
    share a = share b :=
  (no_engine_is_better h ha hb hb' hwa hwb).antisymm (no_engine_is_better h hb ha ha' hwb hwa)

end Chemistry3.P3
