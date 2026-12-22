/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Chemistry3.Core

/-!
# P1 Chapter 4: What Is Inside?

This module states and proves the Lean boxes of Chapter 4 of the volume P1.

* The mean mass of an element lies between the lightest and the heaviest isotope, and the mean mass
  of two isotopes fixes their shares.
* The pattern of lines of a molecule with `n` atoms of an element with two isotopes.

The assumption for the pattern is that each atom of a molecule is taken by chance and does not
depend on the other atoms. Lean checks what follows from it. It does not check that a mass
spectrometer shows this pattern.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P1

open Finset

/-! ### The mean mass -/

/-- **Derivation (the mean mass lies between the isotopes).** An element has the isotopes $i$ with
the masses $m_i$ and the shares $x_i$. No share is negative, and the shares add up to 1. If each
mass lies between $a$ and $b$, then the mean mass $\sum_i x_i m_i$ lies between $a$ and $b$ too. So
the mean mass is never below the lightest isotope and never above the heaviest one. -/
@[book "der:nuc-mean-mass"]
theorem meanMass_between {ι : Type*} [Fintype ι] {x m : ι → ℝ} {a b : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (hm : ∀ i, a ≤ m i ∧ m i ≤ b) :
    a ≤ ∑ i, x i * m i ∧ ∑ i, x i * m i ≤ b := by
  constructor
  · calc a = ∑ i, x i * a := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i, x i * m i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i).1 (hx i)
  · calc ∑ i, x i * m i ≤ ∑ i, x i * b :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i).2 (hx i)
      _ = b := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Derivation (the shares from the mean mass).** An element has two isotopes with the masses
$m_1 < m_2$. A share $x$ of the light one gives the mean mass $M$ exactly when
$x = (m_2 - M)/(m_2 - m_1)$. This number is a possible share, from 0 to 1, exactly when $M$ lies
between the two masses. So one weighed number, the mean mass, fixes both shares. With three
isotopes it does not. -/
@[book "der:nuc-mean-mass"]
theorem share_from_meanMass {m₁ m₂ : ℝ} (hm : m₁ < m₂) (M : ℝ) :
    (∀ x : ℝ, x * m₁ + (1 - x) * m₂ = M ↔ x = (m₂ - M) / (m₂ - m₁)) ∧
      (0 ≤ (m₂ - M) / (m₂ - m₁) ∧ (m₂ - M) / (m₂ - m₁) ≤ 1 ↔ m₁ ≤ M ∧ M ≤ m₂) := by
  have hd : 0 < m₂ - m₁ := sub_pos.mpr hm
  refine ⟨fun x => ?_, ?_⟩
  · rw [eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith
  · rw [le_div_iff₀ hd, div_le_one hd, zero_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### The pattern of a molecule -/

/-- The share of one molecule with `n` atoms of an element with two isotopes. The set `s` says which
of the `n` places hold a heavy atom. The number `x` is the share of the light isotope in the
element. The atoms do not depend on each other, so the shares of the places multiply. -/
noncomputable def moleculeShare (n : ℕ) (x : ℝ) (s : Finset (Fin n)) : ℝ :=
  ∏ i, if i ∈ s then 1 - x else x

/-- The share of the line with `k` heavy atoms: all molecules with `k` heavy atoms have the same
mass, whatever places the heavy atoms have, so they make one line. -/
noncomputable def lineShare (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : Finset (Fin n)), moleculeShare n x s

private lemma lineShare_formula (n : ℕ) (x : ℝ) (k : ℕ) :
    lineShare n x k = n.choose k * x ^ (n - k) * (1 - x) ^ k := by
  have h : ∀ s ∈ powersetCard k (univ : Finset (Fin n)),
      moleculeShare n x s = x ^ (n - k) * (1 - x) ^ k := by
    intro s hs
    have hk : #s = k := (mem_powersetCard.mp hs).2
    rw [moleculeShare, prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
      filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl,
      Fintype.card_fin, hk, mul_comm]
  rw [lineShare, sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- **Derivation (no molecule is forgotten).** The shares of all lines of the pattern, from no heavy
atom to $n$ heavy atoms, add up to 1. -/
@[book "der:nuc-chlorine-pattern"]
theorem sum_lineShare (n : ℕ) (x : ℝ) : ∑ k ∈ range (n + 1), lineShare n x k = 1 := by
  have h := add_pow (1 - x) x n
  rw [sub_add_cancel, one_pow] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [lineShare_formula]
  ring

/-- **Derivation (the pattern of a molecule).** A molecule has $n$ atoms of an element with two
isotopes, and the share of the light one is $x$. Each atom is taken by chance and does not depend on
the others. Then the line of the molecules with $k$ heavy atoms has the share
$\binom{n}{k}\,x^{\,n-k}(1-x)^k$. For two atoms these are $x^2$, $2x(1-x)$ and $(1-x)^2$. -/
@[book "der:nuc-chlorine-pattern"]
theorem lineShare_eq (n : ℕ) (x : ℝ) (k : ℕ) :
    lineShare n x k = n.choose k * x ^ (n - k) * (1 - x) ^ k :=
  lineShare_formula n x k

end Chemistry3.P1
