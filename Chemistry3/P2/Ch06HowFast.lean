/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Chemistry3.Core

/-!
# P2 Chapter 6: How Fast?

This module states and proves the Lean boxes of Chapter 6 of the volume P2.

* The rate law of order `n` of one substance, `d[A]/dt = -k [A]ⁿ`, as a statement on the function
  that gives the concentration at each time. The start fixes the whole course.
* First order: `[A] = [A]₀ exp(-k t)` and nothing else. The half-life `log 2 / k` is the same at
  each time and for each start, and a graph of `log [A]` against the time is a straight line.
* Second order: `[A] = [A]₀ / (1 + k [A]₀ t)` and nothing else. The half-life `1 / (k [A])` grows as
  the substance runs out, and a graph of `1 / [A]` against the time is a straight line.

The assumption in each statement is the rate law itself, with a rate constant `k` that does not
change: one temperature, one volume and a well-stirred mixture. Lean checks what follows from the
rate law. It does not check that a reaction obeys it. An experiment does that.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.P2

open Real Set

/-! ### The rate law of one substance -/

/-- **Definition (order of a reaction of one substance).** The substance A runs down by the rate
law of order $n$ with the rate constant $k$ when $\mathrm{d}[\mathrm{A}]/\mathrm{d}t =
-k[\mathrm{A}]^n$ at each time of the set `s`. The function `A` gives the concentration at each
time. The set `s` is `Ici 0`, all times from the start on, or `Icc 0 T`, the times from the start
to $T$. At the start itself the derivative looks only at later times. -/
@[book "def:fas-order"]
def OrderLaw (k : ℝ) (n : ℕ) (s : Set ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt A (-(k * A t ^ n)) s t

variable {k c₀ T : ℝ} {n : ℕ} {s : Set ℝ} {A B : ℝ → ℝ}

/-- A rate law that holds at the times of `s` holds at the times of a part of `s`. -/
theorem OrderLaw.mono (h : OrderLaw k n s A) {s' : Set ℝ} (hs : s' ⊆ s) : OrderLaw k n s' A :=
  fun t ht => (h t (hs ht)).mono hs

/-- Only the concentrations at the times of `s` matter for the rate law on `s`. -/
theorem OrderLaw.congr (h : OrderLaw k n s B) (e : ∀ t ∈ s, A t = B t) : OrderLaw k n s A := by
  intro t ht
  rw [e t ht]
  exact (h t ht).congr e (e t ht)

theorem OrderLaw.continuousOn (h : OrderLaw k n s A) : ContinuousOn A s :=
  fun t ht => (h t ht).continuousWithinAt

/-- Two courses with the same rate law and the same start agree up to the time `T`. The difference
`A - B` has a rate that is at most a constant times `|A - B|`, so it stays zero (Gronwall). -/
theorem orderLaw_unique_Icc (hA : OrderLaw k n (Icc 0 T) A) (hB : OrderLaw k n (Icc 0 T) B)
    (h0 : A 0 = B 0) : ∀ t ∈ Icc 0 T, A t = B t := by
  let q : ℝ → ℝ := fun t => -(k * ∑ i ∈ Finset.range n, A t ^ i * B t ^ (n - 1 - i))
  have cq : ContinuousOn q (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      (hA.continuousOn.pow i).mul (hB.continuousOn.pow _))).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  intro t ht
  refine sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t => A t - B t) (f' := fun t => q t * (A t - B t)) (K := K)
    (hA.continuousOn.sub hB.continuousOn) (fun x hx => ?_) (sub_eq_zero.mpr h0)
    (fun x hx => ?_) t ht)
  · have hx' : x ∈ Icc 0 T := ⟨hx.1, hx.2.le⟩
    refine (((hA x hx').sub (hB x hx')).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)).congr_deriv ?_
    have := geom_sum₂_mul (A x) (B x) n
    simp only [q]
    linear_combination k * this
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x ⟨hx.1, hx.2.le⟩) (norm_nonneg _)

/-- **Derivation (the start fixes the course).** Two mixtures follow the same rate law of order $n$
with the same rate constant. If they start with the same concentration, they have the same
concentration at each later time. So a rate law and a start leave room for one curve only. -/
@[book "der:fas-one-course"]
theorem orderLaw_unique (hA : OrderLaw k n (Ici 0) A) (hB : OrderLaw k n (Ici 0) B)
    (h0 : A 0 = B 0) (t : ℝ) (ht : 0 ≤ t) : A t = B t :=
  orderLaw_unique_Icc (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self) h0 t
    (right_mem_Icc.mpr ht)

/-! ### First order -/

/-- The function `c₀ exp(-k t)` obeys the first-order rate law. -/
theorem firstOrder_solution (k c₀ : ℝ) (s : Set ℝ) :
    OrderLaw k 1 s fun t => c₀ * exp (-k * t) := fun t _ =>
  ((((hasDerivAt_id t).const_mul (-k)).exp.const_mul c₀).congr_deriv
    (by simp only [id]; ring)).hasDerivWithinAt

/-- **Derivation (how a first-order reaction runs down).** The rate of A is $-k[\mathrm{A}]$ at each
time and the start is $[\mathrm{A}]_0 = c_0$. This holds when, and only when,
$[\mathrm{A}] = c_0\,e^{-kt}$ at each time $t \ge 0$. So the exponential is a solution, and there
is no other. -/
@[book "der:fas-first-order"]
theorem firstOrder_iff :
    (OrderLaw k 1 (Ici 0) A ∧ A 0 = c₀) ↔ ∀ t, 0 ≤ t → A t = c₀ * exp (-k * t) := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    exact orderLaw_unique h (firstOrder_solution k c₀ _) (by simp [h0]) t ht
  · intro h
    exact ⟨(firstOrder_solution k c₀ _).congr h, by simp [h 0 le_rfl]⟩

/-- **Law (half-life of a first-order reaction).** A first-order reaction with the rate constant
$k > 0$ halves the concentration in each time $\ln 2 / k$. The time $t$ at which you start to count
and the start concentration $c_0$ make no difference. -/
@[book "law:fas-half-life"]
theorem half_life {k : ℝ} (c₀ t : ℝ) (hk : 0 < k) :
    c₀ * exp (-k * (t + log 2 / k)) = c₀ * exp (-k * t) / 2 := by
  have h : -k * (t + log 2 / k) = -k * t - log 2 := by field_simp; ring
  rw [h, exp_sub, exp_log two_pos, mul_div_assoc]

/-- **Derivation (the half-life).** In the first-order law with $k > 0$ and a start $c_0$ that is
not zero, the concentration is half of $c_0$ at the time $\ln 2 / k$ and at no other time. -/
@[book "der:fas-half-life"]
theorem half_life_iff {k c₀ : ℝ} (hk : 0 < k) (hc : c₀ ≠ 0) (t : ℝ) :
    c₀ * exp (-k * t) = c₀ / 2 ↔ t = log 2 / k := by
  have h : c₀ / 2 = c₀ * exp (-log 2) := by rw [exp_neg, exp_log two_pos, div_eq_mul_inv]
  rw [h, mul_right_inj' hc, exp_eq_exp, neg_mul, neg_inj, eq_div_iff hk.ne', mul_comm]

/-- **Derivation (the half-life).** If A runs down by the first-order rate law with $k > 0$, then
from any time $t \ge 0$ on, half of what is left is gone after the time $\ln 2 / k$. -/
@[book "der:fas-half-life"]
theorem firstOrder_half_life (hk : 0 < k) (h : OrderLaw k 1 (Ici 0) A) (t : ℝ) (ht : 0 ≤ t) :
    A (t + log 2 / k) = A t / 2 := by
  have hA := firstOrder_iff.mp ⟨h, rfl⟩
  have hl : 0 ≤ log 2 / k := div_nonneg (log_nonneg one_le_two) hk.le
  rw [hA _ (add_nonneg ht hl), hA t ht, half_life _ _ hk]

/-- **Corollary (after $m$ half-lives).** After $m$ half-lives of a first-order reaction the part
$1/2^m$ of the start is left: a half, a quarter, an eighth and so on. -/
@[book "cor:fas-half-lives"]
theorem firstOrder_half_lives (hk : 0 < k) (h : OrderLaw k 1 (Ici 0) A) (m : ℕ) :
    A (m * (log 2 / k)) = A 0 / 2 ^ m := by
  have hl : 0 ≤ log 2 / k := div_nonneg (log_nonneg one_le_two) hk.le
  induction m with
  | zero => simp
  | succ m ih =>
    have := firstOrder_half_life hk h (m * (log 2 / k)) (by positivity)
    rw [Nat.cast_succ, add_one_mul, this, ih, pow_succ, div_div]

/-- **Derivation (the straight line of a first-order reaction).** The concentration of A is positive
at each time. Then A runs down by the first-order rate law with the rate constant $k$ when, and
only when, $\ln[\mathrm{A}] = \ln[\mathrm{A}]_0 - kt$: the graph of $\ln[\mathrm{A}]$ against the
time is a straight line with the slope $-k$. -/
@[book "der:fas-first-order-line"]
theorem firstOrder_iff_log_line (hA : ∀ t, 0 ≤ t → 0 < A t) :
    OrderLaw k 1 (Ici 0) A ↔ ∀ t, 0 ≤ t → log (A t) = log (A 0) - k * t := by
  have key : OrderLaw k 1 (Ici 0) A ↔ ∀ t, 0 ≤ t → A t = A 0 * exp (-k * t) := by
    rw [← firstOrder_iff, and_iff_left rfl]
  rw [key]
  refine forall₂_congr fun t ht => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, log_mul (hA 0 le_rfl).ne' (exp_ne_zero _), log_exp]
    ring
  · rw [← exp_log (hA t ht), h, sub_eq_add_neg, exp_add, exp_log (hA 0 le_rfl), neg_mul]

/-! ### Second order -/

/-- The function `c₀ / (1 + k c₀ t)` obeys the second-order rate law from the start on. -/
theorem secondOrder_solution (hk : 0 ≤ k) (hc : 0 ≤ c₀) :
    OrderLaw k 2 (Ici 0) fun t => c₀ / (1 + k * c₀ * t) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hd : 1 + k * c₀ * t ≠ 0 := by positivity
  refine (((hasDerivAt_const t c₀).fun_div
    (((hasDerivAt_id t).const_mul (k * c₀)).const_add 1) hd).congr_deriv ?_).hasDerivWithinAt
  simp only [id, div_pow]
  ring

/-- **Derivation (how a second-order reaction runs down).** The rate of A is $-k[\mathrm{A}]^2$ at
each time and the start is $[\mathrm{A}]_0 = c_0$, with $k \ge 0$ and $c_0 \ge 0$. This holds when,
and only when, $[\mathrm{A}] = c_0 / (1 + k c_0 t)$ at each time $t \ge 0$. -/
@[book "der:fas-second-order"]
theorem secondOrder_iff (hk : 0 ≤ k) (hc : 0 ≤ c₀) :
    (OrderLaw k 2 (Ici 0) A ∧ A 0 = c₀) ↔ ∀ t, 0 ≤ t → A t = c₀ / (1 + k * c₀ * t) := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    exact orderLaw_unique h (secondOrder_solution hk hc) (by simp [h0]) t ht
  · intro h
    exact ⟨(secondOrder_solution hk hc).congr h, by simp [h 0 le_rfl]⟩

/-- A second-order reaction never uses up all of A. -/
theorem secondOrder_pos (hk : 0 ≤ k) (h : OrderLaw k 2 (Ici 0) A) (h0 : 0 < A 0) (t : ℝ)
    (ht : 0 ≤ t) : 0 < A t := by
  rw [(secondOrder_iff hk h0.le).mp ⟨h, rfl⟩ t ht]
  positivity

/-- **Derivation (half-life of a second-order reaction).** A runs down by the second-order rate law
with $k > 0$ from a positive start. From any time $t \ge 0$ on, half of what is left is gone after
the time $1/(k[\mathrm{A}])$, with the concentration $[\mathrm{A}]$ at the time $t$. So the first
half-life is $1/(k[\mathrm{A}]_0)$, and each half-life is twice as long as the one before. -/
@[book "der:fas-second-half-life"]
theorem secondOrder_half_life (hk : 0 < k) (h : OrderLaw k 2 (Ici 0) A) (h0 : 0 < A 0) (t : ℝ)
    (ht : 0 ≤ t) : A (t + 1 / (k * A t)) = A t / 2 := by
  have hA := (secondOrder_iff hk.le h0.le).mp ⟨h, rfl⟩
  have hp : 0 < A t := secondOrder_pos hk.le h h0 t ht
  have hd : 0 < 1 + k * A 0 * t := by positivity
  rw [hA (t + 1 / (k * A t)) (by positivity), hA t ht]
  field_simp
  ring

/-- **Derivation (the straight line of a second-order reaction).** The concentration of A is
positive at each time, and $k \ge 0$. Then A runs down by the second-order rate law with the rate
constant $k$ when, and only when, $1/[\mathrm{A}] = 1/[\mathrm{A}]_0 + kt$: the graph of
$1/[\mathrm{A}]$ against the time is a straight line with the slope $k$. -/
@[book "der:fas-second-order-line"]
theorem secondOrder_iff_inv_line (hk : 0 ≤ k) (hA : ∀ t, 0 ≤ t → 0 < A t) :
    OrderLaw k 2 (Ici 0) A ↔ ∀ t, 0 ≤ t → 1 / A t = 1 / A 0 + k * t := by
  have h0 := hA 0 le_rfl
  have key : OrderLaw k 2 (Ici 0) A ↔ ∀ t, 0 ≤ t → A t = A 0 / (1 + k * A 0 * t) := by
    rw [← secondOrder_iff hk h0.le, and_iff_left rfl]
  rw [key]
  refine forall₂_congr fun t ht => ?_
  have ht' := hA t ht
  have hd : 0 < 1 + k * A 0 * t := by positivity
  rw [eq_div_iff hd.ne', div_add' _ _ _ h0.ne', div_eq_div_iff ht'.ne' h0.ne']
  constructor <;> intro h <;> linear_combination -h

end Chemistry3.P2
