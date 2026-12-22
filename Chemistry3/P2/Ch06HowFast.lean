/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
* Zero order: `[A] = [A]₀ - k t` until A is used up, with the half-life `[A]₀ / (2 k)`.
* The vitamin C clock: a lower and an upper bound for the time of the switch. The published formula
  is the lower bound.
* Why warm is faster: the part of the meetings with enough energy, the straight line of `log k`
  against `1 / T`, and the activation energy from two temperatures.
* What a mechanism is: two steps in a row, where the slow step sets the pace, and a fast equilibrium
  before a slow step.

The assumption in each statement is the rate law itself, with a rate constant `k` that does not
change: one temperature, one volume and a well-stirred mixture. Lean checks what follows from the
rate law. It does not check that a reaction obeys it. An experiment does that.

The constant `k` of the statements on one substance A belongs to the change of A. When the equation
of the reaction has `2 A`, this `k` is two times the rate constant of the reaction, because P2
divides the rate by the stoichiometric number. Look at this before you put a `k` from a table into
a half-life or a straight line.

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
to $T$. At the start itself the derivative looks only at later times, and at the end $T$ of
`Icc 0 T` only at earlier times. The constant $k$ belongs to the change of A: when the equation of
the reaction has 2 A, $k$ is two times the rate constant of the reaction, because the rate of the
reaction is the change divided by the stoichiometric number. -/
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
@[book "der:fas-first-order"]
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
is no other. The constant $k$ belongs to the change of A. -/
@[book "der:fas-first-order"]
theorem firstOrder_iff :
    (OrderLaw k 1 (Ici 0) A ∧ A 0 = c₀) ↔ ∀ t, 0 ≤ t → A t = c₀ * exp (-k * t) := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    exact orderLaw_unique h (firstOrder_solution k c₀ _) (by simp [h0]) t ht
  · intro h
    exact ⟨(firstOrder_solution k c₀ _).congr h, by simp [h 0 le_rfl]⟩

/-- The function `c₀ exp(-k t)` with `k > 0` is halved in each time `log 2 / k`. This is about the
function only. The law for a reaction is `firstOrder_half_life`. -/
theorem half_life {k : ℝ} (c₀ t : ℝ) (hk : 0 < k) :
    c₀ * exp (-k * (t + log 2 / k)) = c₀ * exp (-k * t) / 2 := by
  have h : -k * (t + log 2 / k) = -k * t - log 2 := by field_simp; ring
  rw [h, exp_sub, exp_log two_pos, mul_div_assoc]

/-- **Derivation (the half-life).** Take the course $c_0\,e^{-kt}$ of a first-order reaction, with
$k > 0$ and a start $c_0$ that is not zero. The concentration is half of $c_0$ at the time
$\ln 2 / k$ and at no other time. The constant $k$ belongs to the change of A. -/
@[book "der:fas-half-life"]
theorem half_life_iff {k c₀ : ℝ} (hk : 0 < k) (hc : c₀ ≠ 0) (t : ℝ) :
    c₀ * exp (-k * t) = c₀ / 2 ↔ t = log 2 / k := by
  have h : c₀ / 2 = c₀ * exp (-log 2) := by rw [exp_neg, exp_log two_pos, div_eq_mul_inv]
  rw [h, mul_right_inj' hc, exp_eq_exp, neg_mul, neg_inj, eq_div_iff hk.ne', mul_comm]

/-- **Derivation (after $m$ half-lives).** After $m$ half-lives of a first-order reaction the part
$1/2^m$ of the start is left: a half, a quarter, an eighth and so on. One half-life is
$\ln 2 / k$, and $k$ belongs to the change of A. -/
@[book "der:fas-half-life"]
theorem firstOrder_half_lives (hk : 0 < k) (h : OrderLaw k 1 (Ici 0) A) (m : ℕ) :
    A (m * (log 2 / k)) = A 0 / 2 ^ m := by
  have hA := firstOrder_iff.mp ⟨h, rfl⟩
  have hl : 0 ≤ (m : ℝ) * (log 2 / k) :=
    mul_nonneg m.cast_nonneg (div_nonneg (log_nonneg one_le_two) hk.le)
  have e : -k * (m * (log 2 / k)) = -(m * log 2) := by
    rw [neg_mul, mul_left_comm, mul_div_cancel₀ _ hk.ne']
  rw [hA _ hl, e, exp_neg, exp_nat_mul, exp_log two_pos, div_eq_mul_inv]

/-- **Derivation (half-life of a first-order reaction).** If A runs down by the first-order rate law
with $k > 0$, then from any time $t \ge 0$ on, half of what is left is gone after the time
$\ln 2 / k$.
The time $t$ at which you start to count and the concentration at that time make no difference. The
constant $k$ belongs to the change of A: when the equation of the reaction has 2 A, $k$ is two
times the rate constant of the reaction. -/
@[book "der:fas-half-life"]
theorem firstOrder_half_life (hk : 0 < k) (h : OrderLaw k 1 (Ici 0) A) (t : ℝ) (ht : 0 ≤ t) :
    A (t + log 2 / k) = A t / 2 := by
  have hA := firstOrder_iff.mp ⟨h, rfl⟩
  have hl : 0 ≤ log 2 / k := div_nonneg (log_nonneg one_le_two) hk.le
  rw [hA _ (add_nonneg ht hl), hA t ht, half_life _ _ hk]

/-- **Derivation (the straight line of a first-order reaction).** The concentration of A is positive
at each time. Then A runs down by the first-order rate law with the rate constant $k$ when, and
only when, $\ln[\mathrm{A}] = \ln[\mathrm{A}]_0 - kt$: the graph of $\ln[\mathrm{A}]$ against the
time is a straight line with the slope $-k$. This $k$ belongs to the change of A: when the equation
of the reaction has 2 A, the slope is $-2$ times the rate constant of the reaction. -/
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
and only when, $[\mathrm{A}] = c_0 / (1 + k c_0 t)$ at each time $t \ge 0$. The constant $k$ belongs
to the change of A. -/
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
half-life is $1/(k[\mathrm{A}]_0)$, and each half-life is twice as long as the one before. The
constant $k$ belongs to the change of A: when the equation of the reaction has 2 A, $k$ is two
times the rate constant of the reaction. -/
@[book "der:fas-second-order"]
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
$1/[\mathrm{A}]$ against the time is a straight line with the slope $k$. This $k$ belongs to the
change of A: when the equation of the reaction has 2 A, the slope is two times the rate constant
of the reaction. -/
@[book "der:fas-second-order"]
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

/-! ### Zero order -/

/-- The function `c₀ - k t` obeys the zero-order rate law. -/
theorem zeroOrder_solution (k c₀ : ℝ) (s : Set ℝ) : OrderLaw k 0 s fun t => c₀ - k * t :=
  fun t _ => ((((hasDerivAt_id t).const_mul k).const_sub c₀).congr_deriv
    (by simp)).hasDerivWithinAt

/-- **Derivation (how a zero-order reaction runs down).** The rate of A is $-k$ at each time from
$0$ to $T$, whatever is left of A, and the start is $[\mathrm{A}]_0 = c_0$. This holds when, and
only when, $[\mathrm{A}] = c_0 - kt$ at each of these times. The law ends when A is used up, so
the statement has an end $T$. The constant $k$ belongs to the change of A: when the equation of the
reaction has 2 A, $k$ is two times the rate constant of the reaction. -/
@[book "der:fas-zero-order"]
theorem zeroOrder_iff (hT : 0 ≤ T) :
    (OrderLaw k 0 (Icc 0 T) A ∧ A 0 = c₀) ↔ ∀ t ∈ Icc 0 T, A t = c₀ - k * t := by
  constructor
  · rintro ⟨h, h0⟩ t ht
    exact orderLaw_unique_Icc h (zeroOrder_solution k c₀ _) (by simp [h0]) t ht
  · intro h
    exact ⟨(zeroOrder_solution k c₀ _).congr h, by simp [h 0 (left_mem_Icc.mpr hT)]⟩

/-- **Derivation (half-life of a zero-order reaction).** A runs down by the zero-order rate law
with $k > 0$ from the start $c_0$ until it is used up. That takes the time $c_0/k$, and half of A
is gone at half of this time, $c_0/(2k)$. So the half-life is longer for a larger start. The
constant $k$ belongs to the change of A: when the equation of the reaction has 2 A, $k$ is two
times the rate constant of the reaction. -/
@[book "der:fas-zero-order"]
theorem zeroOrder_half_life (hk : 0 < k) (hc : 0 ≤ c₀) (h : OrderLaw k 0 (Icc 0 (c₀ / k)) A)
    (h0 : A 0 = c₀) : A (c₀ / (2 * k)) = c₀ / 2 ∧ A (c₀ / k) = 0 := by
  have hT : 0 ≤ c₀ / k := by positivity
  have hA := (zeroOrder_iff hT).mp ⟨h, h0⟩
  have hle : c₀ / (2 * k) ≤ c₀ / k :=
    div_le_div_of_nonneg_left hc hk (by linarith)
  constructor
  · rw [hA _ ⟨by positivity, hle⟩]
    field_simp
    ring
  · rw [hA _ (right_mem_Icc.mpr hT)]
    field_simp
    ring

/-! ### What the clock measures -/

/-- **Model (the two steps of the vitamin C clock).** The model of Kerr, Thomson and Smith (2019).
The function `b` is the concentration of iodine and `c` that of vitamin C. In the slow step,
hydrogen peroxide in great excess makes iodine from iodide at the rate $k_0 a^2$. In the fast step,
vitamin C turns iodine back into iodide at the rate $k_1 b c$. Iodine atoms are only in iodine and
in iodide, so the concentration of iodide is $a = m_0 - 2b$, where $m_0$ counts all iodine
atoms. The constant $k_0$ belongs to the iodine $\mathrm{I_2}$ that the slow step makes. Iodide
falls two times as fast in this step, so a constant for the change of iodide is $2k_0$. The constant
$k_1$ belongs to iodine and to vitamin C, because the fast step uses one of each. The great excess
of peroxide is inside $k_0$. -/
@[book "mod:fas-clock"]
structure Clock (k₀ k₁ m₀ b₀ c₀ : ℝ) (b c : ℝ → ℝ) : Prop where
  /-- The slow step makes iodine and the fast step uses it. -/
  iodine : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt b (k₀ * (m₀ - 2 * b t) ^ 2 - k₁ * b t * c t) (Ici 0) t
  /-- The fast step uses vitamin C. -/
  vitaminC : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c (-(k₁ * b t * c t)) (Ici 0) t
  /-- The concentration of iodine at the start. -/
  iodine_start : b 0 = b₀
  /-- The concentration of vitamin C at the start. -/
  vitaminC_start : c 0 = c₀

/-- A function on the times from `0` to `T` whose rate is not negative does not end below its
start. -/
theorem le_of_rate_nonneg {f f' : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (h : ∀ t ∈ Icc 0 T, 0 ≤ f' t) :
    f 0 ≤ f T := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht => ((hf t ht).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono (interior_subset.trans Icc_subset_Ici_self))
    (fun t ht => h t (interior_subset ht)) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

/-- **Derivation (the time of the clock).** Take the switch as the time $t_s$ when the iodine has
caught up with the vitamin C, $b = c$. Until then the concentration of iodine lies between $0$ and
a bound $\beta$ with $2\beta < m_0$. Then
$\frac{c_0 - b_0}{k_0 m_0^2} \le t_s \le \frac{c_0 - b_0}{k_0 (m_0 - 2\beta)^2}$.
So the published formula $t_s = (c_0 - b_0)/(k_0 m_0^2)$ is never too late, and it is close when
the iodine stays scarce. The constant $k_0$ belongs to the iodine $\mathrm{I_2}$ that the slow step
makes and not to the change of iodide, which is two times as fast. The rate constant $k_1$ of the
fast step is not in the result. -/
@[book "der:fas-switching-time"]
theorem clock_switch_bounds {k₀ k₁ m₀ b₀ c₀ β ts : ℝ} {b c : ℝ → ℝ}
    (h : Clock k₀ k₁ m₀ b₀ c₀ b c) (hk : 0 < k₀) (hβ : 2 * β < m₀) (hts : 0 ≤ ts)
    (hb : ∀ t ∈ Icc 0 ts, 0 ≤ b t ∧ b t ≤ β) (hs : b ts = c ts) :
    (c₀ - b₀) / (k₀ * m₀ ^ 2) ≤ ts ∧ ts ≤ (c₀ - b₀) / (k₀ * (m₀ - 2 * β) ^ 2) := by
  have h0 := hb 0 (left_mem_Icc.mpr hts)
  have hm : 0 < m₀ := by linarith
  have hd : 0 < m₀ - 2 * β := by linarith
  -- the difference `c - b` falls at the rate `k₀ a²` of the slow step, plus a line of slope `r`
  have key : ∀ r, ∀ t ∈ Icc 0 ts, HasDerivWithinAt (fun t => c t - b t + r * t)
      (r - k₀ * (m₀ - 2 * b t) ^ 2) (Ici 0) t := fun r t ht =>
    (((h.vitaminC t ht.1).sub (h.iodine t ht.1)).add
      ((hasDerivWithinAt_id t _).const_mul r)).congr_deriv (by ring)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have := le_of_rate_nonneg hts (key (k₀ * m₀ ^ 2)) fun t ht => by
      obtain ⟨h1, h2⟩ := hb t ht
      have : (m₀ - 2 * b t) ^ 2 ≤ m₀ ^ 2 := by nlinarith
      nlinarith
    simp only [h.iodine_start, h.vitaminC_start, hs] at this
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have := le_of_rate_nonneg hts (f := fun t => -(c t - b t + k₀ * (m₀ - 2 * β) ^ 2 * t))
      (fun t ht => (key _ t ht).neg) fun t ht => by
        obtain ⟨h1, h2⟩ := hb t ht
        have : (m₀ - 2 * β) ^ 2 ≤ (m₀ - 2 * b t) ^ 2 := by nlinarith
        nlinarith
    simp only [h.iodine_start, h.vitaminC_start, hs] at this
    linarith

/-! ### Why warm is faster -/

/-- **Derivation (the part of the meetings with enough energy).** Take the model in which the energy
$E \ge 0$ of a meeting along the line of centres has the density $\frac{1}{RT}e^{-E/(RT)}$. Then the
part of the meetings with more energy than $E_a$ is $e^{-E_a/(RT)}$. That molecules have this
density is the assumption of the model. Lean checks the integral. -/
@[book "der:fas-fraction-above"]
theorem fraction_above {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (Ea : ℝ) :
    ∫ E in Ioi Ea, 1 / (R * T) * exp (-E / (R * T)) = exp (-Ea / (R * T)) := by
  have e : ∀ E, -E / (R * T) = -(1 / (R * T)) * E := fun E => by ring
  have ha : -(1 / (R * T)) < 0 := by
    rw [neg_lt_zero]
    positivity
  simp only [e]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi ha]
  field_simp

/-- **Law (Arrhenius).** The rate constant $k$ depends on the absolute temperature $T$ as
$k = A\,e^{-E_a/(RT)}$, with the activation energy $E_a$, the gas constant $R$ and the
pre-exponential factor $A$. This is a law of experiments, and here it is an assumption with a
name. The constant $k$ can be the one of the reaction or the one of the change of a substance. A
factor of two between them goes into $A$ and does not change $E_a$. -/
def ArrheniusLaw (A Ea R : ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ T, 0 < T → k T = A * exp (-Ea / (R * T))

/-- **Derivation (warm is faster).** With a positive activation energy, a higher temperature gives a
larger rate constant. -/
@[book "der:fas-arrhenius-line"]
theorem arrhenius_strictMonoOn {A Ea R : ℝ} {k : ℝ → ℝ} (hA : 0 < A) (hE : 0 < Ea) (hR : 0 < R)
    (h : ArrheniusLaw A Ea R k) : StrictMonoOn k (Ioi 0) := by
  intro T₁ h₁ T₂ h₂ hlt
  have h₁' : 0 < T₁ := h₁
  have h₂' : 0 < T₂ := h₂
  rw [h T₁ h₁, h T₂ h₂]
  refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) hA
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hE (by positivity) (mul_lt_mul_of_pos_left hlt hR)

/-- **Derivation (the Arrhenius line).** The rate constant $k$ is positive at each temperature.
Then $k = A\,e^{-E_a/(RT)}$ for some $A > 0$ when, and only when, $\ln k = b - (E_a/R)(1/T)$ for
some $b$: the graph of $\ln k$ against $1/T$ is a straight line with the slope $-E_a/R$. If each $k$
is two times as large, the line moves up by $\ln 2$ and its slope stays the same. -/
@[book "der:fas-arrhenius-line"]
theorem arrhenius_iff_line {Ea R : ℝ} {k : ℝ → ℝ} (hk : ∀ T, 0 < T → 0 < k T) :
    (∃ A, 0 < A ∧ ArrheniusLaw A Ea R k) ↔
      ∃ b, ∀ T, 0 < T → log (k T) = b - Ea / R * (1 / T) := by
  have e : ∀ T, -Ea / (R * T) = -(Ea / R * (1 / T)) := fun T => by
    rw [neg_div, div_mul_div_comm, mul_one]
  constructor
  · rintro ⟨A, hA, h⟩
    refine ⟨log A, fun T hT => ?_⟩
    rw [h T hT, log_mul hA.ne' (exp_ne_zero _), log_exp, e, sub_eq_add_neg]
  · rintro ⟨b, h⟩
    refine ⟨exp b, exp_pos b, fun T hT => ?_⟩
    rw [e, ← exp_add, ← sub_eq_add_neg, ← h T hT, exp_log (hk T hT)]

/-- **Derivation (two temperatures).** The rate constant follows the Arrhenius law with $A > 0$. For
two temperatures $T_1$ and $T_2$,
$\ln\frac{k(T_2)}{k(T_1)} = \frac{E_a}{R}\left(\frac{1}{T_1} - \frac{1}{T_2}\right)$. The factor
$A$ is not in the result. Take both constants in the same way: both of the reaction, or both of the
change of the same substance. -/
@[book "der:fas-arrhenius-two-point"]
theorem arrhenius_two_temperatures {A Ea R : ℝ} {k : ℝ → ℝ} (hA : 0 < A)
    (h : ArrheniusLaw A Ea R k) {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    log (k T₂ / k T₁) = Ea / R * (1 / T₁ - 1 / T₂) := by
  rw [h T₁ h₁, h T₂ h₂, mul_div_mul_left _ _ hA.ne', ← exp_sub, log_exp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Derivation (an activation energy from two rate constants).** Measure the rate constant at two
different temperatures. If it follows the Arrhenius law, the two values give the activation energy:
$E_a = R\,\ln\frac{k(T_2)}{k(T_1)} \Big/ \left(\frac{1}{T_1} - \frac{1}{T_2}\right)$. Take both
constants in the same way: both of the reaction, or both of the change of the same substance. -/
@[book "der:fas-arrhenius-two-point"]
theorem activationEnergy_eq {A Ea R : ℝ} {k : ℝ → ℝ} (hA : 0 < A) (hR : 0 < R)
    (h : ArrheniusLaw A Ea R k) {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hne : T₁ ≠ T₂) :
    Ea = R * log (k T₂ / k T₁) / (1 / T₁ - 1 / T₂) := by
  have hd : 1 / T₁ - 1 / T₂ ≠ 0 := by
    rw [sub_ne_zero, ne_eq, one_div, one_div, inv_inj]
    exact hne
  rw [arrhenius_two_temperatures hA h h₁ h₂, eq_div_iff hd, ← mul_assoc, mul_div_cancel₀ _ hR.ne']

/-! ### What a mechanism is -/

/-- **Model (two steps in a row).** A turns into B with the rate constant $k_1$, and B turns into C
with the rate constant $k_2$. Each step is first order. At the start there is only A, with the
concentration $c_0$. One A gives one B and one B gives one C, so $k_1$ belongs to A and to B, and
$k_2$ belongs to B and to C. -/
@[book "mod:fas-two-steps"]
structure TwoSteps (k₁ k₂ c₀ : ℝ) (A B C : ℝ → ℝ) : Prop where
  /-- The first step uses A. -/
  rateA : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt A (-(k₁ * A t)) (Ici 0) t
  /-- The first step makes B and the second step uses it. -/
  rateB : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt B (k₁ * A t - k₂ * B t) (Ici 0) t
  /-- The second step makes C. -/
  rateC : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt C (k₂ * B t) (Ici 0) t
  /-- The concentration of A at the start. -/
  startA : A 0 = c₀
  /-- There is no B at the start. -/
  startB : B 0 = 0
  /-- There is no C at the start. -/
  startC : C 0 = 0

/-- **Derivation (the slow step sets the pace).** A turns into B and B into C, with
$k_1 \ge 0$, $k_2 > 0$ and $c_0 \ge 0$. The concentration of B is never above
$(k_1/k_2)\,c_0$. So the product C is behind the curve $c_0(1 - e^{-k_1 t})$ of the first step alone
by at most $(k_1/k_2)\,c_0$. When the second step is much faster than the first, $k_1/k_2$ is
small, and the first step alone gives the rate. -/
@[book "der:fas-slow-step"]
theorem twoSteps_slow_step {k₁ k₂ c₀ : ℝ} {A B C : ℝ → ℝ} (h : TwoSteps k₁ k₂ c₀ A B C)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 < k₂) (hc : 0 ≤ c₀) (t : ℝ) (ht : 0 ≤ t) :
    (0 ≤ B t ∧ B t ≤ k₁ / k₂ * c₀) ∧
      (c₀ * (1 - exp (-k₁ * t)) - k₁ / k₂ * c₀ ≤ C t ∧ C t ≤ c₀ * (1 - exp (-k₁ * t))) := by
  have hA : ∀ x, 0 ≤ x → A x = c₀ * exp (-k₁ * x) :=
    firstOrder_iff.mp ⟨fun x hx => by simpa using h.rateA x hx, h.startA⟩
  -- nothing is lost: `A + B + C` keeps its start
  have hsum : A t + B t + C t = c₀ := by
    have hd : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun x => A x + B x + C x) 0 (Ici 0) x :=
      fun x hx => (((h.rateA x hx.1).add (h.rateB x hx.1)).add (h.rateC x hx.1)).congr_deriv
        (by ring)
    have h1 := le_of_rate_nonneg ht hd fun _ _ => le_rfl
    have h2 := le_of_rate_nonneg ht (f := fun x => -(A x + B x + C x))
      (fun x hx => (hd x hx).neg) fun _ _ => by simp
    simp only [h.startA, h.startB, h.startC] at h1 h2
    linarith
  -- the rate of `(B - m) exp (k₂ t)` has the sign of `k₁ A - k₂ m`
  have hE : ∀ m, ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun x => (B x - m) * exp (k₂ * x))
      ((k₁ * A x - k₂ * m) * exp (k₂ * x)) (Ici 0) x := fun m x hx =>
    (((h.rateB x hx.1).sub_const m).mul
      (((hasDerivWithinAt_id x _).const_mul k₂).exp)).congr_deriv (by simp only [id]; ring)
  have hB0 : 0 ≤ B t := by
    have := le_of_rate_nonneg ht (hE 0) fun x hx => by
      rw [hA x hx.1]
      have : 0 ≤ k₁ * (c₀ * exp (-k₁ * x)) := by positivity
      exact mul_nonneg (by linarith) (exp_pos _).le
    simp only [h.startB, sub_zero, zero_mul] at this
    exact nonneg_of_mul_nonneg_left this (exp_pos _)
  have hB1 : B t ≤ k₁ / k₂ * c₀ := by
    have hm : k₂ * (k₁ / k₂ * c₀) = k₁ * c₀ := by field_simp
    have := le_of_rate_nonneg ht (f := fun x => -((B x - k₁ / k₂ * c₀) * exp (k₂ * x)))
        (fun x hx => (hE (k₁ / k₂ * c₀) x hx).neg) fun x hx => by
      have h1 : exp (-k₁ * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hx.1])
      have h2 : k₁ * A x ≤ k₁ * c₀ := by
        rw [hA x hx.1]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc h1) hk₁
      rw [hm, ← neg_mul]
      exact mul_nonneg (by linarith) (exp_pos _).le
    simp only [h.startB, mul_zero, exp_zero, mul_one, zero_sub, neg_neg] at this
    have h3 : 0 ≤ k₁ / k₂ * c₀ := by positivity
    by_contra hlt
    have h4 : 0 < (B t - k₁ / k₂ * c₀) * exp (k₂ * t) :=
      mul_pos (by linarith) (exp_pos _)
    linarith
  rw [hA t ht] at hsum
  refine ⟨⟨hB0, hB1⟩, ?_, ?_⟩ <;> linarith

/-- **Derivation (a fast equilibrium before a slow step).** Two A join to an intermediate I and it
falls apart again, $2\,\mathrm{A} \rightleftharpoons \mathrm{I}$, with the rate constants $k_f$ and
$k_r$. Then I meets B and gives the product, with the rate constant $k_2$. The constants $k_f$ and
$k_r$ belong to the change of I. In this step and its reverse, A changes two times as fast as I, so
a constant for the change of A is $2k_f$. The constant $k_2$ belongs to I, to B and to the product,
one of each. The intermediate is made as fast as it is used: $k_f a^2 = k_r i + k_2 i b$. If the
product step takes at most the part $\varepsilon$ of what falls apart, $k_2 b \le \varepsilon k_r$,
then the rate $v = k_2 i b$ of the product is $k_2 K a^2 b$ with $K = k_f/k_r$, or below it by a
factor of at most $1 + \varepsilon$. So the rate law is second order in A and first order in B,
although no step joins three particles. -/
@[book "der:fas-fast-equilibrium"]
theorem fast_equilibrium_bounds {kf kr k₂ a b i ε : ℝ} (hkf : 0 ≤ kf) (hkr : 0 < kr)
    (hk₂ : 0 ≤ k₂) (hb : 0 ≤ b) (hbal : kf * a ^ 2 = kr * i + k₂ * i * b)
    (hfast : k₂ * b ≤ ε * kr) :
    k₂ * (kf / kr) * a ^ 2 * b / (1 + ε) ≤ k₂ * i * b ∧
      k₂ * i * b ≤ k₂ * (kf / kr) * a ^ 2 * b := by
  have hkb : 0 ≤ k₂ * b := mul_nonneg hk₂ hb
  have hε : 0 ≤ ε := by
    by_contra hneg
    nlinarith
  have hi : 0 ≤ i := by
    have h1 : 0 ≤ i * (kr + k₂ * b) := by
      have : 0 ≤ kf * a ^ 2 := by positivity
      linarith
    exact nonneg_of_mul_nonneg_left h1 (by linarith)
  -- `K a² = i (1 + k₂ b / kr)`
  have hK : k₂ * (kf / kr) * a ^ 2 * b = k₂ * i * b * (1 + k₂ * b / kr) := by
    field_simp
    linear_combination (k₂ * b) * hbal
  have hv : 0 ≤ k₂ * i * b := by positivity
  have hr : k₂ * b / kr ≤ ε := by rwa [div_le_iff₀ hkr]
  have hr0 : 0 ≤ k₂ * b / kr := by positivity
  rw [hK]
  constructor
  · rw [div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hv
  · exact le_mul_of_one_le_right hv (by linarith)

end Chemistry3.P2
