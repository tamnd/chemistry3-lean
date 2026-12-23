/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# F1 Chapter 6: Many Variables

This module states and proves the Lean boxes of Chapter 6 of the volume F1.

* The third slope from the other two, and the product of the three slopes in a ring.
* No quantity of temperature and pressure has the work as its change, not even on a small rectangle.
* The two conditions for the best line: they hold exactly at the lowest point, and there is only one
  such line when the points do not all stand at the same `x`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Filter Set Topology

/-! ### Three slopes in a ring -/

/-- The surface `p` has the slope `a` with the first input and the slope `b` with the second one.
Its change for a small step is the sum of the two parts. -/
abbrev HasSlopes (p : ℝ × ℝ → ℝ) (a b : ℝ) (x : ℝ × ℝ) : Prop :=
  HasFDerivAt p (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) x

/-- Walk over the surface: the slope of the way is the sum of slope times step. -/
theorem HasSlopes.along {p : ℝ × ℝ → ℝ} {a b x y s x' y' : ℝ} {f g : ℝ → ℝ}
    (hp : HasSlopes p a b (x, y)) (hf : HasDerivAt f x' s) (hg : HasDerivAt g y' s)
    (hx : f s = x) (hy : g s = y) :
    HasDerivAt (fun r => p (f r, g r)) (a * x' + b * y') s := by
  subst hx hy
  exact HasFDerivAt.comp_hasDerivAt s hp (hf.prodMk hg)

/-- **Derivation (the third slope from the other two).** The pressure has the slope $a$ with the
temperature and the slope $b \neq 0$ with the volume. Let $V(T)$ be the volume on a line of equal
pressure. Then its slope is $-a/b$. -/
@[book "der:var-cyclic"]
theorem third_slope {p : ℝ × ℝ → ℝ} {a b T₀ V₀ P₀ v' : ℝ} {v : ℝ → ℝ}
    (hp : HasSlopes p a b (T₀, V₀)) (hb : b ≠ 0) (hv₀ : v T₀ = V₀)
    (hline : ∀ᶠ T in 𝓝 T₀, p (T, v T) = P₀) (hv : HasDerivAt v v' T₀) : v' = -a / b := by
  have h1 := hp.along (hasDerivAt_id' T₀) hv rfl hv₀
  have h2 := h1.unique ((hasDerivAt_const T₀ P₀).congr_of_eventuallyEq hline)
  rw [eq_div_iff hb]
  linear_combination h2

/-- **Derivation (the third slope from the other two), the ring.** Let $T(V)$ be the temperature on
a line of equal pressure, and let $V(p)$ be the volume on a line of equal temperature. Then the
product of the three slopes is $-1$, and not $+1$. -/
@[book "der:var-cyclic"]
theorem three_slopes {p : ℝ × ℝ → ℝ} {a b T₀ V₀ P₀ t' v' : ℝ} {t v : ℝ → ℝ}
    (hp : HasSlopes p a b (T₀, V₀))
    (ht₀ : t V₀ = T₀) (hisobar : ∀ᶠ V in 𝓝 V₀, p (t V, V) = P₀) (ht : HasDerivAt t t' V₀)
    (hv₀ : v P₀ = V₀) (hisotherm : ∀ᶠ P in 𝓝 P₀, p (T₀, v P) = P) (hv : HasDerivAt v v' P₀) :
    a * t' * v' = -1 := by
  have h1 := (hp.along ht (hasDerivAt_id' V₀) ht₀ rfl).unique
    ((hasDerivAt_const V₀ P₀).congr_of_eventuallyEq hisobar)
  have h2 := (hp.along (hasDerivAt_const P₀ T₀) hv rfl hv₀).unique
    ((hasDerivAt_id' P₀).congr_of_eventuallyEq hisotherm)
  linear_combination v' * h1 - h2

/-! ### The work is not a change of a quantity -/

/-- **Derivation (no function can give the work).** Take any rectangle of temperatures and
pressures, as small as you like. There is no quantity $w(T, p)$ on it with the slope $nR$ in the
direction of the temperature and the slope $-nRT/p$ in the direction of the pressure. -/
@[book "der:var-work"]
theorem no_work_function {nR T₁ T₂ p₁ p₂ : ℝ} (hnR : 0 < nR) (hT : T₁ < T₂) (hp₁ : 0 < p₁)
    (hp : p₁ < p₂) :
    ¬∃ w : ℝ → ℝ → ℝ, ∀ T ∈ Ioo T₁ T₂, ∀ p ∈ Ioo p₁ p₂,
      HasDerivAt (fun s => w s p) nR T ∧ HasDerivAt (fun q => w T q) (-(nR * T / p)) p := by
  rintro ⟨w, hw⟩
  -- two temperatures and one pressure inside the rectangle
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hT
  obtain ⟨b, hab, hb₂⟩ := exists_between ha₂
  obtain ⟨q, hq₁, hq₂⟩ := exists_between hp
  have hq0 : 0 < q := hp₁.trans hq₁
  have ha : a ∈ Ioo T₁ T₂ := ⟨ha₁, ha₂⟩
  have hb : b ∈ Ioo T₁ T₂ := ⟨ha₁.trans hab, hb₂⟩
  -- warm the gas from `a` to `b`: the change is the same at every pressure
  have hstep (p : ℝ) (hpI : p ∈ Ioo p₁ p₂) : w b p - w a p = nR * (b - a) := by
    have hin (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt (fun s => w s p) nR s :=
      (hw s ⟨ha₁.trans_le hs.1, hs.2.trans_lt hb₂⟩ p hpI).1
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s => w s p) (fun _ => nR) hab
      (fun s hs => (hin s hs).continuousAt.continuousWithinAt)
      (fun s hs => hin s (Ioo_subset_Icc_self hs))
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hc
    exact hc.symm
  -- so this change has the slope zero with the pressure
  have h1 := ((hw b hb q ⟨hq₁, hq₂⟩).2.sub (hw a ha q ⟨hq₁, hq₂⟩).2).unique
    ((hasDerivAt_const q (nR * (b - a))).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hq₁ hq₂) hstep))
  -- but the two slopes differ
  have h2 : nR * (b - a) / q = 0 := by
    rw [mul_sub, sub_div]
    linear_combination -h1
  exact (div_pos (mul_pos hnR (sub_pos.mpr hab)) hq0).ne' h2

/-! ### The best line -/

/-- The sum of the squared distances of the points from the line `A + B x`. -/
noncomputable def squareSum {N : ℕ} (x y : Fin N → ℝ) (A B : ℝ) : ℝ :=
  ∑ i, (y i - A - B * x i) ^ 2

/-- The two conditions for the best line. -/
def BestLine {N : ℕ} (x y : Fin N → ℝ) (A B : ℝ) : Prop :=
  N * A + B * ∑ i, x i = ∑ i, y i ∧ A * ∑ i, x i + B * ∑ i, x i ^ 2 = ∑ i, x i * y i

/-- Move the line by `a` and `b`, and see what the sum of squares does. -/
theorem squareSum_move {N : ℕ} (x y : Fin N → ℝ) (A B a b : ℝ) :
    squareSum x y (A + a) (B + b) = squareSum x y A B -
      2 * a * (∑ i, y i - (N * A + B * ∑ i, x i)) -
      2 * b * (∑ i, x i * y i - (A * ∑ i, x i + B * ∑ i, x i ^ 2)) +
      ∑ i, (a + b * x i) ^ 2 := by
  have h1 : (N : ℝ) * A = ∑ _i : Fin N, A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  simp only [squareSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A line with one slope only touches a parabola at zero when its slope is zero. -/
theorem eq_zero_of_le_square {r s : ℝ} (hs : 0 ≤ s) (h : ∀ t : ℝ, 2 * t * r ≤ s * t ^ 2) :
    r = 0 := by
  have hs1 : 0 < s + 1 := by linarith
  have h1 := h (r / (s + 1))
  have h2 : 2 * (r / (s + 1)) * r - s * (r / (s + 1)) ^ 2 = (s + 2) * (r / (s + 1)) ^ 2 := by
    field_simp
    ring
  have h3 : (r / (s + 1)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (r / (s + 1)), mul_nonneg hs (sq_nonneg (r / (s + 1)))]
  have h4 : r / (s + 1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h3
  exact (div_eq_zero_iff.mp h4).resolve_right hs1.ne'

/-- **Derivation (the two conditions for the best line).** A line satisfies the two conditions when,
and only when, no other line has a smaller sum of squares. So the flat point of this surface is its
lowest point. -/
@[book "der:var-least-squares"]
theorem bestLine_iff {N : ℕ} (x y : Fin N → ℝ) (A B : ℝ) :
    BestLine x y A B ↔ ∀ A' B', squareSum x y A B ≤ squareSum x y A' B' := by
  constructor
  · rintro ⟨h1, h2⟩ A' B'
    have h := squareSum_move x y A B (A' - A) (B' - B)
    rw [add_sub_cancel, add_sub_cancel, h1, h2, sub_self, sub_self, mul_zero, mul_zero, sub_zero,
      sub_zero] at h
    rw [h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · intro h
    have hA : ∑ i, y i - (N * A + B * ∑ i, x i) = 0 := by
      refine eq_zero_of_le_square (s := N) (Nat.cast_nonneg N) fun t => ?_
      have h1 := h (A + t) (B + 0)
      rw [squareSum_move] at h1
      have h2 : ∑ i, (t + 0 * x i) ^ 2 = N * t ^ 2 := by
        simp only [zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [h2] at h1
      linarith
    have hB : ∑ i, x i * y i - (A * ∑ i, x i + B * ∑ i, x i ^ 2) = 0 := by
      refine eq_zero_of_le_square (s := ∑ i, x i ^ 2)
        (Finset.sum_nonneg fun i _ => sq_nonneg _) fun t => ?_
      have h1 := h (A + 0) (B + t)
      rw [squareSum_move] at h1
      have h2 : ∑ i, (0 + t * x i) ^ 2 = (∑ i, x i ^ 2) * t ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2] at h1
      linarith
    exact ⟨(sub_eq_zero.mp hA).symm, (sub_eq_zero.mp hB).symm⟩

/-- The points do not all stand at the same `x`. Then the number under the two answers is above
zero. -/
theorem spread_pos {N : ℕ} {x : Fin N → ℝ} (hx : ∃ i j, x i ≠ x j) :
    0 < N * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 := by
  obtain ⟨i, j, hij⟩ := hx
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have h1 : ∑ k, (N * x k - ∑ l, x l) ^ 2 =
      N * (N * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2) := by
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ l, x l := ⟨_, rfl⟩
    have e (k : Fin N) :
        (N * x k - S) ^ 2 = (N : ℝ) ^ 2 * x k ^ 2 - 2 * N * S * x k + S ^ 2 := by ring
    rw [← hS]
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hS,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine (mul_pos_iff_of_pos_left hN).mp (h1 ▸ ?_)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) fun h0 => hij ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h0.symm
  have h3 (k : Fin N) : N * x k = ∑ l, x l :=
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h2 k (Finset.mem_univ k)))
  exact mul_left_cancel₀ hN.ne' ((h3 i).trans (h3 j).symm)

/-- Two equations with two unknowns have one answer when the number under the answers is not
zero. -/
theorem one_answer {n S₁ S₂ Y Z : ℝ} (hD : n * S₂ - S₁ ^ 2 ≠ 0) :
    ∃! L : ℝ × ℝ, n * L.1 + L.2 * S₁ = Y ∧ L.1 * S₁ + L.2 * S₂ = Z := by
  refine ⟨((S₂ * Y - S₁ * Z) / (n * S₂ - S₁ ^ 2), (n * Z - S₁ * Y) / (n * S₂ - S₁ ^ 2)),
    ⟨?_, ?_⟩, ?_⟩
  · change n * ((S₂ * Y - S₁ * Z) / (n * S₂ - S₁ ^ 2)) +
      (n * Z - S₁ * Y) / (n * S₂ - S₁ ^ 2) * S₁ = Y
    rw [← mul_div_assoc, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    ring
  · change (S₂ * Y - S₁ * Z) / (n * S₂ - S₁ ^ 2) * S₁ +
      (n * Z - S₁ * Y) / (n * S₂ - S₁ ^ 2) * S₂ = Z
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    ring
  · rintro ⟨A, B⟩ ⟨h1, h2⟩
    change n * A + B * S₁ = Y at h1
    change A * S₁ + B * S₂ = Z at h2
    refine Prod.ext ?_ ?_
    · change A = (S₂ * Y - S₁ * Z) / (n * S₂ - S₁ ^ 2)
      rw [eq_div_iff hD]
      linear_combination S₂ * h1 - S₁ * h2
    · change B = (n * Z - S₁ * Y) / (n * S₂ - S₁ ^ 2)
      rw [eq_div_iff hD]
      linear_combination n * h2 - S₁ * h1

/-- **Derivation (the two conditions for the best line), one answer.** When the points do not all
stand at the same $x$, there is exactly one line with the smallest sum of squares. -/
@[book "der:var-least-squares"]
theorem one_best_line {N : ℕ} {x : Fin N → ℝ} (hx : ∃ i j, x i ≠ x j) (y : Fin N → ℝ) :
    ∃! L : ℝ × ℝ, ∀ A B, squareSum x y L.1 L.2 ≤ squareSum x y A B := by
  simp only [← bestLine_iff]
  exact one_answer (spread_pos hx).ne'

end Chemistry3.F1
