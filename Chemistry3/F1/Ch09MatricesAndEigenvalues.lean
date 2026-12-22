/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Chemistry3.F1.Ch07RateEquations

/-!
# F1 Chapter 9: Matrices and Eigenvalues

This module states and proves the Lean boxes of Chapter 9 of the volume F1.

* Two equations have an answer that is not zero when, and only when, the determinant is zero.
* Two coupled pendulums: the sum and the difference are two steady swings, and from them the motion
  of the two pendulums after one of them was pulled out.
* A chain of three atoms with two equal springs: the two stretches and their frequencies.
* The chain A → B → C: its three directions, and the curve of C.
* Two levels with a coupling: where they go, and that a coupling pushes them apart.
* Two eigenvectors of a symmetric matrix with different eigenvalues stand at a right angle.

The rules of motion, the rate equations and the matrix of the two orbitals go in as assumptions.
Lean checks what follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Real

/-! ### The determinant -/

/-- **Derivation (when two equations have an answer that is not zero).** The matrix has the rows
$(a, b)$ and $(c, d)$. An arrow $(x, y)$ that is not zero and that the matrix only multiplies by
$\lambda$ (here `l`) exists when, and only when, $(a - \lambda)(d - \lambda) - bc = 0$. -/
@[book "der:eig-determinant"]
theorem exists_eigenvector_iff {a b c d l : ℝ} :
    (∃ x y : ℝ, ¬(x = 0 ∧ y = 0) ∧ a * x + b * y = l * x ∧ c * x + d * y = l * y) ↔
      (a - l) * (d - l) - b * c = 0 := by
  constructor
  · rintro ⟨x, y, hne, h1, h2⟩
    by_contra hD
    have hx : ((a - l) * (d - l) - b * c) * x = 0 := by
      linear_combination (d - l) * h1 - b * h2
    have hy : ((a - l) * (d - l) - b * c) * y = 0 := by
      linear_combination (a - l) * h2 - c * h1
    exact hne ⟨(mul_eq_zero.mp hx).resolve_left hD, (mul_eq_zero.mp hy).resolve_left hD⟩
  · intro h
    by_cases h1 : b = 0 ∧ l - a = 0
    · by_cases h2 : l - d = 0 ∧ c = 0
      · refine ⟨1, 0, by simp, ?_, ?_⟩
        · linear_combination -h1.2
        · linear_combination h2.2
      · exact ⟨l - d, c, h2, by linear_combination -h, by ring⟩
    · exact ⟨b, l - a, h1, by ring, by linear_combination -h⟩

/-! ### Steady swings -/

/-- A steady swing: the slope of the place `x` is the velocity `v`, and the slope of the velocity is
`-W x`. The number `W` is the square of the frequency. -/
structure SteadySwing (W : ℝ) (x v : ℝ → ℝ) : Prop where
  /-- The slope of the place is the velocity. -/
  velocity : ∀ t, HasDerivAt x (v t) t
  /-- The pull back is proportional to the distance from the place of rest. -/
  pull : ∀ t, HasDerivAt v (-(W * x t)) t

/-- The slope of `cos (w t)`. -/
theorem hasDerivAt_cos_mul (w t : ℝ) :
    HasDerivAt (fun s => cos (w * s)) (-(w * sin (w * t))) t :=
  ((hasDerivAt_id t).const_mul w).cos.congr_deriv (by simp only [id]; ring)

/-- The slope of `sin (w t)`. -/
theorem hasDerivAt_sin_mul (w t : ℝ) :
    HasDerivAt (fun s => sin (w * s)) (w * cos (w * t)) t :=
  ((hasDerivAt_id t).const_mul w).sin.congr_deriv (by simp only [id]; ring)

/-- A function with the slope zero everywhere has one value. -/
theorem eq_of_slope_zero {q : ℝ → ℝ} (h : ∀ t, HasDerivAt q 0 t) (t : ℝ) : q t = q 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- The place and the velocity at the start fix a steady swing for all times. -/
theorem SteadySwing.curve {w : ℝ} {x v : ℝ → ℝ} (hw : w ≠ 0) (h : SteadySwing (w ^ 2) x v)
    (t : ℝ) : x t = x 0 * cos (w * t) + v 0 / w * sin (w * t) := by
  have hp : ∀ s, HasDerivAt (fun s => w * (x s * cos (w * s)) - v s * sin (w * s)) 0 s :=
    fun s => ((((h.velocity s).mul (hasDerivAt_cos_mul w s)).const_mul w).sub
      ((h.pull s).mul (hasDerivAt_sin_mul w s))).congr_deriv (by ring)
  have hq : ∀ s, HasDerivAt (fun s => w * (x s * sin (w * s)) + v s * cos (w * s)) 0 s :=
    fun s => ((((h.velocity s).mul (hasDerivAt_sin_mul w s)).const_mul w).add
      ((h.pull s).mul (hasDerivAt_cos_mul w s))).congr_deriv (by ring)
  have h1 := eq_of_slope_zero hp t
  have h2 := eq_of_slope_zero hq t
  simp only [mul_zero, cos_zero, sin_zero, mul_one, sub_zero, zero_add] at h1 h2
  have h3 := sin_sq_add_cos_sq (w * t)
  have h4 : w * x t = w * (x 0 * cos (w * t)) + v 0 * sin (w * t) := by
    linear_combination cos (w * t) * h1 + sin (w * t) * h2 - w * x t * h3
  field_simp
  linear_combination h4

/-! ### Two pendulums -/

/-- Two equal pendulums on one slack string. Each is pulled back to its own place of rest with
`W = ω₀²`, and the string pulls the two together with the strength `κ`. -/
structure TwoPendulums (W κ : ℝ) (x₁ v₁ x₂ v₂ : ℝ → ℝ) : Prop where
  /-- The slope of the first place is the first velocity. -/
  velocity₁ : ∀ t, HasDerivAt x₁ (v₁ t) t
  /-- The slope of the second place is the second velocity. -/
  velocity₂ : ∀ t, HasDerivAt x₂ (v₂ t) t
  /-- The pull on the first pendulum. -/
  pull₁ : ∀ t, HasDerivAt v₁ (-(W * x₁ t) - κ * (x₁ t - x₂ t)) t
  /-- The pull on the second pendulum. -/
  pull₂ : ∀ t, HasDerivAt v₂ (-(W * x₂ t) - κ * (x₂ t - x₁ t)) t

/-- **Derivation (the sum and the difference do not mix).** The sum of the two places is a steady
swing with $\omega^2 = \omega_0^2$. The difference is a steady swing with
$\omega^2 = \omega_0^2 + 2\kappa$. -/
@[book "der:eig-pendulums"]
theorem TwoPendulums.sum_and_difference {W κ : ℝ} {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (h : TwoPendulums W κ x₁ v₁ x₂ v₂) :
    SteadySwing W (fun t => x₁ t + x₂ t) (fun t => v₁ t + v₂ t) ∧
      SteadySwing (W + 2 * κ) (fun t => x₁ t - x₂ t) (fun t => v₁ t - v₂ t) where
  left := ⟨fun t => (h.velocity₁ t).add (h.velocity₂ t),
    fun t => ((h.pull₁ t).add (h.pull₂ t)).congr_deriv (by ring)⟩
  right := ⟨fun t => (h.velocity₁ t).sub (h.velocity₂ t),
    fun t => ((h.pull₁ t).sub (h.pull₂ t)).congr_deriv (by ring)⟩

/-- **Derivation (the swing that wanders).** The first pendulum is pulled out by $a$, the second one
hangs in its place, and both are at rest. Then the places at each time are
$\tfrac{a}{2}(\cos\omega_s t + \cos\omega_a t)$ and $\tfrac{a}{2}(\cos\omega_s t - \cos\omega_a t)$,
with the frequencies $\omega_s$ of the sum and $\omega_a$ of the difference. When the two swings are
half a swing apart, the first pendulum has nothing and the second one has all. -/
@[book "der:eig-pendulums"]
theorem TwoPendulums.wander {ωs ωa κ a : ℝ} {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (h : TwoPendulums (ωs ^ 2) κ x₁ v₁ x₂ v₂) (hs : ωs ≠ 0) (ha : ωa ≠ 0)
    (hκ : ωa ^ 2 = ωs ^ 2 + 2 * κ) (hx₁ : x₁ 0 = a) (hx₂ : x₂ 0 = 0) (hv₁ : v₁ 0 = 0)
    (hv₂ : v₂ 0 = 0) (t : ℝ) :
    x₁ t = a / 2 * (cos (ωs * t) + cos (ωa * t)) ∧
      x₂ t = a / 2 * (cos (ωs * t) - cos (ωa * t)) := by
  obtain ⟨hsum, hdiff⟩ := h.sum_and_difference
  rw [← hκ] at hdiff
  have h1 := hsum.curve hs t
  have h2 := hdiff.curve ha t
  simp only [hx₁, hx₂, hv₁, hv₂, add_zero, sub_zero, zero_div, zero_mul] at h1 h2
  constructor
  · linear_combination (h1 + h2) / 2
  · linear_combination (h1 - h2) / 2

/-! ### Three atoms on a line -/

/-- Three atoms on a line, O, C and O, with two equal springs of the stiffness `k`. The functions
`x₁`, `x₂`, `x₃` are the distances of the atoms from their places of rest, counted to the right. The
first spring is longer than normal by `x₂ - x₁`, and the second one by `x₃ - x₂`. -/
structure ThreeAtoms (k mO mC : ℝ) (x₁ v₁ x₂ v₂ x₃ v₃ : ℝ → ℝ) : Prop where
  /-- The slope of the first place is the first velocity. -/
  velocity₁ : ∀ t, HasDerivAt x₁ (v₁ t) t
  /-- The slope of the second place is the second velocity. -/
  velocity₂ : ∀ t, HasDerivAt x₂ (v₂ t) t
  /-- The slope of the third place is the third velocity. -/
  velocity₃ : ∀ t, HasDerivAt x₃ (v₃ t) t
  /-- The left oxygen feels the first spring only. -/
  force₁ : ∀ t, HasDerivAt v₁ (k * (x₂ t - x₁ t) / mO) t
  /-- The carbon feels both springs. -/
  force₂ : ∀ t, HasDerivAt v₂ ((k * (x₃ t - x₂ t) - k * (x₂ t - x₁ t)) / mC) t
  /-- The right oxygen feels the second spring only. -/
  force₃ : ∀ t, HasDerivAt v₃ (-(k * (x₃ t - x₂ t)) / mO) t

/-- **Derivation (the two stretches of a chain of three atoms).** Let $s_1$ and $s_2$ say how much
longer than normal the two bonds are. Their sum is a steady swing with $\omega^2 = k/m_O$, the
symmetric stretch. Their difference is a steady swing with $\omega^2 = k(1/m_O + 2/m_C)$, the
antisymmetric stretch. -/
@[book "der:eig-co2"]
theorem ThreeAtoms.stretches {k mO mC : ℝ} {x₁ v₁ x₂ v₂ x₃ v₃ : ℝ → ℝ}
    (h : ThreeAtoms k mO mC x₁ v₁ x₂ v₂ x₃ v₃) :
    SteadySwing (k / mO) (fun t => (x₂ t - x₁ t) + (x₃ t - x₂ t))
        (fun t => (v₂ t - v₁ t) + (v₃ t - v₂ t)) ∧
      SteadySwing (k * (1 / mO + 2 / mC)) (fun t => (x₂ t - x₁ t) - (x₃ t - x₂ t))
        (fun t => (v₂ t - v₁ t) - (v₃ t - v₂ t)) where
  left :=
    ⟨fun t => ((h.velocity₂ t).sub (h.velocity₁ t)).add ((h.velocity₃ t).sub (h.velocity₂ t)),
      fun t => (((h.force₂ t).sub (h.force₁ t)).add
        ((h.force₃ t).sub (h.force₂ t))).congr_deriv (by ring)⟩
  right :=
    ⟨fun t => ((h.velocity₂ t).sub (h.velocity₁ t)).sub ((h.velocity₃ t).sub (h.velocity₂ t)),
      fun t => (((h.force₂ t).sub (h.force₁ t)).sub
        ((h.force₃ t).sub (h.force₂ t))).congr_deriv (by ring)⟩

/-! ### The chain A → B → C -/

/-- **Derivation (the directions of the chain).** The matrix of the chain sends $(x, y, z)$ to
$(-k_1 x,\ k_1 x - k_2 y,\ k_2 y)$. When it only multiplies an arrow that is not zero by a number,
this number is $0$, $-k_2$ or $-k_1$. For $k_1 \ne k_2$ the arrows $(0, 0, 1)$, $(0, 1, -1)$ and
$(1, -k_1/(k_1 - k_2), k_2/(k_1 - k_2))$ belong to the three. -/
@[book "der:eig-chain"]
theorem chain_directions {k₁ k₂ : ℝ} (hk : k₁ ≠ k₂) :
    (∀ l x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) → -k₁ * x = l * x → k₁ * x - k₂ * y = l * y →
        k₂ * y = l * z → l = 0 ∨ l = -k₂ ∨ l = -k₁) ∧
      (k₁ * 0 - k₂ * 1 = -k₂ * 1 ∧ k₂ * 1 = -k₂ * -1) ∧
      (k₁ * 1 - k₂ * (-(k₁ / (k₁ - k₂))) = -k₁ * (-(k₁ / (k₁ - k₂))) ∧
        k₂ * (-(k₁ / (k₁ - k₂))) = -k₁ * (k₂ / (k₁ - k₂))) := by
  have hk' : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk
  refine ⟨fun l x y z hne h1 h2 h3 => ?_, ⟨by ring, by ring⟩, ?_, by ring⟩
  · by_contra hall
    obtain ⟨hl0, hall'⟩ := not_or.mp hall
    obtain ⟨hl2, hl1⟩ := not_or.mp hall'
    have hx : x = 0 := by
      have h : (l + k₁) * x = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h).resolve_left fun h' => hl1 (by linarith)
    have hy : y = 0 := by
      have h : (l + k₂) * y = 0 := by linear_combination -h2 + k₁ * hx
      exact (mul_eq_zero.mp h).resolve_left fun h' => hl2 (by linarith)
    have hz : z = 0 := by
      have h : l * z = 0 := by linear_combination -h3 + k₂ * hy
      exact (mul_eq_zero.mp h).resolve_left hl0
    exact hne ⟨hx, hy, hz⟩
  · linear_combination -(div_mul_cancel₀ k₁ hk')

/-- **Derivation (the chain without an integral).** A flask starts with A only. Each step is of the
first order, the constants are different, and what B loses in the second step C gains. Then the
three curves are the sum of the three arrows of the matrix, each with its own factor: $e^{-k_1 t}$,
$e^{-k_2 t}$ and 1. The last line is the curve of C. -/
@[book "der:eig-chain"]
theorem TwoInARow.three_parts {k₁ k₂ t : ℝ} {A B C : ℝ → ℝ} (h : TwoInARow k₁ k₂ A B)
    (hk : k₁ ≠ k₂) (slope_C : ∀ s, 0 ≤ s → HasDerivWithinAt C (k₂ * B s) (Set.Ici 0) s)
    (start_C : C 0 = 0) (ht : 0 ≤ t) :
    A t = A 0 * exp (-k₁ * t) ∧
      B t = A 0 * (k₁ / (k₁ - k₂)) * (exp (-k₂ * t) - exp (-k₁ * t)) ∧
      C t = A 0 * (1 - k₁ / (k₁ - k₂) * exp (-k₂ * t) + k₂ / (k₁ - k₂) * exp (-k₁ * t)) := by
  have hA : A t = A 0 * exp (-k₁ * t) := firstOrder_iff.mp ⟨h.first, rfl⟩ t ht
  have hB : B t = A 0 * (k₁ / (k₁ - k₂)) * (exp (-k₂ * t) - exp (-k₁ * t)) := by
    rw [h.curve hk ht, ← neg_sub k₁ k₂, div_neg]
    ring
  have total : A t + B t + C t = A 0 + B 0 + C 0 :=
    eq_start_of_slope_zero (q := fun s => A s + B s + C s)
      (fun s hs => (((h.first s hs).add (h.slope_B s hs)).add (slope_C s hs)).congr_deriv
        (by ring)) ht
  have hKL : k₁ / (k₁ - k₂) - k₂ / (k₁ - k₂) = 1 := by
    rw [← sub_div, div_self (sub_ne_zero.mpr hk)]
  refine ⟨hA, hB, ?_⟩
  rw [h.start_B, start_C] at total
  linear_combination total - hA - hB + A 0 * exp (-k₁ * t) * hKL

/-! ### Two levels with a coupling -/

/-- **Derivation (where the two levels go).** The matrix has the levels $E_1$ and $E_2$ on the
diagonal and the coupling $\beta$ beside it. Its eigenvalues are
$\tfrac12(E_1 + E_2) \pm \sqrt{(\tfrac12(E_1 - E_2))^2 + \beta^2}$ and no others. -/
@[book "der:eig-levels"]
theorem levels_iff {E₁ E₂ β E : ℝ} :
    (E₁ - E) * (E₂ - E) - β ^ 2 = 0 ↔
      E = (E₁ + E₂) / 2 + √(((E₁ - E₂) / 2) ^ 2 + β ^ 2) ∨
        E = (E₁ + E₂) / 2 - √(((E₁ - E₂) / 2) ^ 2 + β ^ 2) := by
  have hr := Real.sq_sqrt (show 0 ≤ ((E₁ - E₂) / 2) ^ 2 + β ^ 2 by positivity)
  constructor
  · intro h
    have hp : (E - ((E₁ + E₂) / 2 + √(((E₁ - E₂) / 2) ^ 2 + β ^ 2))) *
        (E - ((E₁ + E₂) / 2 - √(((E₁ - E₂) / 2) ^ 2 + β ^ 2))) = 0 := by
      linear_combination h - hr
    rcases mul_eq_zero.mp hp with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (h | h)
    · rw [h]
      linear_combination hr
    · rw [h]
      linear_combination hr

/-- **Derivation (a coupling pushes two levels apart).** When the coupling is not zero, the lower
new level lies below both old ones, and the higher new level lies above both. -/
@[book "der:eig-levels"]
theorem levels_apart {E₁ E₂ β : ℝ} (hβ : β ≠ 0) :
    (E₁ + E₂) / 2 - √(((E₁ - E₂) / 2) ^ 2 + β ^ 2) < min E₁ E₂ ∧
      max E₁ E₂ < (E₁ + E₂) / 2 + √(((E₁ - E₂) / 2) ^ 2 + β ^ 2) := by
  have h : |(E₁ - E₂) / 2| < √(((E₁ - E₂) / 2) ^ 2 + β ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; exact lt_add_of_pos_right _ (by positivity))
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  exact ⟨lt_min (by linarith) (by linarith), max_lt (by linarith) (by linarith)⟩

/-! ### Symmetric matrices -/

open Matrix in
/-- **Derivation (why the corner fits).** Two eigenvectors of a symmetric matrix with different
eigenvalues have the scalar product zero, so they stand at a right angle. The matrix may have any
number of rows. -/
@[book "der:eig-orthogonal"]
theorem eigenvectors_orthogonal {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    {u v : n → ℝ} {l₁ l₂ : ℝ} (hu : M *ᵥ u = l₁ • u) (hv : M *ᵥ v = l₂ • v) (hl : l₁ ≠ l₂) :
    u ⬝ᵥ v = 0 := by
  have h : u ⬝ᵥ M *ᵥ v = M *ᵥ u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hM.eq]
  rw [hu, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have h' : (l₁ - l₂) * (u ⬝ᵥ v) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hl)

end Chemistry3.F1
