/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Field
import Chemistry3.Core

/-!
# F1 Chapter 8: Vectors

This module states and proves the Lean boxes of Chapter 8 of the volume F1.

* The four corners of a cube around methane, and why no four directions do better.
* Which arrows stand upright on two others, and how long the vector product is.
* The dihedral angle of a chain of four atoms, and its sign.
* The distance and the volume in a box whose axes lean.
* A stiff molecule that moves without a jump never becomes its mirror image, unless its triple
  product is zero.

An arrow is three real numbers. Its length is the length of Pythagoras, and the angle between two
arrows is the angle whose cosine is the scalar product over the two lengths. Lean takes these two
as definitions. So the text derives them, and this module does not.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open InnerProductGeometry Real RealInnerProductSpace

/-- An arrow in space: three components, with the length of Pythagoras. The components have the
numbers 0, 1 and 2 here. -/
abbrev Arrow : Type := EuclideanSpace ℝ (Fin 3)

theorem arrow_ext {a b : Arrow} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b :=
  PiLp.ext fun i => match i with
    | 0 => h0
    | 1 => h1
    | 2 => h2

/-- The scalar product is the sum of three products. -/
theorem inner_eq (a b : Arrow) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, Real.inner_apply, Real.inner_apply]

/-- The square of the length is the sum of three squares. -/
theorem length_sq (a : Arrow) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

/-! ### Four directions -/

/-- The four hydrogen atoms of methane at four corners of a cube with the edge 2, seen from the
carbon atom in the middle. -/
noncomputable def cubeArrow : Fin 4 → Arrow :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

theorem cubeArrow_length (i : Fin 4) : ‖cubeArrow i‖ = √3 := by
  rw [← sqrt_sq (norm_nonneg (cubeArrow i)), length_sq]
  congr 1
  fin_cases i <;> norm_num [cubeArrow]

/-- **Derivation (the angle of methane).** For all six pairs of the four arrows the scalar product
is $-1$, and the cosine of the angle is $-\frac13$. -/
@[book "der:vec-methane"]
theorem cubeArrow_angle {i j : Fin 4} (hij : i ≠ j) :
    ⟪cubeArrow i, cubeArrow j⟫ = -1 ∧ cos (angle (cubeArrow i) (cubeArrow j)) = -1 / 3 := by
  have h : ⟪cubeArrow i, cubeArrow j⟫ = -1 := by
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | norm_num [cubeArrow, inner_eq]
  refine ⟨h, ?_⟩
  rw [cos_angle, h, cubeArrow_length, cubeArrow_length, mul_self_sqrt (by norm_num)]

/-- All cosines together, with each arrow also against itself, are the square of a length. -/
theorem sum_cos_nonneg {n : ℕ} (v : Fin n → Arrow) :
    0 ≤ ∑ i, ∑ j, cos (angle (v i) (v j)) := by
  have h : ∑ i, ∑ j, cos (angle (v i) (v j)) =
      ⟪∑ i, ‖v i‖⁻¹ • v i, ∑ i, ‖v i‖⁻¹ • v i⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, cos_angle, div_eq_mul_inv, mul_inv]
    ring
  rw [h]
  exact real_inner_self_nonneg

/-- **Derivation (no four directions do better), the equal case.** Take $n$ arrows, and let no two
of them be closer than the angle with the cosine $-\frac{1}{n-1}$. Then each two of them make
exactly this angle. -/
@[book "der:vec-best-four"]
theorem cos_eq_of_le {n : ℕ} (hn : 2 ≤ n) {v : Fin n → Arrow} (hv : ∀ i, v i ≠ 0)
    (h : ∀ i j, i ≠ j → cos (angle (v i) (v j)) ≤ -1 / ((n : ℝ) - 1)) {i j : Fin n}
    (hij : i ≠ j) : cos (angle (v i) (v j)) = -1 / ((n : ℝ) - 1) := by
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith : (0 : ℝ) < n - 1).ne'
  -- one arrow against itself gives 1
  have hrow (k : Fin n) : ∑ l, cos (angle (v k) (v l)) =
      1 + ∑ l ∈ Finset.univ.erase k, cos (angle (v k) (v l)) := by
    have := Finset.add_sum_erase Finset.univ (fun l => cos (angle (v k) (v l)))
      (Finset.mem_univ k)
    simp only [angle_self (hv k), cos_zero] at this
    exact this.symm
  -- the bound, taken for the `n - 1` others, gives `-1`
  have hbound (k : Fin n) :
      ∑ _l ∈ Finset.univ.erase k, (-1 / ((n : ℝ) - 1)) = -1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hle (k : Fin n) : ∑ l, cos (angle (v k) (v l)) ≤ 0 := by
    have := Finset.sum_le_sum fun l (hl : l ∈ Finset.univ.erase k) =>
      h k l (Finset.ne_of_mem_erase hl).symm
    rw [hbound k] at this
    rw [hrow k]
    linarith
  by_contra hne
  have hlt : ∑ l, cos (angle (v i) (v l)) < 0 := by
    have := Finset.sum_lt_sum (fun l (hl : l ∈ Finset.univ.erase i) =>
      h i l (Finset.ne_of_mem_erase hl).symm)
      ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, lt_of_le_of_ne (h i j hij) hne⟩
    rw [hbound i] at this
    rw [hrow i]
    linarith
  have hall := Finset.sum_lt_sum (fun k (_ : k ∈ Finset.univ) => hle k)
    ⟨i, Finset.mem_univ i, hlt⟩
  rw [Finset.sum_const_zero] at hall
  linarith [sum_cos_nonneg v]

/-- **Derivation (no four directions do better), for any number of arrows.** Take $n$ arrows from
one point, in any directions and with any lengths. Then two of them make an angle whose cosine is
at least $-\frac{1}{n-1}$. For two arrows this is 180°, for three it is 120°, and for four it is
109.47°. -/
@[book "der:vec-best-four"]
theorem exists_close_pair {n : ℕ} (hn : 2 ≤ n) {v : Fin n → Arrow} (hv : ∀ i, v i ≠ 0) :
    ∃ i j, i ≠ j ∧ -1 / ((n : ℝ) - 1) ≤ cos (angle (v i) (v j)) := by
  by_contra h
  have hlt (i j : Fin n) (hij : i ≠ j) : cos (angle (v i) (v j)) < -1 / ((n : ℝ) - 1) :=
    lt_of_not_ge fun hc => h ⟨i, j, hij, hc⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  exact (hlt _ _ h01).ne (cos_eq_of_le hn hv (fun i j hij => (hlt i j hij).le) h01)

/-- **Derivation (no four directions do better).** Among four arrows from one point some two make
an angle of 109.47° or less. When no angle is smaller than that, all six angles are equal to it. -/
@[book "der:vec-best-four"]
theorem four_arrows {v : Fin 4 → Arrow} (hv : ∀ i, v i ≠ 0) :
    (∃ i j, i ≠ j ∧ -1 / 3 ≤ cos (angle (v i) (v j))) ∧
      ((∀ i j, i ≠ j → cos (angle (v i) (v j)) ≤ -1 / 3) →
        ∀ i j, i ≠ j → cos (angle (v i) (v j)) = -1 / 3) := by
  have e : -1 / (((4 : ℕ) : ℝ) - 1) = -1 / 3 := by norm_num
  have h1 := exists_close_pair (n := 4) (by norm_num) hv
  rw [e] at h1
  refine ⟨h1, fun h i j hij => ?_⟩
  have h2 := cos_eq_of_le (n := 4) (by norm_num) hv (by rw [e]; exact h) hij
  rwa [e] at h2

/-! ### The vector product -/

/-- The vector product, written with its three components. -/
noncomputable def cross (a b : Arrow) : Arrow :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross_zero (a b : Arrow) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

theorem cross_one (a b : Arrow) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

theorem cross_two (a b : Arrow) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- **Derivation (an arrow that is upright on two others).** Let $\mathbf{a}$ and $\mathbf{b}$ be
two arrows that do not lie on one line, so that $\mathbf{a}\times\mathbf{b}$ is not zero. An arrow
is upright on both when, and only when, it is a multiple of $\mathbf{a}\times\mathbf{b}$. So the
two conditions leave the length free and nothing else. -/
@[book "der:vec-cross"]
theorem upright_iff {a b : Arrow} (h : cross a b ≠ 0) (n : Arrow) :
    (⟪a, n⟫ = 0 ∧ ⟪b, n⟫ = 0) ↔ ∃ t : ℝ, n = t • cross a b := by
  constructor
  · rintro ⟨ha, hb⟩
    rw [inner_eq] at ha hb
    have key : ‖cross a b‖ ^ 2 • n = ⟪n, cross a b⟫ • cross a b := by
      apply arrow_ext <;>
        simp only [PiLp.smul_apply, smul_eq_mul, length_sq, inner_eq, cross_zero, cross_one,
          cross_two]
      · linear_combination ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb -
          ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
      · linear_combination ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb -
          ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
      · linear_combination ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb -
          ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha
    have hne : ‖cross a b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
    refine ⟨⟪n, cross a b⟫ / ‖cross a b‖ ^ 2, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨t, rfl⟩
    constructor
    · rw [real_inner_smul_right, inner_eq, cross_zero, cross_one, cross_two]
      ring
    · rw [real_inner_smul_right, inner_eq, cross_zero, cross_one, cross_two]
      ring

/-- **Derivation (an arrow that is upright on two others), its length.** The length of
$\mathbf{a}\times\mathbf{b}$ is $ab\sin\theta$. -/
@[book "der:vec-cross"]
theorem length_cross (a b : Arrow) : ‖cross a b‖ = ‖a‖ * ‖b‖ * sin (angle a b) := by
  have h1 : ‖cross a b‖ ^ 2 + ⟪a, b⟫ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    simp only [length_sq, inner_eq, cross_zero, cross_one, cross_two]
    ring
  rw [← cos_angle_mul_norm_mul_norm a b] at h1
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (sin_angle_nonneg a b)) two_ne_zero).mp ?_
  linear_combination h1 - ‖a‖ ^ 2 * ‖b‖ ^ 2 * sin_sq_add_cos_sq (angle a b)

/-! ### The twist of a chain -/

/-- The part of the arrow `x` that stands upright on `b`. Look along `b`, and this part is what you
see of `x`. -/
noncomputable def offAxis (b x : Arrow) : Arrow := x - (⟪b, x⟫ / ‖b‖ ^ 2) • b

theorem inner_offAxis {b : Arrow} (hb : b ≠ 0) (x : Arrow) : ⟪b, offAxis b x⟫ = 0 := by
  rw [offAxis, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)), sub_self]

theorem cross_offAxis (b x : Arrow) : cross b (offAxis b x) = cross b x := by
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪b, x⟫ / ‖b‖ ^ 2 := ⟨_, rfl⟩
  have e (i : Fin 3) : offAxis b x i = x i - t * b i := by
    rw [ht]
    rfl
  apply arrow_ext <;> simp only [cross_zero, cross_one, cross_two, e] <;> ring

/-- Two arrows upright on `b` keep their angle when each of them is replaced by its vector product
with `b`. -/
theorem angle_cross {b p q : Arrow} (hb : b ≠ 0) (hp : ⟪b, p⟫ = 0) (hq : ⟪b, q⟫ = 0) :
    angle (cross b p) (cross b q) = angle p q := by
  have hinner : ⟪cross b p, cross b q⟫ = ‖b‖ ^ 2 * ⟪p, q⟫ := by
    have h : ⟪cross b p, cross b q⟫ = ‖b‖ ^ 2 * ⟪p, q⟫ - ⟪b, q⟫ * ⟪b, p⟫ := by
      simp only [length_sq, inner_eq, cross_zero, cross_one, cross_two]
      ring
    rw [h, hp, mul_zero, sub_zero]
  have hlen {x : Arrow} (hx : ⟪b, x⟫ = 0) : ‖cross b x‖ = ‖b‖ * ‖x‖ := by
    rw [length_cross, (inner_eq_zero_iff_angle_eq_pi_div_two b x).mp hx, sin_pi_div_two, mul_one]
  have hb' : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  unfold InnerProductGeometry.angle
  rw [hinner, hlen hp, hlen hq,
    show ‖b‖ * ‖p‖ * (‖b‖ * ‖q‖) = ‖b‖ ^ 2 * (‖p‖ * ‖q‖) by ring, mul_div_mul_left _ _ hb']

/-- **Derivation (the twist from four places).** Four atoms A, B, C and D make a chain with the
arrows $\mathbf{a}$ from A to B, $\mathbf{b}$ from B to C and $\mathbf{c}$ from C to D. Look along
the bond from B to C. You see the arrow from B to A and the arrow from C to D, and the angle between
the two is the twist. It is the angle between $\mathbf{a}\times\mathbf{b}$ and
$\mathbf{b}\times\mathbf{c}$. -/
@[book "der:vec-dihedral"]
theorem dihedral_angle {b : Arrow} (hb : b ≠ 0) (a c : Arrow) :
    angle (offAxis b (-a)) (offAxis b c) = angle (cross a b) (cross b c) := by
  have e : cross b (-a) = cross a b := by
    apply arrow_ext <;> simp only [cross_zero, cross_one, cross_two, PiLp.neg_apply] <;> ring
  rw [← angle_cross hb (inner_offAxis hb (-a)) (inner_offAxis hb c), cross_offAxis, cross_offAxis,
    e]

/-- **Derivation (the twist from four places), the sign.** Let the bond from B to C have the length
$l$ and lie on the third axis. The atom A is at the distance $r$ from this axis, in the direction of
the first axis. The atom D is at the distance $s$ from the axis, and it is turned by $\varphi$ with
the clock, for an eye that looks from B to C. Then
$\mathbf{a}\cdot(\mathbf{b}\times\mathbf{c}) = r\,l\,s\sin\varphi$. So the number is positive for a
turn with the clock of less than 180°, and negative for a turn against it. -/
@[book "der:vec-dihedral"]
theorem triple_of_twist (r l s φ h k : ℝ) :
    ⟪(!₂[-r, 0, h] : Arrow), cross !₂[0, 0, l] !₂[s * cos φ, s * sin φ, k]⟫ =
      r * l * s * sin φ := by
  rw [inner_eq, cross_zero, cross_one, cross_two]
  change -r * (0 * k - l * (s * sin φ)) + 0 * (l * (s * cos φ) - 0 * k) +
    h * (0 * (s * sin φ) - 0 * (s * cos φ)) = _
  ring

/-! ### Axes that lean -/

/-- **Derivation (a distance on leaning axes).** The square of a distance in a box with the edges
$\mathbf{a}$, $\mathbf{b}$ and $\mathbf{c}$ is the sum of Pythagoras and one term for each pair of
edges that leans. -/
@[book "der:vec-metric"]
theorem distance_sq_in_box (a b c : Arrow) (x y z : ℝ) :
    ‖x • a + y • b + z • c‖ ^ 2 =
      x ^ 2 * ‖a‖ ^ 2 + y ^ 2 * ‖b‖ ^ 2 + z ^ 2 * ‖c‖ ^ 2 +
        2 * x * y * (‖a‖ * ‖b‖ * cos (angle a b)) + 2 * x * z * (‖a‖ * ‖c‖ * cos (angle a c)) +
        2 * y * z * (‖b‖ * ‖c‖ * cos (angle b c)) := by
  have h : ‖x • a + y • b + z • c‖ ^ 2 =
      x ^ 2 * ‖a‖ ^ 2 + y ^ 2 * ‖b‖ ^ 2 + z ^ 2 * ‖c‖ ^ 2 +
        2 * x * y * ⟪a, b⟫ + 2 * x * z * ⟪a, c⟫ + 2 * y * z * ⟪b, c⟫ := by
    simp only [length_sq, inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, ← cos_angle_mul_norm_mul_norm a b, ← cos_angle_mul_norm_mul_norm a c,
    ← cos_angle_mul_norm_mul_norm b c]
  ring

/-- **Derivation (a distance on leaning axes), the box of ice.** Two edges have the same length and
make 120°, and the third one stands upright on both. Then
$d^2 = a^2(x^2 + y^2 - xy) + c^2z^2$. -/
@[book "der:vec-metric"]
theorem distance_sq_in_ice {a b c : Arrow} (hab : ‖b‖ = ‖a‖) (h120 : angle a b = 2 * π / 3)
    (hac : angle a c = π / 2) (hbc : angle b c = π / 2) (x y z : ℝ) :
    ‖x • a + y • b + z • c‖ ^ 2 =
      ‖a‖ ^ 2 * (x ^ 2 + y ^ 2 - x * y) + ‖c‖ ^ 2 * z ^ 2 := by
  have hcos : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  rw [distance_sq_in_box, hab, h120, hac, hbc, hcos, cos_pi_div_two]
  ring

/-- **Derivation (the volume of a leaning box).** The box on the three edges $\mathbf{a}$,
$\mathbf{b}$ and $\mathbf{c}$ has the volume
$\left|(\mathbf{a}\times\mathbf{b})\cdot\mathbf{c}\right|$. Here the volume is the measure of the
set of all points of the box. -/
@[book "der:vec-volume"]
theorem volume_of_box (a b c : Arrow) :
    MeasureTheory.volume (parallelepiped ![a, b, c]) = ENNReal.ofReal |⟪cross a b, c⟫| := by
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] = ⟪cross a b, c⟫ := by
    have h (i j : Fin 3) : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix ![a, b, c] i j =
        (![a, b, c] j) i := by
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
    rw [Module.Basis.det_apply, Matrix.det_fin_three, inner_eq, cross_zero, cross_one, cross_two]
    simp only [h, Matrix.cons_val]
    ring
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume,
    MeasureTheory.Measure.addHaar_parallelepiped, hdet]

/-! ### Turn and mirror -/

/-- The mirror that lies on the first two axes: the third component changes its sign. -/
noncomputable def mirrorArrow (a : Arrow) : Arrow := !₂[a 0, a 1, -a 2]

/-- **Derivation (the sign that tells a turn from a mirror), the mirror.** A mirror changes the
sign of the triple product. -/
@[book "der:vec-hand"]
theorem triple_mirror (a b c : Arrow) :
    ⟪mirrorArrow a, cross (mirrorArrow b) (mirrorArrow c)⟫ = -⟪a, cross b c⟫ := by
  have e0 (x : Arrow) : mirrorArrow x 0 = x 0 := rfl
  have e1 (x : Arrow) : mirrorArrow x 1 = x 1 := rfl
  have e2 (x : Arrow) : mirrorArrow x 2 = -x 2 := rfl
  simp only [inner_eq, cross_zero, cross_one, cross_two, e0, e1, e2]
  ring

/-- A stiff molecule that moves. The arrows `a t`, `b t` and `c t` go from one atom to three others
at the time `t`. They move without a jump, and all distances between the four atoms stay as they
were at the time zero. -/
structure StiffMotion (a b c : ℝ → Arrow) : Prop where
  /-- The first arrow moves without a jump. -/
  smooth_a : Continuous a
  /-- The second arrow moves without a jump. -/
  smooth_b : Continuous b
  /-- The third arrow moves without a jump. -/
  smooth_c : Continuous c
  /-- The first arrow keeps its length. -/
  length_a : ∀ t, ‖a t‖ = ‖a 0‖
  /-- The second arrow keeps its length. -/
  length_b : ∀ t, ‖b t‖ = ‖b 0‖
  /-- The third arrow keeps its length. -/
  length_c : ∀ t, ‖c t‖ = ‖c 0‖
  /-- The distance between the first two tips stays. -/
  between_ab : ∀ t, ‖a t - b t‖ = ‖a 0 - b 0‖
  /-- The distance between the first and the third tip stays. -/
  between_ac : ∀ t, ‖a t - c t‖ = ‖a 0 - c 0‖
  /-- The distance between the last two tips stays. -/
  between_bc : ∀ t, ‖b t - c t‖ = ‖b 0 - c 0‖

/-- The square of the triple product, from the lengths and the scalar products of the arrows. -/
theorem triple_sq (a b c : Arrow) :
    ⟪a, cross b c⟫ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ ^ 2 + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪a, c⟫ -
      ‖a‖ ^ 2 * ⟪b, c⟫ ^ 2 - ‖b‖ ^ 2 * ⟪a, c⟫ ^ 2 - ‖c‖ ^ 2 * ⟪a, b⟫ ^ 2 := by
  simp only [length_sq, inner_eq, cross_zero, cross_one, cross_two]
  ring

/-- Three lengths fix the scalar product of two arrows. -/
theorem inner_of_lengths {a b a' b' : Arrow} (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖)
    (hab : ‖a - b‖ = ‖a' - b'‖) : ⟪a, b⟫ = ⟪a', b'⟫ := by
  have h1 := norm_sub_sq_real a b
  have h2 := norm_sub_sq_real a' b'
  rw [ha, hb, hab] at h1
  linarith

/-- **Derivation (the sign that tells a turn from a mirror), the turn.** A stiff molecule turns and
moves in any way, without a jump. Then its triple product stays the same number for all times. -/
@[book "der:vec-hand"]
theorem StiffMotion.triple_stays {a b c : ℝ → Arrow} (h : StiffMotion a b c) (t : ℝ) :
    ⟪a t, cross (b t) (c t)⟫ = ⟪a 0, cross (b 0) (c 0)⟫ := by
  -- the size stays, because the distances fix it
  have hsq (s : ℝ) : ⟪a s, cross (b s) (c s)⟫ ^ 2 = ⟪a 0, cross (b 0) (c 0)⟫ ^ 2 := by
    rw [triple_sq, triple_sq (a 0), h.length_a s, h.length_b s, h.length_c s,
      inner_of_lengths (h.length_a s) (h.length_b s) (h.between_ab s),
      inner_of_lengths (h.length_a s) (h.length_c s) (h.between_ac s),
      inner_of_lengths (h.length_b s) (h.length_c s) (h.between_bc s)]
  -- the number changes without a jump
  have hpart {x : ℝ → Arrow} (hx : Continuous x) (i : Fin 3) : Continuous fun s => x s i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hx
  have hcont : Continuous fun s => ⟪a s, cross (b s) (c s)⟫ := by
    simp only [inner_eq, cross_zero, cross_one, cross_two]
    have ha := hpart h.smooth_a
    have hb := hpart h.smooth_b
    have hc := hpart h.smooth_c
    exact (((ha 0).mul (((hb 1).mul (hc 2)).sub ((hb 2).mul (hc 1)))).add
      ((ha 1).mul (((hb 2).mul (hc 0)).sub ((hb 0).mul (hc 2))))).add
      ((ha 2).mul (((hb 0).mul (hc 1)).sub ((hb 1).mul (hc 0))))
  by_cases h0 : ⟪a 0, cross (b 0) (c 0)⟫ = 0
  · have := hsq t
    rw [h0, zero_pow two_ne_zero] at this
    rw [h0]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  · -- to change its sign it would have to pass through zero
    exact isPreconnected_univ.eq_of_sq_eq (f := fun s => ⟪a s, cross (b s) (c s)⟫)
      (g := fun _ => ⟪a 0, cross (b 0) (c 0)⟫) hcont.continuousOn continuousOn_const
      (fun s _ => hsq s) (fun _ => h0) (Set.mem_univ 0) rfl (Set.mem_univ t)

/-- **Derivation (the sign that tells a turn from a mirror), no way to the mirror image.** When the
triple product is not zero, no motion of the stiff molecule brings the three arrows to the places
of their mirror images. -/
@[book "der:vec-hand"]
theorem StiffMotion.never_mirror {a b c : ℝ → Arrow} (h : StiffMotion a b c)
    (h0 : ⟪a 0, cross (b 0) (c 0)⟫ ≠ 0) (t : ℝ) :
    ¬(a t = mirrorArrow (a 0) ∧ b t = mirrorArrow (b 0) ∧ c t = mirrorArrow (c 0)) := by
  rintro ⟨ha, hb, hc⟩
  have h1 := h.triple_stays t
  rw [ha, hb, hc, triple_mirror] at h1
  exact h0 (by linarith)

end Chemistry3.F1
