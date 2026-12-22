/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# P2 Chapter 5: How Far?

This module states and proves the Lean boxes of Chapter 5 of the volume P2.

* The Gibbs energies of the single substances give the equation `ΔG = ΔG° + R T ln Q`, and with it
  the constant and the direction of a reaction.
* A reaction in a closed vessel has at most one end for each start, and the table of start, change
  and end gives it for hydrogen and iodine.
* The part of N₂O₄ that is split, and what pressure does to it.
* The part of ammonia at the end, and what pressure does to it.
* The constant at another temperature, and which way it moves.

The assumptions are those of the chapter: ideal gases or dilute solutions, so that each substance
has the term `R T ln p`, one temperature, and an enthalpy and an entropy of reaction that do not
change with the temperature. Lean does not check that a gas obeys them.

All quantities are pure numbers, a pressure in bar or a concentration in mol/L. Each declaration
that carries a statement of the book has the attribute `@[book "<label>"]` with the label of the
book.
-/

namespace Chemistry3.P2

open Real Set

/-! ### From the Gibbs energies to the constant -/

section Gibbs

variable {S : Type*} [Fintype S]

/-- The reaction quotient of a mixture with the pressures `p`. The number `ν s` is the coefficient
of the substance `s`, below zero for a reactant and above zero for a product. -/
noncomputable def quotient (ν : S → ℤ) (p : S → ℝ) : ℝ := ∏ s, p s ^ ν s

theorem quotient_pos (ν : S → ℤ) {p : S → ℝ} (hp : ∀ s, 0 < p s) : 0 < quotient ν p :=
  Finset.prod_pos fun s _ => zpow_pos (hp s) _

/-- **Derivation (the Gibbs energy of a mixture).** Each substance has the Gibbs energy
$G^\circ + RT\ln p$ for one mole. Then one mole of the reaction in a large mixture changes the Gibbs
energy by $\Delta G^\circ + RT\ln Q_\mathrm{r}$, for any number of substances. -/
@[book "der:far-k-gibbs"]
theorem gibbs_quotient (ν : S → ℤ) {R T : ℝ} {G₀ G p : S → ℝ} (hp : ∀ s, 0 < p s)
    (hG : ∀ s, G s = G₀ s + R * T * log (p s)) :
    ∑ s, ν s * G s = ∑ s, ν s * G₀ s + R * T * log (quotient ν p) := by
  have h : log (quotient ν p) = ∑ s, ν s * log (p s) := by
    rw [quotient, log_prod fun s _ => (zpow_pos (hp s) _).ne']
    exact Finset.sum_congr rfl fun s _ => log_zpow _ _
  rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hG]
  ring

/-- **Derivation (from the Gibbs energies to the constant).** Put
$K = \mathrm{e}^{-\Delta G^\circ/RT}$. Then $\Delta G$ is zero exactly when $Q_\mathrm{r} = K$. It
is negative, so the reaction goes on to the right, exactly when $Q_\mathrm{r}$ is smaller than $K$.
And it is positive exactly when $Q_\mathrm{r}$ is larger. -/
@[book "der:far-k-gibbs"]
theorem gibbs_direction {R T Q : ℝ} (hR : 0 < R) (hT : 0 < T) (hQ : 0 < Q) (G₀ : ℝ) :
    (G₀ + R * T * log Q = 0 ↔ Q = exp (-G₀ / (R * T))) ∧
      (G₀ + R * T * log Q < 0 ↔ Q < exp (-G₀ / (R * T))) ∧
      (0 < G₀ + R * T * log Q ↔ exp (-G₀ / (R * T)) < Q) := by
  have hRT : 0 < R * T := mul_pos hR hT
  have e (z : ℝ) : Q = exp z ↔ log Q = z :=
    ⟨fun h => by rw [h, log_exp], fun h => by rw [← h, exp_log hQ]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [e, eq_div_iff hRT.ne']
    constructor <;> intro h <;> linarith
  · rw [← log_lt_iff_lt_exp hQ, lt_div_iff₀ hRT]
    constructor <;> intro h <;> linarith
  · rw [← lt_log_iff_exp_lt hQ, div_lt_iff₀ hRT]
    constructor <;> intro h <;> linarith

/-! ### The end from the start -/

/-- **Derivation (one end for each start).** A mixture begins with the concentrations $c_0$. After
the reaction has gone on by $x$, each substance has $c_0 + \nu x$. As long as all of these are above
zero, the quotient grows with $x$. So it meets the constant at most once: a start has not more than
one end. -/
@[book "der:far-ice-table"]
theorem quotient_strictMono {ν : S → ℤ} (hν : ∃ s, ν s ≠ 0) {c₀ : S → ℝ} {x y : ℝ} (hxy : x < y)
    (hx : ∀ s, 0 < c₀ s + ν s * x) (hy : ∀ s, 0 < c₀ s + ν s * y) :
    quotient ν (fun s => c₀ s + ν s * x) < quotient ν (fun s => c₀ s + ν s * y) := by
  have step (s : S) (h : ν s ≠ 0) :
      (c₀ s + ν s * x) ^ ν s < (c₀ s + ν s * y) ^ ν s := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have h1 : (ν s : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      have h2 : c₀ s + ν s * y < c₀ s + ν s * x := by nlinarith
      have h3 := zpow_lt_zpow_left₀ (neg_pos.mpr hneg) (hy s).le h2
      rw [zpow_neg, zpow_neg] at h3
      exact (inv_lt_inv₀ (zpow_pos (hy s) _) (zpow_pos (hx s) _)).mp h3
    · have h1 : (0 : ℝ) < ν s := Int.cast_pos.mpr hpos
      have h2 : c₀ s + ν s * x < c₀ s + ν s * y := by nlinarith
      exact zpow_lt_zpow_left₀ hpos (hx s).le h2
  obtain ⟨s₀, hs₀⟩ := hν
  refine Finset.prod_lt_prod₀ (fun s _ => zpow_pos (hx s) _) (fun s _ => ?_)
    ⟨s₀, Finset.mem_univ _, step s₀ hs₀⟩
  by_cases h : ν s = 0
  · simp [h]
  · exact (step s h).le

end Gibbs

/-- **Derivation (the end from the start).** Equal amounts $a$ of $\mathrm{H_2}$ and $\mathrm{I_2}$
react to $\mathrm{HI}$ until the quotient is $K$. The amount $x$ that has reacted lies between 0 and
$a$, and it is $a\sqrt K/(2 + \sqrt K)$ and no other. -/
@[book "der:far-ice-table"]
theorem iodide_end {K a x : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ((0 < x ∧ x < a) ∧ (2 * x) ^ 2 / ((a - x) * (a - x)) = K) ↔ x = a * √K / (2 + √K) := by
  have hr : √K ^ 2 = K := sq_sqrt hK.le
  have hr0 : 0 < √K := sqrt_pos.mpr hK
  generalize √K = r at hr hr0 ⊢
  subst hr
  have h2 : 0 < 2 + r := by linarith
  constructor
  · rintro ⟨⟨hx, hxa⟩, h⟩
    have hd : 0 < a - x := sub_pos.mpr hxa
    rw [div_eq_iff (mul_pos hd hd).ne'] at h
    have h0 : (2 * x - r * (a - x)) * (2 * x + r * (a - x)) = 0 := by linear_combination h
    have h1 : 0 < 2 * x + r * (a - x) := add_pos (by positivity) (mul_pos hr0 hd)
    rw [eq_div_iff h2.ne']
    linear_combination (mul_eq_zero.mp h0).resolve_right h1.ne'
  · intro h
    have hd : a - x = 2 * a / (2 + r) := by
      rw [h]
      field_simp
      ring
    have hd0 : 0 < a - x := by
      rw [hd]
      positivity
    refine ⟨⟨by rw [h]; positivity, by linarith⟩, ?_⟩
    rw [hd, h]
    field_simp

/-! ### The part that is split -/

/-- More pressure splits less. Here `α` and `α'` are the split parts at the pressures `p` and
`p'`. -/
@[book "der:far-alpha"]
theorem splitPart_falls {K p p' : ℝ} (hK : 0 < K) (hp : 0 < p) (h : p < p') :
    √(K / (K + 4 * p')) < √(K / (K + 4 * p)) := by
  have hp' : 0 < p' := hp.trans h
  refine sqrt_lt_sqrt (by positivity) ?_
  gcongr

/-- **Derivation (the split part and the pressure).** One mole of $\mathrm{N_2O_4}$ splits by the
part $\alpha$, so the gases have the partial pressures $\frac{1 - \alpha}{1 + \alpha}\,p$ and
$\frac{2\alpha}{1 + \alpha}\,p$. For a part between 0 and 1 the quotient is $K$ exactly when
$\alpha = \sqrt{K/(K + 4p)}$. -/
@[book "der:far-alpha"]
theorem splitPart_iff {K p α : ℝ} (hK : 0 < K) (hp : 0 < p) :
    ((0 < α ∧ α < 1) ∧
        (2 * α / (1 + α) * p) ^ 2 / ((1 - α) / (1 + α) * p) = K) ↔ α = √(K / (K + 4 * p)) := by
  have hq : 0 < K + 4 * p := by positivity
  have hf0 : 0 < K / (K + 4 * p) := by positivity
  have hf1 : K / (K + 4 * p) < 1 := by
    rw [div_lt_one hq]
    linarith
  have form (h0 : 0 < α) (h1 : α < 1) :
      (2 * α / (1 + α) * p) ^ 2 / ((1 - α) / (1 + α) * p) = 4 * α ^ 2 * p / (1 - α ^ 2) := by
    have h2 : 1 - α ≠ 0 := by linarith
    have h3 : 1 + α ≠ 0 := by linarith
    have h4 : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    rw [h4]
    field_simp
    ring
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    rw [form h0 h1, div_eq_iff (by nlinarith : (0 : ℝ) < 1 - α ^ 2).ne'] at h
    have h2 : α ^ 2 = K / (K + 4 * p) := by
      rw [eq_div_iff hq.ne']
      linear_combination h
    rw [← h2, sqrt_sq h0.le]
  · intro h
    have h0 : 0 < α := h ▸ sqrt_pos.mpr hf0
    have h2 : α ^ 2 = K / (K + 4 * p) := by rw [h, sq_sqrt hf0.le]
    have h1 : α < 1 := by nlinarith
    refine ⟨⟨h0, h1⟩, ?_⟩
    have h3 : 1 - α ^ 2 = 4 * p / (K + 4 * p) := by
      rw [h2]
      field_simp
      ring
    rw [form h0 h1, h3, h2]
    field_simp

/-! ### Ammonia -/

/-- More pressure gives more ammonia: the number $y/(1 - y)^2$ of the next statement grows with the
part $y$, and it goes with the pressure. So for each pressure there is at most one part. -/
@[book "der:far-ammonia"]
theorem ammonia_grows {y y' : ℝ} (h1 : y < 1) (h0' : 0 < y') (h1' : y' < 1) :
    y / (1 - y) ^ 2 < y' / (1 - y') ^ 2 ↔ y < y' := by
  have mono {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
      a / (1 - a) ^ 2 ≤ b / (1 - b) ^ 2 := by
    have h2 : 0 < 1 - b := sub_pos.mpr hb
    have h3 : 1 - b ≤ 1 - a := by linarith
    have h4 : 0 < b := ha.trans_le hab
    gcongr
  constructor
  · intro h
    by_contra hle
    exact absurd (mono h0' h1 (not_lt.mp hle)) (not_le.mpr h)
  · intro h
    have h2 : 0 < 1 - y' := sub_pos.mpr h1'
    have h3 : (1 - y') ^ 2 ≤ (1 - y) ^ 2 := by gcongr
    calc y / (1 - y) ^ 2 < y' / (1 - y) ^ 2 := by
          have : 0 < 1 - y := sub_pos.mpr h1
          gcongr
      _ ≤ y' / (1 - y') ^ 2 := by gcongr

/-- **Derivation (the part of ammonia at the end).** The gas holds the part $y$ of ammonia, and the
rest is one part of nitrogen to three parts of hydrogen. At the total pressure $p$ the quotient is
$K$ exactly when $\frac{y}{(1 - y)^2} = \frac{\sqrt{27}}{16}\,p\,\sqrt K$. The number is 0.325. -/
@[book "der:far-ammonia"]
theorem ammonia_iff {K p y : ℝ} (hK : 0 < K) (hp : 0 < p) (h0 : 0 < y) (h1 : y < 1) :
    (y * p) ^ 2 / ((1 - y) * p / 4 * (3 * (1 - y) * p / 4) ^ 3) = K ↔
      y / (1 - y) ^ 2 = √27 / 16 * p * √K := by
  have hd : 0 < 1 - y := sub_pos.mpr h1
  have h27 : √27 ^ 2 = 27 := sq_sqrt (by norm_num)
  have hKs : √K ^ 2 = K := sq_sqrt hK.le
  have form : (y * p) ^ 2 / ((1 - y) * p / 4 * (3 * (1 - y) * p / 4) ^ 3) =
      256 / 27 * (y / (1 - y) ^ 2) ^ 2 / p ^ 2 := by
    field_simp
    ring
  rw [form, div_eq_iff (by positivity)]
  have hl : 0 ≤ y / (1 - y) ^ 2 := by positivity
  have hs : 0 ≤ √27 / 16 * p * √K := by positivity
  rw [← sq_eq_sq₀ hl hs]
  have e : (√27 / 16 * p * √K) ^ 2 = 27 / 256 * (K * p ^ 2) := by
    linear_combination p ^ 2 / 256 * √K ^ 2 * h27 + 27 / 256 * p ^ 2 * hKs
  rw [e]
  constructor <;> intro h <;> linarith

/-! ### Another temperature -/

/-- The constant at the temperature `T`, from an enthalpy and an entropy of reaction that do not
change with the temperature. -/
noncomputable def constantAt (R ΔH ΔS T : ℝ) : ℝ := exp (-(ΔH - T * ΔS) / (R * T))

/-- Warm favours the direction that takes in heat. The constant is larger at the higher temperature
exactly when the reaction takes in heat, and smaller exactly when it gives out heat. -/
@[book "der:far-van-t-hoff"]
theorem warm_favours {R ΔH ΔS T₁ T₂ : ℝ} (hR : 0 < R) (hT₁ : 0 < T₁) (h : T₁ < T₂) :
    (constantAt R ΔH ΔS T₁ < constantAt R ΔH ΔS T₂ ↔ 0 < ΔH) ∧
      (constantAt R ΔH ΔS T₂ < constantAt R ΔH ΔS T₁ ↔ ΔH < 0) := by
  have hT₂ : 0 < T₂ := hT₁.trans h
  have hc : 0 < (T₂ - T₁) / (R * T₁ * T₂) :=
    div_pos (sub_pos.mpr h) (mul_pos (mul_pos hR hT₁) hT₂)
  have key : -(ΔH - T₂ * ΔS) / (R * T₂) - -(ΔH - T₁ * ΔS) / (R * T₁) =
      ΔH * ((T₂ - T₁) / (R * T₁ * T₂)) := by
    field_simp
    ring
  constructor
  · rw [constantAt, constantAt, exp_lt_exp, ← sub_pos, key, mul_pos_iff_of_pos_right hc]
  · rw [constantAt, constantAt, exp_lt_exp, ← sub_neg, key]
    exact ⟨fun h' => neg_of_mul_neg_left h' hc.le, fun h' => mul_neg_of_neg_of_pos h' hc⟩

/-- **Derivation (the constant at another temperature).** The enthalpy and the entropy of reaction
do not change with the temperature. Then the entropy drops out of the quotient of two constants:
$\ln\frac{K_2}{K_1} = -\frac{\Delta H^\circ}{R}\left(\frac{1}{T_2} - \frac{1}{T_1}\right)$. -/
@[book "der:far-van-t-hoff"]
theorem vantHoff {R ΔH ΔS T₁ T₂ : ℝ} (hR : 0 < R) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    log (constantAt R ΔH ΔS T₂ / constantAt R ΔH ΔS T₁) = -ΔH / R * (1 / T₂ - 1 / T₁) := by
  rw [constantAt, constantAt, ← exp_sub, log_exp]
  field_simp
  ring

end Chemistry3.P2
