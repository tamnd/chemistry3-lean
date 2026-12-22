/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Chemistry3.Core

/-!
# F1 Chapter 3: Balancing as Algebra

This module states and proves the Lean boxes of Chapter 3 of the volume F1. A table has one row for
each element, sometimes a row for the charge, and one column for each substance. A list of numbers,
one for each substance, balances the equation when the table times the list is zero. A substance
that goes in has a negative number.

* The propane flame: all answers are multiples of one.
* Permanganate and hydrogen peroxide: all answers have two free numbers.
* The two half-reactions of the same flask: the electrons go out for two of the first and five of
  the second, or a multiple of these, and for nothing else.
* The long equation of the puzzle with the number 1399.
* An enzyme and its substrate: all conserved sums are mixtures of two, and the two sums do not
  change with time, whatever the speeds of the two steps are.

That a reaction keeps atoms and charge is the assumption. Lean checks the algebra. It does not check
that a balanced equation is a reaction that runs.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.F1

open Matrix Set

/-! ### The propane flame -/

/-- The atom table of the propane flame. The rows are C, H and O, and the columns are $C_3H_8$,
$O_2$, $CO_2$ and $H_2O$. -/
def propaneTable : Matrix (Fin 3) (Fin 4) ℚ :=
  !![3, 0, 1, 0;
     8, 0, 0, 2;
     0, 2, 2, 1]

/-- **Derivation (all answers of the propane table).** The rows of the table leave one number free.
With $t$ for the number of water, each answer is $t\,(-\frac14, -\frac54, \frac34, 1)$, and each
$t$ gives an answer. -/
@[book "der:bal-propane"]
theorem propane_iff (ν : Fin 4 → ℚ) :
    propaneTable *ᵥ ν = 0 ↔ ∃ t : ℚ, ν = t • ![-1 / 4, -5 / 4, 3 / 4, 1] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [propaneTable, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    refine ⟨ν 3, funext fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    funext i
    fin_cases i <;> simp [propaneTable, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- **Derivation (the equation of the propane flame).** Whole numbers balance propane, oxygen,
carbon dioxide and water when, and only when, they are a whole multiple of $(-1, -5, 3, 4)$. So
$\mathrm{C_3H_8} + 5\,\mathrm{O_2} \to 3\,\mathrm{CO_2} + 4\,\mathrm{H_2O}$ has the smallest
whole numbers, and no other equation for these four substances says anything new. -/
@[book "der:bal-propane"]
theorem propane_whole_iff (ν : Fin 4 → ℤ) :
    propaneTable *ᵥ (fun i => (ν i : ℚ)) = 0 ↔ ∃ m : ℤ, ν = m • ![-1, -5, 3, 4] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [propaneTable, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    norm_cast at h0 h1 h2
    refine ⟨-ν 0, funext fun i => ?_⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨m, rfl⟩
    funext i
    fin_cases i <;> simp [propaneTable, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-! ### The violet flask -/

/-- The atom table of permanganate and hydrogen peroxide. The rows are K, Mn, S, H and O, and the
columns are $KMnO_4$, $H_2O_2$, $H_2SO_4$, $K_2SO_4$, $MnSO_4$, $O_2$ and $H_2O$. -/
def violetTable : Matrix (Fin 5) (Fin 7) ℚ :=
  !![1, 0, 0, 2, 0, 0, 0;
     1, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 1, 1, 0, 0;
     0, 2, 2, 0, 0, 0, 2;
     4, 2, 4, 4, 4, 2, 1]

/-- **Derivation (all equations of the violet flask).** The atoms leave two numbers free. With $s$
for the number of $\mathrm{K_2SO_4}$ that come out and $h$ for the number of $\mathrm{H_2O_2}$ that
go in, each answer is $s\,(-2, 0, -3, 1, 2, \frac52, 3) + h\,(0, -1, 0, 0, 0, \frac12, 1)$, and each
$s$ and $h$ give an answer. The order is $\mathrm{KMnO_4}$, $\mathrm{H_2O_2}$, $\mathrm{H_2SO_4}$,
$\mathrm{K_2SO_4}$, $\mathrm{MnSO_4}$, $\mathrm{O_2}$, $\mathrm{H_2O}$. -/
@[book "der:bal-permanganate"]
theorem violet_iff (ν : Fin 7 → ℚ) :
    violetTable *ᵥ ν = 0 ↔
      ∃ s h : ℚ, ν = s • ![-2, 0, -3, 1, 2, 5 / 2, 3] + h • ![0, -1, 0, 0, 0, 1 / 2, 1] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp [violetTable, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
    refine ⟨ν 3, -ν 1, funext fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨s, h, rfl⟩
    funext i
    fin_cases i <;> simp [violetTable, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The table of the half-reaction of the manganese. The rows are Mn, O, H and the charge, and the
columns are $MnO_4^-$, $H^+$, $e^-$, $Mn^{2+}$ and $H_2O$. -/
def manganeseHalf : Matrix (Fin 4) (Fin 5) ℤ :=
  !![1, 0, 0, 1, 0;
     4, 0, 0, 0, 1;
     0, 1, 0, 0, 2;
     -1, 1, -1, 2, 0]

/-- The table of the half-reaction of the peroxide. The rows are H, O and the charge, and the
columns are $H_2O_2$, $O_2$, $H^+$ and $e^-$. -/
def peroxideHalf : Matrix (Fin 3) (Fin 4) ℤ :=
  !![2, 0, 1, 0;
     2, 2, 0, 0;
     0, 0, 1, -1]

/-- **Derivation (two of one and five of the other).** The list $p$ balances the half-reaction of
$\mathrm{MnO_4^-}$, $\mathrm{H^+}$, $\mathrm{e^-}$, $\mathrm{Mn^{2+}}$ and $\mathrm{H_2O}$ with
whole numbers. The list $q$ balances the half-reaction of $\mathrm{H_2O_2}$, $\mathrm{O_2}$,
$\mathrm{H^+}$ and $\mathrm{e^-}$. No electron is left over in the sum of the two when, and only
when, there is a whole number $m$ with $p = 2m\,(-1, -8, -5, 1, 4)$ and $q = 5m\,(-1, 1, 2, 2)$. So
two permanganate ions take the electrons of five molecules of peroxide. -/
@[book "der:bal-electrons"]
theorem electrons_cancel_iff {p : Fin 5 → ℤ} {q : Fin 4 → ℤ} (hp : manganeseHalf *ᵥ p = 0)
    (hq : peroxideHalf *ᵥ q = 0) :
    p 2 + q 3 = 0 ↔
      ∃ m : ℤ, p = (2 * m) • ![-1, -8, -5, 1, 4] ∧ q = (5 * m) • ![-1, 1, 2, 2] := by
  obtain ⟨h0, h1, h2, h3⟩ : p 0 + p 3 = 0 ∧ 4 * p 0 + p 4 = 0 ∧ p 1 + 2 * p 4 = 0 ∧
      -p 0 + p 1 - p 2 + 2 * p 3 = 0 := by
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    have h2 := congrFun hp 2
    have h3 := congrFun hp 3
    simp [manganeseHalf, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨g0, g1, g2⟩ : 2 * q 0 + q 2 = 0 ∧ 2 * q 0 + 2 * q 1 = 0 ∧ q 2 - q 3 = 0 := by
    have g0 := congrFun hq 0
    have g1 := congrFun hq 1
    have g2 := congrFun hq 2
    simp [peroxideHalf, mulVec, dotProduct, Fin.sum_univ_succ] at g0 g1 g2
    refine ⟨?_, ?_, ?_⟩ <;> omega
  constructor
  · intro h
    obtain ⟨m, hm⟩ : ∃ m, p 3 = 2 * m := ⟨p 3 / 2, by omega⟩
    refine ⟨m, funext fun i => ?_, funext fun i => ?_⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
  · rintro ⟨m, rfl, rfl⟩
    simp
    omega

/-! ### What never changes -/

/-- **Derivation (a conserved sum).** The table $N$ has one row for each substance and one column
for each reaction, and the reactions run with the speeds $r(t)$, so that
$\mathrm{d}c/\mathrm{d}t = N r$. If the factors $w$ give zero for each column of $N$, the sum
$\sum_s w_s c_s$ keeps its value of the start at each later time. The speeds may be anything. -/
@[book "der:bal-enzyme"]
theorem conserved_sum {S R : Type*} [Fintype S] [Fintype R] {N : Matrix S R ℝ} {w : S → ℝ}
    (hw : w ᵥ* N = 0) {c : ℝ → S → ℝ} {r : ℝ → R → ℝ}
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt c (N *ᵥ r t) (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    w ⬝ᵥ c t = w ⬝ᵥ c 0 := by
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt (fun t => w ⬝ᵥ c t) 0 (Ici 0) x := by
    have h1 : HasDerivWithinAt (fun t => ∑ i, w i * c t i) (∑ i, w i * (N *ᵥ r x) i) (Ici 0) x :=
      HasDerivWithinAt.fun_sum fun i _ => ((hasDerivWithinAt_pi.mp (h x hx)) i).const_mul (w i)
    have h2 : ∑ i, w i * (N *ᵥ r x) i = 0 := by
      change w ⬝ᵥ N *ᵥ r x = 0
      rw [dotProduct_mulVec, hw, zero_dotProduct]
    rw [h2] at h1
    exact h1
  exact constant_of_has_deriv_right_zero
    (fun x hx => (hd x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun x hx => (hd x hx.1).mono (Ici_subset_Ici.mpr hx.1)) t ⟨ht, le_rfl⟩

/-- The table of an enzyme with one substrate. The rows are the free enzyme E, the substrate S, the
pair ES and the product P. The first column is the step from E and S to ES, and the second is the
step from ES to E and P. -/
def enzymeTable : Matrix (Fin 4) (Fin 2) ℝ :=
  !![-1, 1;
     -1, 0;
     1, -1;
     0, 1]

/-- **Derivation (all conserved sums of the enzyme).** The factors $w$, in the order E, S, ES, P,
give a conserved sum when, and only when, they are a mixture of $(1, 0, 1, 0)$ and $(0, 1, 1, 1)$.
-/
@[book "der:bal-enzyme"]
theorem enzyme_factors_iff (w : Fin 4 → ℝ) :
    w ᵥ* enzymeTable = 0 ↔ ∃ e s : ℝ, w = e • ![1, 0, 1, 0] + s • ![0, 1, 1, 1] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [enzymeTable, vecMul, dotProduct, Fin.sum_univ_succ] at h0 h1
    refine ⟨w 0, w 1, funext fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨e, s, rfl⟩
    funext i
    fin_cases i <;> simp [enzymeTable, vecMul, dotProduct, Fin.sum_univ_succ]

/-- **Derivation (the two sums of the enzyme).** An enzyme takes a substrate and gives a product,
and the two steps have the speeds $r_1$ and $r_2$ at each time. Then the total enzyme
$[\mathrm{E}] + [\mathrm{ES}]$ and the total substrate
$[\mathrm{S}] + [\mathrm{ES}] + [\mathrm{P}]$ have the same value at each time as at the start. The
speeds may change with time in any way. The order of the concentrations is E, S, ES, P. -/
@[book "der:bal-enzyme"]
theorem enzyme_sums {c : ℝ → Fin 4 → ℝ} {r : ℝ → Fin 2 → ℝ}
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt c (enzymeTable *ᵥ r t) (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    c t 0 + c t 2 = c 0 0 + c 0 2 ∧ c t 1 + c t 2 + c t 3 = c 0 1 + c 0 2 + c 0 3 := by
  have h1 := conserved_sum ((enzyme_factors_iff ![1, 0, 1, 0]).mpr ⟨1, 0, by simp⟩) h t ht
  have h2 := conserved_sum ((enzyme_factors_iff ![0, 1, 1, 1]).mpr ⟨0, 1, by simp⟩) h t ht
  simp [dotProduct, Fin.sum_univ_succ] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### The long equation -/

/-- The atom table of the long equation. The rows are Cr, N, H, C, O, K, Mn and S, and the columns
are G, $KMnO_4$, $H_2SO_4$, $K_2Cr_2O_7$, $MnSO_4$, $CO_2$, $KNO_3$, $K_2SO_4$ and $H_2O$. The
formula of G is $Cr_7N_{66}H_{96}C_{42}O_{24}$. -/
def longTable : Matrix (Fin 8) (Fin 9) ℤ :=
  !![7, 0, 0, 2, 0, 0, 0, 0, 0;
     66, 0, 0, 0, 0, 0, 1, 0, 0;
     96, 0, 2, 0, 0, 0, 0, 0, 2;
     42, 0, 0, 0, 0, 1, 0, 0, 0;
     24, 4, 4, 7, 4, 2, 3, 4, 1;
     0, 1, 0, 2, 0, 0, 1, 2, 0;
     0, 1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 0, 1, 0]

/-- **Derivation (the long equation).** Whole numbers balance the nine substances of the puzzle
when, and only when, they are a whole multiple of
$(-10, -1176, -1399, 35, 1176, 420, 660, 223, 1879)$. The order is G, $\mathrm{KMnO_4}$,
$\mathrm{H_2SO_4}$, $\mathrm{K_2Cr_2O_7}$, $\mathrm{MnSO_4}$, $\mathrm{CO_2}$,
$\mathrm{KNO_3}$, $\mathrm{K_2SO_4}$, $\mathrm{H_2O}$. So no smaller whole numbers do it. -/
@[book "der:bal-long"]
theorem long_iff (ν : Fin 9 → ℤ) :
    longTable *ᵥ ν = 0 ↔
      ∃ m : ℤ, ν = m • ![-10, -1176, -1399, 35, 1176, 420, 660, 223, 1879] := by
  have two {a b : ℤ} (h : 7 * a + 2 * b = 0) : ∃ k, a = -2 * k := ⟨-(a / 2), by omega⟩
  have five {a k : ℤ} (h : 5 * a = -1176 * k) : ∃ m, k = 5 * m := ⟨k / 5, by omega⟩
  constructor
  · intro h
    obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ : (7 * ν 0 + 2 * ν 3 = 0 ∧ 66 * ν 0 + ν 6 = 0 ∧
        96 * ν 0 + 2 * ν 2 + 2 * ν 8 = 0 ∧ 42 * ν 0 + ν 5 = 0) ∧
        24 * ν 0 + 4 * ν 1 + 4 * ν 2 + 7 * ν 3 + 4 * ν 4 + 2 * ν 5 + 3 * ν 6 + 4 * ν 7 + ν 8 = 0 ∧
        ν 1 + 2 * ν 3 + ν 6 + 2 * ν 7 = 0 ∧ ν 1 + ν 4 = 0 ∧ ν 2 + ν 4 + ν 7 = 0 := by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      have h5 := congrFun h 5
      have h6 := congrFun h 6
      have h7 := congrFun h 7
      simp [longTable, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    obtain ⟨k, hk⟩ := two h0
    obtain ⟨m, hm⟩ := five (a := ν 1) (k := k) (by linarith)
    refine ⟨m, funext fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨m, rfl⟩
    funext i
    fin_cases i <;> simp [longTable, mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

end Chemistry3.F1
