/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Chemistry3.Core

/-!
# O1 Chapter 8: SN2 and SN1

This module states and proves the Lean box of Chapter 8 of the volume O1.

* When a part `q` of all molecules has an act, and each act turns with the share `p`, the difference
  of the two hands is multiplied by `1 - 2pq`.
* Many small steps with `x` acts for each molecule leave the part `exp (-2px)` of the rotation.
* The same number comes out when the acts fall on the molecules by chance.

DRAFT: this file is not compiled yet. No Lean run has checked it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Chemistry3.O1

open Filter Real Topology

/-- The numbers of molecules with the first hand and with the other hand, after a short time. The
part `q` of all molecules has an act, and the share `p` of the acts turns the molecule. -/
def shortTime (p q : ℝ) (N : ℝ × ℝ) : ℝ × ℝ :=
  (N.1 - p * q * N.1 + p * q * N.2, N.2 - p * q * N.2 + p * q * N.1)

/-- **Derivation (one act costs two), many short times.** After `n` short times the number of
molecules is the same as before, and the difference of the two hands is multiplied by
$(1 - 2pq)^n$. -/
@[book "der:sub-factor-two"]
theorem excess_after_acts (p q : ℝ) (N : ℝ × ℝ) (n : ℕ) :
    ((shortTime p q)^[n] N).1 + ((shortTime p q)^[n] N).2 = N.1 + N.2 ∧
      ((shortTime p q)^[n] N).1 - ((shortTime p q)^[n] N).2 =
        (1 - 2 * (p * q)) ^ n * (N.1 - N.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    simp only [shortTime]
    exact ⟨by linear_combination ih.1, by linear_combination (1 - 2 * (p * q)) * ih.2⟩

/-- **Derivation (one act costs two), the factor.** Each molecule has `x` acts, counted as a mean,
in `n` equal short times, and the share `p` of the acts turns. With more and shorter times the part
of the rotation that is left goes to $\mathrm{e}^{-2px}$. For $p = 1$ this is
$\mathrm{e}^{-2x}$, and for $p = \frac{1}{2}$ it is $\mathrm{e}^{-x}$. -/
@[book "der:sub-factor-two"]
theorem factor_two (p x : ℝ) :
    Tendsto (fun n : ℕ => (1 - 2 * (p * (x / n))) ^ n) atTop (𝓝 (exp (-2 * p * x))) := by
  refine (tendsto_one_add_div_pow_exp (-2 * p * x)).congr fun n => ?_
  congr 1
  ring

/-- **Derivation (one act costs two), by chance.** Let chance decide how many acts a molecule has:
$k$ acts with the chance $\mathrm{e}^{-x}\frac{x^k}{k!}$. A molecule with $k$ acts, each of
which turns with the share $p$, keeps the part $(1 - 2p)^k$ of the difference. The mean over all
molecules is $\mathrm{e}^{-2px}$ again. -/
@[book "der:sub-factor-two"]
theorem factor_two_by_chance (p x : ℝ) :
    HasSum (fun k : ℕ => exp (-x) * (x ^ k / k.factorial) * (1 - 2 * p) ^ k)
      (exp (-2 * p * x)) := by
  have h1 : HasSum (fun k : ℕ => ((1 - 2 * p) * x) ^ k / k.factorial) (exp ((1 - 2 * p) * x)) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h2 : exp (-2 * p * x) = exp (-x) * exp ((1 - 2 * p) * x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h2]
  refine (hasSum_congr fun k => ?_).mpr (h1.mul_left (exp (-x)))
  rw [mul_pow]
  ring

end Chemistry3.O1
