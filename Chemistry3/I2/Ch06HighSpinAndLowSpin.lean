/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Chemistry3.Core

/-!
# I2 Chapter 6: High Spin and Low Spin

Four to seven electrons on two shelves: three orbitals below and two above. The two fillings of the
text are counted here, and then their costs are compared. That a pair always costs the same price
is an input, and Lean does not check it.
-/

namespace Chemistry3.I2

/-- The pairs of a filling with `a` electrons on the three lower orbitals and `b` on the two upper
ones, when the electrons of each shelf spread out as far as they can. -/
def pairs (a b : ℕ) : ℕ := (a - 3) + (b - 2)

/-- The filling that spreads out: the electrons below and above. It holds for four to seven
electrons. -/
def spreadOut (d : ℕ) : ℕ × ℕ := (d - min 2 (d - 3), min 2 (d - 3))

/-- The filling that stays together below, as far as there are places: the electrons below and
above. -/
def together (d : ℕ) : ℕ × ℕ := (min 6 d, d - 6)

/-- The number `m` of the electrons that come down. -/
def comeDown (d : ℕ) : ℕ := (spreadOut d).2 - (together d).2

/-- The cost of a filling: the gap for each electron above, and the price for each pair. -/
def cost (gap price : ℝ) (f : ℕ × ℕ) : ℝ := f.2 * gap + pairs f.1 f.2 * price

/-- **Derivation (the border lies where the gap equals the price), steps 1 and 2.** For four to
seven electrons at least one electron comes down. Each one that comes down saves one step and makes
one pair. -/
@[book "der:spn-count-the-price"]
theorem steps_saved_are_pairs_made {d : ℕ} (h4 : 4 ≤ d) (h7 : d ≤ 7) :
    0 < comeDown d ∧ (spreadOut d).2 = (together d).2 + comeDown d ∧
      pairs (together d).1 (together d).2 =
        pairs (spreadOut d).1 (spreadOut d).2 + comeDown d := by
  simp only [comeDown, spreadOut, together, pairs]
  omega

/-- **Derivation (the border lies where the gap equals the price), step 3.** The two fillings of
four to seven electrons differ in cost by $m\,(P - \Delta)$, where `m` electrons come down. Each
pair costs the same price `P`. -/
@[book "der:spn-count-the-price"]
theorem cost_difference {d : ℕ} (h4 : 4 ≤ d) (h7 : d ≤ 7) (gap price : ℝ) :
    cost gap price (together d) - cost gap price (spreadOut d) =
      comeDown d * (price - gap) := by
  obtain ⟨-, h1, h2⟩ := steps_saved_are_pairs_made h4 h7
  simp only [cost]
  rw [h2, h1]
  push_cast
  ring

/-- **Derivation (the border lies where the gap equals the price), step 4.** For four to seven
electrons the low filling is cheaper when, and only when, the gap is larger than the price of a
pair. The high filling is cheaper when, and only when, the gap is smaller. Each pair costs the same
price. -/
@[book "der:spn-count-the-price"]
theorem border_at_the_price {d : ℕ} (h4 : 4 ≤ d) (h7 : d ≤ 7) (gap price : ℝ) :
    (cost gap price (together d) < cost gap price (spreadOut d) ↔ price < gap) ∧
      (cost gap price (spreadOut d) < cost gap price (together d) ↔ gap < price) := by
  have hm : (0 : ℝ) < comeDown d := by exact_mod_cast (steps_saved_are_pairs_made h4 h7).1
  have h := cost_difference h4 h7 gap price
  refine ⟨⟨fun hl => ?_, fun hl => ?_⟩, ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · by_contra hc
    have := mul_nonneg hm.le (sub_nonneg.mpr (not_lt.mp hc))
    linarith
  · have := mul_pos hm (sub_pos.mpr hl)
    linarith
  · by_contra hc
    have := mul_nonneg hm.le (sub_nonneg.mpr (not_lt.mp hc))
    linarith
  · have := mul_pos hm (sub_pos.mpr hl)
    linarith

end Chemistry3.I2
