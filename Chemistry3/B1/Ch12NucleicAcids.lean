/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.List.Basic
import Chemistry3.Core

/-!
# B1 Chapter 12: Nucleic Acids

The equal shares of a double chain. That A stands across from T, and G across from C, is an input
here.
-/

namespace Chemistry3.B1

/-- The four bases of DNA. -/
inductive Base
  | A
  | T
  | G
  | C
  deriving DecidableEq

/-- The base that stands across. -/
def Base.partner : Base → Base
  | A => T
  | T => A
  | G => C
  | C => G

/-- The second chain runs the other way, and each base in it is the partner of the one across. -/
def secondChain (s : List Base) : List Base := (s.map Base.partner).reverse

/-- In the second chain a partner stands as often as its base in the first one. -/
theorem count_secondChain (s : List Base) (b : Base) :
    (secondChain s).count b.partner = s.count b := by
  rw [secondChain, List.count_reverse]
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    cases a <;> cases b <;> rfl

/-- **Theorem (equal shares).** The first chain has any order and any length, and the second one has
the partner of each base. Counted over both chains together, there are as many A as T, and as many G
as C. In one of the two chains the numbers may differ. -/
@[book "thm:dna-equal-shares"]
theorem equal_shares (s : List Base) :
    (s ++ secondChain s).count .A = (s ++ secondChain s).count .T ∧
      (s ++ secondChain s).count .G = (s ++ secondChain s).count .C := by
  have hA : (secondChain s).count .T = s.count .A := count_secondChain s .A
  have hT : (secondChain s).count .A = s.count .T := count_secondChain s .T
  have hG : (secondChain s).count .C = s.count .G := count_secondChain s .G
  have hC : (secondChain s).count .G = s.count .C := count_secondChain s .C
  simp only [List.count_append, hA, hT, hG, hC]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

end Chemistry3.B1
