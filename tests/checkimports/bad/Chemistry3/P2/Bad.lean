/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib
import Physlib
import PhyslibAlpha.Basic
import Chemistry3.P4.Basic
import Chemistry3.A1.Basic
import Chemistry3.Exercises.P2.Ch05HowFast

/-!
# A file that checkimports must reject

P2 imports the whole of Mathlib, the whole of Physlib, a module of PhyslibAlpha, the volume P4
that needs P2, the volume A1 that P2 does not require, and an exercise file. Each import breaks a
rule, so `checkimports` reports six problems.
-/
