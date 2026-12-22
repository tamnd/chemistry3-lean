/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Function.Basic
import Physlib.Units.Dimension
import QuantumInfo.ClassicalInfo.Prob
import Chemistry3.Core
import Chemistry3.P2.Basic
import Chemistry3.F1.Basic
import Chemistry3.P1.Basic
import Chemistry3.S18.Basic

/-!
# A file that checkimports must accept

P4 requires P2 and F1, P2 requires P1, and P1 requires S18, so P1 and S18 are in the closure of P4
and P4 may import them. A volume may import narrow modules of Physlib and QuantumInfo.
-/
