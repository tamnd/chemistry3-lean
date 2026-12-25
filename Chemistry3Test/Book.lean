/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Chemistry3.Core.Book

/-!
# Tests of the attribute `book`

Each test gives the attribute a label and checks the message with `#guard_msgs`.
-/

namespace Chemistry3Test.BookAttr

open Lean Chemistry3

/-- A label of each kind is accepted. -/
@[book "def:a"] def labelDef : Nat := 0
@[book "thm:energy-conservation"] theorem labelThm : True := trivial
@[book "prop:p2"] theorem labelProp : True := trivial
@[book "lem:a-b-c"] theorem labelLem : True := trivial
@[book "cor:x"] theorem labelCor : True := trivial
@[book "alg:euclid"] def labelAlg : Nat := 1
@[book "exr:spring-period"] theorem labelExr : True := trivial
@[book "law:gravitation"] theorem labelLaw : True := trivial
@[book "mod:point-mass"] theorem labelMod : True := trivial
@[book "der:oscillator-energy"] theorem labelDer : True := trivial

/-- The attribute stores the label. -/
example : True := by
  run_tac do
    let env ← getEnv
    unless bookAttr.getParam? env ``labelThm == some "thm:energy-conservation" do
      throwError "the label of labelThm is lost"
    unless (bookAttr.getParam? env ``Nat.add).isNone do
      throwError "Nat.add has a label"
  trivial

/-- error: `thm:Energy` is not a book label: write `kind:slug`, with a kind of law, mod, def, der, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "thm:Energy"] theorem upperCase : True := trivial

/-- error: `ex:energy` is not a book label: write `kind:slug`, with a kind of law, mod, def, der, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "ex:energy"] theorem unknownKind : True := trivial

/-- error: `thm:` is not a book label: write `kind:slug`, with a kind of law, mod, def, der, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "thm:"] theorem emptySlug : True := trivial

/-- error: `thm:-energy` is not a book label: write `kind:slug`, with a kind of law, mod, def, der, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "thm:-energy"] theorem leadingHyphen : True := trivial

/-- error: `energy-conservation` is not a book label: write `kind:slug`, with a kind of law, mod, def, der, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "energy-conservation"] theorem noKind : True := trivial

end Chemistry3Test.BookAttr

/-- error: only a declaration in the namespace `Chemistry3` can carry `@[book]` -/
#guard_msgs in
@[book "thm:outside"] theorem outsideChemistry3 : True := trivial
