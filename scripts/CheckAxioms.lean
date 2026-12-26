/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Util.CollectAxioms
import Chemistry3.Core.Book

/-!
# lake exe checkaxioms

Checks the axioms of the declarations of the package.

```
lake exe checkaxioms [MODULE ...]
```

The program imports the modules, by default the root module of each library of the package, and
collects the axioms of each declaration of the package. It fails when a declaration uses an axiom
beyond `propext`, `Classical.choice` and `Quot.sound`. The axiom `sorryAx` (the trace of `sorry`)
is allowed only in the library `Exercises`, and there only in a declaration without `@[book]`:
an exercise carries its statement, and the stub that holds `sorry` carries no label. A
declaration of Mathlib or Physlib is not checked itself, but its axioms count for each
declaration of the package that uses it.
-/

open Lean Chemistry3

/-- The root modules that `checkaxioms` imports when the command line names none. -/
def defaultRoots : List Name :=
  [`Chemistry3.Core, `Chemistry3.A1, `Chemistry3.B1, `Chemistry3.E2, `Chemistry3.F1,
    `Chemistry3.F2, `Chemistry3.F3, `Chemistry3.F4, `Chemistry3.F7, `Chemistry3.I2,
    `Chemistry3.O1, `Chemistry3.P1, `Chemistry3.P2, `Chemistry3.P3, `Chemistry3.P7,
    `Chemistry3.S13, `Chemistry3.T1]

/-- The axioms that `n` may use: the standard ones, and `sorryAx` for an untied declaration of
`Exercises`. -/
def allowed (lib : String) (tied : Bool) (a : Name) : Bool :=
  Book.standardAxioms.contains a || (a == ``sorryAx && lib == "Exercises" && !tied)

unsafe def main (args : List String) : IO UInt32 := do
  if args.any (·.startsWith "-") then
    IO.eprintln "usage: lake exe checkaxioms [MODULE ...]"
    return 2
  let roots := if args.isEmpty then defaultRoots else args.map String.toName
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map ({ module := · })) {} (loadExts := true)
  let decls := env.constants.fold (init := #[]) fun acc n _ =>
    match Book.moduleOf? env n >>= Book.placeOf with
    | some (lib, _) => acc.push (n, lib)
    | none => acc
  let decls := decls.qsort fun a b => Name.lt a.1 b.1
  let ctx : Core.Context := { fileName := "<checkaxioms>", fileMap := default, maxHeartbeats := 0 }
  let offenders : CoreM (Array (Name × String × Array Name)) :=
    decls.filterMapM fun (n, lib) => do
      let tied := (bookAttr.getParam? env n).isSome
      let axioms := (← collectAxioms n).qsort Name.lt
      let extra := axioms.filter (!allowed lib tied ·)
      return if extra.isEmpty then none else some (n, lib, extra)
  let (bad, _) ← offenders.toIO ctx { env }
  for (n, lib, extra) in bad do
    IO.println s!"{n} ({lib}) uses {extra.toList}"
  IO.println s!"checkaxioms: {decls.size} declaration(s) checked, {bad.size} use an axiom that \
    is not allowed"
  return if bad.isEmpty then 0 else 1
