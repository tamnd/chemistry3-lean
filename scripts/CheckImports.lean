/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Elab.ParseImportsFast
import Lean.Data.Json
import Chemistry3.Core.Book

/-!
# lake exe checkimports

Checks the imports of each file of the package against the graph of volumes in `volumes.json`.

```
lake exe checkimports [--root DIR]
```

The program reads the source text, not the compiled files, so it runs in a second and before any
build. The rules:

* a file of `Chemistry3.Core` imports only Lean, Std, Batteries, Mathlib, Physlib and other files of
  `Chemistry3.Core`;
* a file of volume `V` imports Lean, Std, Batteries, Mathlib, Physlib, `Chemistry3.Core`, modules of
  `V`, and modules of each volume in the transitive closure of the prerequisites of `V`;
* a file of `Chemistry3.Exercises.V` imports what `V` may import, `V` itself, and exercises of `V`;
* a file of `Chemistry3.Solutions.V` imports what `Chemistry3.Exercises.V` may import, and solutions
  of `V`;
* Physlib means the parts `Physlib` and `QuantumInfo`, never `PhyslibAlpha`, which is work in
  progress;
* no file imports `Mathlib`, `Physlib` or `QuantumInfo` as a whole, and no main library imports
  `Exercises` or `Solutions`;
* each folder under `Chemistry3` is `Core`, `Exercises`, `Solutions` or a volume of `volumes.json`.

It also checks `volumes.json` itself. Each volume has a known shelf, a code that starts with the
letter of the shelf, and prerequisites that are volumes of the file, and the graph has no cycle.
The file lists all volumes of the roadmap, also those with no Lean yet. A volume has a library when
`lakefile.toml` has a library block for it. Then it also has a root file and a folder, and the root
file imports each module of the folder. A volume with no library block has no folder and no root
file. Once `lakefile.toml` has a block for `Exercises` or `Solutions`, or the folder of one of them
exists, both have the same checks.

`--root DIR` checks the tree `DIR/Chemistry3` in place of `Chemistry3`; the tests use it on files that
must fail. `volumes.json` and `lakefile.toml` are read from the current folder in both cases.
-/

open Lean System Chemistry3

/-- One shelf of `volumes.json`. -/
structure Shelf where
  code : String
  title : String
  deriving FromJson

/-- One volume of `volumes.json`. -/
structure Volume where
  code : String
  title : String
  shelf : String
  level : String
  year : Option Nat := none
  requires : Array String
  deriving FromJson

/-- The file `volumes.json`. -/
structure Volumes where
  shelves : Array Shelf
  volumes : Array Volume
  deriving FromJson

/-- The transitive closure of the prerequisites of `v`, without `v`, or the cycle through `v`. -/
partial def closure (vols : Array Volume) (v : String) : Except String (List String) :=
  go [v] v
where
  go (path : List String) (w : String) : Except String (List String) := do
    let direct := (vols.find? (·.code == w)).map (·.requires.toList) |>.getD []
    let mut acc := []
    for u in direct do
      if path.contains u then throw s!"cycle {" -> ".intercalate (path.reverse ++ [u])}"
      acc := acc ++ u :: (← go (path ++ [u]) u)
    return acc.eraseDups

/-- The first part of the module names that every library may import. -/
def outside : List Name := [`Init, `Lean, `Std, `Batteries, `Mathlib, `Physlib, `QuantumInfo]

/-- The libraries that no file imports as a whole. -/
def wholeLibraries : List Name := [`Mathlib, `Physlib, `QuantumInfo]

/-- `none` when the file of module `src` may import `imp`, or the reason why not. -/
def check (vols : Array Volume) (src imp : Name) : Option String :=
  if wholeLibraries.contains imp then some s!"import the narrow {imp} modules, not `{imp}`" else
  match Book.placeOf src, Book.placeOf imp with
  | none, _ => none
  | some ("Chemistry3Test", _), _ => none
  | _, none =>
    if imp.getRoot == `PhyslibAlpha then some "PhyslibAlpha is work in progress: use Physlib"
    else if outside.contains imp.getRoot then none
    else some s!"{imp.getRoot} is not Lean, Std, Batteries, Mathlib or Physlib"
  | some ("Chemistry3Core", _), some ("Chemistry3Core", _) => none
  | some ("Chemistry3Core", _), some _ =>
    some "Chemistry3.Core imports only Lean, Std, Batteries, Mathlib and Physlib"
  | _, some ("Chemistry3Core", _) => none
  | _, some ("Chemistry3Test", _) => some "no library imports the tests"
  | some (lib, v), some (lib', w) =>
    let mainLib := lib != "Exercises" && lib != "Solutions"
    let mainImp := lib' != "Exercises" && lib' != "Solutions"
    if mainLib && !mainImp then
      some "a main library does not import Exercises or Solutions"
    else if mainImp then
      -- a module of volume `w`: allowed for `v` itself and for the closure of `v`
      if v == w || ((closure vols v).toOption.getD []).contains w then none
      else if v.isEmpty then
        some s!"the root of {lib} imports only the modules of {lib}"
      else some s!"{v} does not require {w} in volumes.json"
    else if lib' == lib && (v == w || v.isEmpty) then none
    else if lib == "Solutions" && lib' == "Exercises" && v == w then none
    else some s!"{lib} of {v} does not import {lib'} of {w}"

/-- `none` when the module `m` is in a known place: Core, the tests, `Exercises` or `Solutions`
of a volume, or a volume of `volumes.json`. Otherwise the reason why not. -/
def checkPlace (vols : Array Volume) (m : Name) : Option String :=
  match Book.placeOf m with
  | none => some "not a module of Chemistry3"
  | some (_, "") => none
  | some (_, v) =>
    if vols.any (·.code == v) then none else some s!"{v} is not a volume of volumes.json"

/-- The module name of a path such as `Chemistry3/P2/Ch05HowFast.lean`, relative to its root. -/
def moduleOf (p : FilePath) : Name :=
  (p.withExtension "").components.foldl Name.str .anonymous

/-- The Lean files under `dir`, sorted, with paths relative to `root`. -/
def leanFiles (root : FilePath) (dir : FilePath) : IO (Array FilePath) := do
  if !(← (root / dir).isDir) then return #[]
  let files ← (root / dir).walkDir
  let files := files.filter (·.extension == some "lean")
  let rel := files.filterMap fun p =>
    (p.toString.dropPrefix? (root.toString ++ "/")).map (FilePath.mk ·.toString)
  return rel.qsort (·.toString < ·.toString)

/-- The direct imports of a Lean file. -/
def importsOf (path : FilePath) : IO (Array Name) := do
  let header ← parseImports' (← IO.FS.readFile path) path.toString
  return header.imports.map (·.module)

/-- Whether `lakefile.toml` has a library block with the name `lib`. -/
def hasLibrary (lakefile lib : String) : Bool :=
  (lakefile.splitOn s!"name = \"{lib}\"").length == 2

/-- The problems of the library `lib`: its block in `lakefile.toml`, its root file, and the
imports of each module of its folder by the root file. -/
def checkLibrary (lakefile lib : String) : IO Nat := do
  let mut bad := 0
  unless hasLibrary lakefile lib do
    IO.println s!"lakefile.toml: no lean_lib block for {lib}"
    bad := bad + 1
  let rootFile : FilePath := "Chemistry3" / s!"{lib}.lean"
  unless ← rootFile.pathExists do
    IO.println s!"{rootFile}: the root file of {lib} is missing"
    return bad + 1
  let rootImports ← importsOf rootFile
  let modules ← leanFiles "." ("Chemistry3" / lib)
  if modules.isEmpty then
    IO.println s!"Chemistry3/{lib}: the folder of {lib} has no module"
    bad := bad + 1
  for m in modules do
    unless rootImports.contains (moduleOf m) do
      IO.println s!"{rootFile}: does not import {moduleOf m}"
      bad := bad + 1
  return bad

def main (args : List String) : IO UInt32 := do
  let root : FilePath ← match args with
    | [] => pure "."
    | ["--root", d] => pure d
    | _ => do
      IO.eprintln "usage: lake exe checkimports [--root DIR]"
      return 2
  let file ← IO.ofExcept <|
    Json.parse (← IO.FS.readFile "volumes.json") >>= fromJson? (α := Volumes)
  let vols := file.volumes
  let lakefile ← IO.FS.readFile "lakefile.toml"
  let mut bad := 0
  -- the shelves and the graph of volumes
  for vol in vols do
    unless file.shelves.any (·.code == vol.shelf) do
      IO.println s!"volumes.json: {vol.code} has the unknown shelf {vol.shelf}"
      bad := bad + 1
    let num := vol.code.toList.drop vol.shelf.length
    unless vol.code.startsWith vol.shelf && !num.isEmpty && num.all Char.isDigit do
      IO.println s!"volumes.json: the code {vol.code} is not the shelf {vol.shelf} and a number"
      bad := bad + 1
    if (vols.filter (·.code == vol.code)).size > 1 then
      IO.println s!"volumes.json: {vol.code} is listed twice"
      bad := bad + 1
    if let .error e := closure vols vol.code then
      IO.println s!"volumes.json: {e}"
      bad := bad + 1
    for r in vol.requires do
      unless vols.any (·.code == r) do
        IO.println s!"volumes.json: {vol.code} requires {r}, which is not a volume of the file"
        bad := bad + 1
  -- the files of each volume: a library block, a root file and a folder, or none of them
  let mut libs := 0
  if root == "." then
    for vol in vols do
      if hasLibrary lakefile vol.code then
        libs := libs + 1
        bad := bad + (← checkLibrary lakefile vol.code)
      else
        let rootFile : FilePath := "Chemistry3" / s!"{vol.code}.lean"
        let folder : FilePath := "Chemistry3" / vol.code
        if (← rootFile.pathExists) || (← folder.pathExists) then
          IO.println s!"{folder}: files of {vol.code}, but no lean_lib block in lakefile.toml"
          bad := bad + 1
    let problems := ["Exercises", "Solutions"]
    let mut hasProblems := problems.any (hasLibrary lakefile)
    for lib in problems do
      if ← (("Chemistry3" : FilePath) / lib).pathExists then hasProblems := true
    if hasProblems then
      for lib in problems do
        bad := bad + (← checkLibrary lakefile lib)
  -- the place and the imports of each file
  let mut files := 0
  for p in ← leanFiles root "Chemistry3" do
    files := files + 1
    if let some why := checkPlace vols (moduleOf p) then
      IO.println s!"{p}: {why}"
      bad := bad + 1
    for imp in ← importsOf (root / p) do
      if let some why := check vols (moduleOf p) imp then
        IO.println s!"{p}: import {imp}: {why}"
        bad := bad + 1
  IO.println s!"checkimports: {vols.size} volume(s), {libs} with a library, {files} file(s) \
    checked, {bad} problem(s)"
  return if bad == 0 then 0 else 1
