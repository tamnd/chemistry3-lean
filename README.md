# chemistry3-lean

chemistry3-lean is the Lean 4 source of Chemistry 3.0, an open handbook of all of chemistry for self-learners. It builds on Mathlib and Physlib. A Lean box of the handbook ties a step of a derivation, a property of a model or the dimensions of a formula to a Lean declaration here. Lean checks the mathematics, not that a model fits nature. The handbook is in [tamnd/chemistry3-handbook](https://github.com/tamnd/chemistry3-handbook).

## Versions

| Part | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (file `lean-toolchain`) |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (files `lakefile.toml` and `lake-manifest.json`) |
| Physlib | tag `v4.36.0`, commit `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2` (files `lakefile.toml` and `lake-manifest.json`) |

The Lean toolchain and the Mathlib pin are the same as in [tamnd/math3-lean](https://github.com/tamnd/math3-lean), so that a theorem of Math 3.0 and its use in Chemistry 3.0 refer to the same name. The pins move when math3-lean moves, in one pull request. [Physlib](https://github.com/leanprover-community/physlib) (formerly HepLean, then PhysLean) has a tag for each Lean release, and its tag `v4.36.0` pins the same Mathlib commit. Do not run `lake update` outside such a bump: it moves all dependencies at once.

## Layout

The package is `Chemistry3`. It has one library for Core and one library for each volume that has Lean.

| Library | Modules | Namespace | What it holds |
| --- | --- | --- | --- |
| `Chemistry3Core` | `Chemistry3.Core`, `Chemistry3/Core/` | `Chemistry3` | What two or more volumes need. It imports only Lean, Mathlib and Physlib. |
| `A1` | `Chemistry3.A1`, `Chemistry3/A1/` | `Chemistry3.A1` | A1 Quantitative Analysis, one file for each chapter with Lean boxes |
| `B1` | `Chemistry3.B1`, `Chemistry3/B1/` | `Chemistry3.B1` | B1 Biochemistry, one file for each chapter with Lean boxes |
| `E2` | `Chemistry3.E2`, `Chemistry3/E2/` | `Chemistry3.E2` | E2 Environmental Chemistry, one file for each chapter with Lean boxes |
| `F1` | `Chemistry3.F1`, `Chemistry3/F1/` | `Chemistry3.F1` | F1 Mathematics for Chemists, one file for each chapter with Lean boxes |
| `F2` | `Chemistry3.F2`, `Chemistry3/F2/` | `Chemistry3.F2` | F2 Laboratory Practice and Safety, one file for each chapter with Lean boxes |
| `F3` | `Chemistry3.F3`, `Chemistry3/F3/` | `Chemistry3.F3` | F3 Measurement and Statistics for Chemists, one file for each chapter with Lean boxes |
| `F4` | `Chemistry3.F4`, `Chemistry3/F4/` | `Chemistry3.F4` | F4 The Language of Chemistry: Names, Formulas and Structures, one file for each chapter with Lean boxes |
| `F7` | `Chemistry3.F7`, `Chemistry3/F7/` | `Chemistry3.F7` | F7 Symmetry and Group Theory in Chemistry, one file for each chapter with Lean boxes |
| `I2` | `Chemistry3.I2`, `Chemistry3/I2/` | `Chemistry3.I2` | I2 Coordination Chemistry, one file for each chapter with Lean boxes |
| `O1` | `Chemistry3.O1`, `Chemistry3/O1/` | `Chemistry3.O1` | O1 Organic Chemistry I, one file for each chapter with Lean boxes |
| `P1` | `Chemistry3.P1`, `Chemistry3/P1/` | `Chemistry3.P1` | P1 General Chemistry: The Structure of Matter, one file for each chapter with Lean boxes |
| `P2` | `Chemistry3.P2`, `Chemistry3/P2/` | `Chemistry3.P2` | P2 General Chemistry: Reactions and Energy, one file for each chapter with Lean boxes |
| `P3` | `Chemistry3.P3`, `Chemistry3/P3/` | `Chemistry3.P3` | P3 Chemical Thermodynamics, one file for each chapter with Lean boxes |
| `P7` | `Chemistry3.P7`, `Chemistry3/P7/` | `Chemistry3.P7` | P7 Electrochemistry, one file for each chapter with Lean boxes |
| `S13` | `Chemistry3.S13`, `Chemistry3/S13/` | `Chemistry3.S13` | S13 Atoms and the Periodic Table, one file for each chapter with Lean boxes |
| `T1` | `Chemistry3.T1`, `Chemistry3/T1/` | `Chemistry3.T1` | T1 Chemical Engineering Principles, one file for each chapter with Lean boxes |
| `Chemistry3Test` | `Chemistry3Test`, `Chemistry3Test/` | `Chemistry3Test` | The tests: the attribute `book`, the golden fixture of `bookexport`, and a tie to Physlib |

`volumes.json` lists all 248 volumes of the roadmap of the handbook, with their shelf, level and prerequisites. A volume gets its library `Chemistry3.<code>` (folder `Chemistry3/<code>/`, namespace `Chemistry3.<code>`) with its first chapter. A volume imports only Mathlib, Physlib, `Chemistry3.Core` and the volumes that the roadmap names as its prerequisites. The libraries `Exercises` and `Solutions` come with the first volume that has exercises, as in math3-lean.

## Build

Lean builds in the CI of GitHub or on a server, and never on a laptop. Get the compiled Mathlib from the Mathlib cache first. Without the cache, Lake builds Mathlib from source, and that takes hours.

```sh
lake exe cache get
lake build
```

Physlib has a build cache for its own repository only. As a dependency, Lake builds the Physlib modules that the package imports, from source. So import only the narrow Physlib modules that a file needs, never `Physlib` as a whole. To run all checks in order, as CI does, run `scripts/ci.sh`.

## The link to the book

A declaration that states something from the book carries the attribute `book` with the label of the book:

```lean
/-- **Proposition (work and kinetic energy).** Work, a force times a distance, has the dimension
of kinetic energy, a mass times the square of a speed: $(M L T^{-2}) L = M (L T^{-1})^2$. -/
@[book "prop:work-energy-dimension"]
theorem work_dimension_eq_kineticEnergy_dimension :
    (M𝓭 * L𝓭 / T𝓭 ^ 2) * L𝓭 = M𝓭 * (L𝓭 / T𝓭) ^ 2 := by
  ...
```

A label has the form `kind:slug`. The kind is one of `law`, `mod`, `def`, `der`, `thm`, `prop`, `lem`, `cor`, `alg` and `exr` (the label prefixes of the handbook for the blocks that can have a tie), and the slug has lower case letters, digits and hyphens. The attribute rejects any other form when the file is built. Only a declaration in the namespace `Chemistry3` (or `Chemistry3Test`) can carry the attribute.

`lake exe bookexport` writes `book.json`. It has one entry for each tied declaration: the name, the label, the kind, the library and the volume, the module, the file and the lines, the statement as Lean prints it, the docstring, the axioms that the proof uses, and whether the proof is complete. It also gives the pins of Lean, Mathlib and Physlib. The file has no time stamp, so the same commit always gives the same file. The handbook reads it to put a Lean mark after each statement with a Lean box. `lake exe bookexport --out FILE MODULE ...` writes the entries of other modules to another file. The golden tests use this on `Chemistry3Test.Fixture` and on `Chemistry3Test.Physlib`, the tie above. Each release has the `book.json` of its tag as an asset: run `lake exe bookexport` on a clean checkout of the tag, so that `commit` is the commit of the tag and `dirty` is false. The handbook copies this file to `lean/book.json` and pins the same commit in `EDITION`.

## The checks

`scripts/ci.sh` runs these checks: `checkimports` before the build, and `checkaxioms` after it. Each one also runs on files that must fail, so that a check that stops working is seen at once.

`lake exe checkimports` reads the imports of each file, before any build, and compares them with the graph of volumes in `volumes.json`. A volume may import Lean, Std, Batteries, Mathlib and Physlib (narrow modules, never `Mathlib`, `Physlib` or `QuantumInfo` as a whole, and never `PhyslibAlpha`, which is work in progress), `Chemistry3.Core`, its own modules, and the volumes that it requires, directly or through other volumes. So P4 requires P2 and F1, P2 requires P1, and a file of P4 may import P1 but not A1. Core imports no volume. Each folder under `Chemistry3` is Core, `Exercises`, `Solutions` or a volume. The program also checks `volumes.json` itself (known shelves, known prerequisites, no cycle), and that each volume with a library block in `lakefile.toml` has a root file that imports each module of its folder. A volume with no library block has no folder.

`lake exe checkaxioms` imports the libraries and collects the axioms of each declaration of the package. It fails when a declaration uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` leaves the axiom `sorryAx`, so it fails too. The one exception is a stub in `Exercises`, which may use `sorryAx` if it carries no label.

Before the build, `scripts/ci.sh` also scans the text. It fails on an em dash or an en dash, and on `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by` and `@[extern]` in the main libraries and in `Solutions`.

## Continuous integration

The workflow `.github/workflows/ci.yml` runs `scripts/ci.sh` on a GitHub-hosted runner with the Mathlib cache and a cache of the Physlib build. The repository is public, so no job runs on a self-hosted machine. "Proved in Lean" is said of a release only after this script has built every file on a clean machine at the commit of the release, and `checkaxioms` has looked at the axioms.

## License

Apache 2.0, as Mathlib and Physlib. See [LICENSE](LICENSE).
