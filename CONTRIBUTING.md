# Contributing to chemistry3-lean

## Where Lean runs

Lean builds on server3 or server4, in `~/chemistry3/chemistry3-lean`. Run `lake exe cache get` before the first build, then `lake build` or `scripts/ci.sh`. Edit the files where you like, but build and check them on a server.

## One chapter, one pull request

1. Make a branch for the chapter, for example `p2/ch06-how-fast`.
2. Add the chapter file `Chemistry3/<code>/ChNN<Slug>.lean`, for example `Chemistry3/P2/Ch06HowFast.lean` for the folder `06-how-fast` of the handbook. Import it in the root file of the volume, for example `Chemistry3/P2.lean`.
3. Put each declaration in the namespace of the volume, for example `Chemistry3.P2`, in the order of the chapter.
4. Give each declaration of the book a docstring that quotes the statement of the book, and the attribute `@[book "label"]` with the label of the book.
5. When Physlib or Mathlib already has the statement, cite it: tie a short theorem that uses the Physlib or Mathlib name, and do not prove it again.
6. Run `scripts/ci.sh` on server3 or server4. Put the host, the commit and the last lines of its output in the pull request.

## A new volume

`volumes.json` already lists each volume of the roadmap. A new library needs a line in four places, in the same pull request as its first chapter:

- a `[[lean_lib]]` block in `lakefile.toml`, and its name in `defaultTargets`;
- its code in the variable `volumes` in `scripts/ci.sh`;
- its root module in `defaultRoots` in `scripts/CheckAxioms.lean`;
- its root module in `defaultRoots` in `scripts/BookExport.lean`.

Without the last three, `ci.sh` does not build the volume with `--wfail`, `checkaxioms` does not check its declarations, and `book.json` leaves out its ties. Also add the volume to the table in the README. The first volume with exercises also adds the libraries `Exercises` and `Solutions`, as in math3-lean, and their root modules in `defaultRoots`.

## Rules

- Follow the Mathlib naming conventions and the Mathlib style. Lines have at most 100 characters.
- Import the narrow Mathlib and Physlib modules that a file needs, never `Mathlib` or `Physlib` as a whole. Do not import `PhyslibAlpha`.
- A volume imports only Mathlib, Physlib, `Chemistry3.Core` and the volumes that are its prerequisites.
- The main libraries have no `sorry` and use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. A statement without a proof is a `def` of type `Prop`, never an `axiom` and never a `sorry`.
- A Lean box checks mathematics. Its docstring says what is checked and what is assumed, and never says that Lean checked a fact of nature.
- Write in plain technical English: short sentences, active voice, no em dash and no en dash.

## Pull requests

Each pull request has the labels that fit (`kind/lean`, `vol/P2` and so on) and the milestone of its release. Its body starts with "Part of tamnd/chemistry3-handbook#N." (or "Closes #N." for an issue of this repository), then has the sections "Changes" and "Checks". The checks section names the commands, their results and the host.
