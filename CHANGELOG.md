# Changelog

All notable changes to chemistry3-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

### Added

- The library `P2`, General Chemistry: Reactions and Energy, the first volume with Lean boxes.
- P2 chapter 6: the rate law `d[A]/dt = -k [A]ⁿ` of one substance and the uniqueness of its solution, the first-order law `[A] = c₀ exp(-k t)` with its half-life `ln 2 / k`, the second-order law `[A] = c₀ / (1 + k c₀ t)` with its half-life `1 / (k [A])`, and the straight lines of `ln [A]` and of `1 / [A]` against the time.
- P2 chapter 6, second part: the zero-order law and its half-life, bounds for the time of the switch in the vitamin C clock, the part `exp(-Ea / (R T))` of the meetings with enough energy, the straight line of `ln k` against `1 / T`, the activation energy from two temperatures, two steps in a row with a slow first step, and a fast equilibrium before a slow step.
- P2 chapter 6: the docstrings say which substance each rate constant belongs to. The label `law:fas-half-life` is now on `firstOrder_half_life`, which has the rate law as its assumption.
- P2 chapter 1, second part: the extent of reaction keeps the atoms and the charge, the species that runs out first sets the largest extent, and the equation of the ethanol flame.
- P2 chapter 8: the four facts of a weak acid are one cubic equation, this equation has one positive solution, and the relative error of the short formula `h = √(Ka c)` lies between two bounds.
- P2 chapter 11: the voltage of a cell is zero when, and only when, the mixture is at equilibrium.
- P2 chapter 1: an equation is balanced when, and only when, its vector of whole numbers is in the kernel of the composition matrix (atoms and charge), a kernel of rank 1 gives one set of smallest whole numbers, and the equation of the slow step of the vitamin C clock.

## [0.1.0] - 2026-12-22

### Changed

- CI downloads the elan installer to the temporary folder of the runner, at a fixed commit. The checkout stays clean, so `build/book.json` of a CI run has `dirty` false, and CI checks this.

## [0.0.1] - 2026-12-22

### Added

- The package `Chemistry3` on Lean, Mathlib and Physlib v4.36.0, with the library `Chemistry3Core` and the attribute `book`, which ties a declaration to a label of the handbook.
- `lake exe bookexport`, which writes `book.json`, and the checks `checkimports` and `checkaxioms`, each with files that it must reject.
- `volumes.json`, the 248 volumes of the roadmap with their shelves, levels and prerequisites.
- The layout, the checks and the programs come from physics3-lean, which has the same author and licence.
