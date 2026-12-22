# Changelog

All notable changes to chemistry3-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

## [0.0.1] - 2026-12-22

### Added

- The package `Chemistry3` on Lean, Mathlib and Physlib v4.36.0, with the library `Chemistry3Core` and the attribute `book`, which ties a declaration to a label of the handbook.
- `lake exe bookexport`, which writes `book.json`, and the checks `checkimports` and `checkaxioms`, each with files that it must reject.
- `volumes.json`, the 248 volumes of the roadmap with their shelves, levels and prerequisites.
- The layout, the checks and the programs come from physics3-lean, which has the same author and licence.
