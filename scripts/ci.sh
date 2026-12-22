#!/bin/sh
# Run the checks of chemistry3-lean in order: the Mathlib cache, the build, then each check.
# Usage: scripts/ci.sh
# Lean does not run on macOS here: run this script on server3 or server4, or in CI.
set -eu
cd "$(dirname "$0")/.."
if [ "$(uname -s)" = "Darwin" ]; then
  echo "ci.sh: run this script on server3 or server4, not on a Mac" >&2
  exit 2
fi
mkdir -p build
# bookexport and checkaxioms load the .olean files of the package from .lake/build. With the
# artifact cache of Lake on, a build may leave them out of .lake/build, so turn the cache off.
export LAKE_ARTIFACT_CACHE=false

# The volumes with a library. Add the code of a volume here with its first chapter.
volumes="F1 F2 F3 F4 P1 P2"

step() { printf '\n== %s\n' "$1"; }
timed() {
  t0=$(date +%s)
  "$@"
  printf '%s\t%s\n' "$*" "$(( $(date +%s) - t0 ))" >> build/times.tsv
}
: > build/times.tsv
has_lib() { grep -q "^name = \"$1\"" lakefile.toml; }

step "text: no dash, and no escape hatch in the main libraries and Solutions"
if grep -rnP '[\x{2013}\x{2014}]' Chemistry3 Chemistry3Test scripts tests; then
  echo "an em dash or an en dash" >&2
  exit 1
fi
libs=""
for p in Chemistry3/Core Chemistry3/Core.lean Chemistry3/Solutions Chemistry3/Solutions.lean; do
  if [ -e "$p" ]; then libs="$libs $p"; fi
done
for v in $volumes; do libs="$libs Chemistry3/$v Chemistry3/$v.lean"; done
# shellcheck disable=SC2086
if grep -rnE '\bsorry\b|\badmit\b|^\s*(private |protected )?(axiom|opaque) |native_decide|decide \+native|implemented_by|@\[extern' $libs \
    | grep -vE ':[0-9]+:\s*(--|/-)'; then
  echo "an escape hatch in a main library or in Solutions" >&2
  exit 1
fi

step "Mathlib cache"
timed lake exe cache get

step "imports: the graph of volumes"
timed lake build checkimports
lake exe checkimports
lake exe checkimports --root tests/checkimports/good
if lake exe checkimports --root tests/checkimports/bad > build/checkimports-bad.log; then
  echo "checkimports passed the files that break the rules" >&2
  exit 1
fi
grep -q " 11 problem(s)" build/checkimports-bad.log || { cat build/checkimports-bad.log; exit 1; }

step "TEMPORARY: build all, do not stop"
lake build --wfail Chemistry3Core F1 F2 F3 F4 P1 P2

step "build the main libraries"
timed lake build --wfail Chemistry3Core
for v in $volumes; do
  timed lake build --wfail "$v"
done

# Exercises and Solutions come with the first volume that has exercises.
if has_lib Exercises; then
  step "exercises and solutions"
  # Exercises builds without --wfail: its only allowed warnings are the sorry warnings of the stubs.
  timed lake build Exercises > build/exercises.log 2>&1 || { cat build/exercises.log; exit 1; }
  if grep -i "warning" build/exercises.log | grep -v "declaration uses .sorry."; then
    echo "Exercises has a warning that is not a sorry warning" >&2
    exit 1
  fi
  # Solutions imports the statements of Exercises, so Lake shows the sorry warnings of those files
  # again, and --wfail would fail on them. Any other warning fails the step.
  timed lake build Solutions > build/solutions.log 2>&1 || { cat build/solutions.log; exit 1; }
  if grep -i "warning" build/solutions.log | grep -v "Chemistry3/Exercises/.*declaration uses .sorry."; then
    echo "Solutions has a warning of its own" >&2
    exit 1
  fi
fi

step "tests: the attribute book, the golden files of bookexport, and the tie to Physlib"
timed lake test
timed lake build bookexport
lake exe bookexport --no-git --out build/fixture.json Chemistry3Test.Fixture
diff -u tests/golden/fixture.json build/fixture.json
lake exe bookexport --no-git --out build/physlib.json Chemistry3Test.Physlib
diff -u tests/golden/physlib.json build/physlib.json

step "axioms and sorry"
timed lake build checkaxioms
timed lake exe checkaxioms
lake exe checkaxioms Chemistry3Test.Physlib
if lake exe checkaxioms Chemistry3Test.Fixture > build/checkaxioms-bad.log; then
  echo "checkaxioms passed the fixture, which uses sorry and an axiom" >&2
  exit 1
fi
grep -q ", 3 use an axiom" build/checkaxioms-bad.log || { cat build/checkaxioms-bad.log; exit 1; }

step "book.json"
timed lake exe bookexport --out build/book.json

step "times (seconds)"
cat build/times.tsv
echo "ci.sh: all checks pass"
