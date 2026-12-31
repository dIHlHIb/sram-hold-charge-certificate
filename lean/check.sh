#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LC_ALL=C LEAN_NUM_THREADS=1
fail() { printf '%s\n' "$*" >&2; exit 1; }

if [ -z "${LEAN:-}" ]; then
  LEAN=lean
fi
"$LEAN" --version | grep 'version 4\.19\.0,' || fail "Lean 4.19.0 required"
[ "$(cat lean-toolchain)" = leanprover/lean4:v4.19.0 ] || fail "Wrong toolchain file"

# Support a Mathlib checkout, a Lake project here, or an existing LEAN_PATH.
if [ -n "${MATHLIB_ROOT:-}" ]; then
  root=$MATHLIB_ROOT
  packages=$root/.lake/packages
elif [ -d .lake/packages/mathlib/.lake/build/lib/lean ]; then
  root=$PWD/.lake/packages/mathlib
  packages=$PWD/.lake/packages
else
  root=
  [ -n "${LEAN_PATH:-}" ] || fail "Set MATHLIB_ROOT or prepare the pinned Lake dependencies (see README)."
fi
if [ -n "$root" ]; then
  [ "$(cat "$root/lean-toolchain")" = leanprover/lean4:v4.19.0 ] || fail "Mathlib toolchain mismatch"
  LEAN_PATH=$root/.lake/build/lib/lean
  for dir in "$packages"/*/.lake/build/lib/lean; do
    if [ -d "$dir" ]; then LEAN_PATH=$LEAN_PATH:$dir; fi
  done
fi

build=$(mktemp -d "${TMPDIR:-/tmp}/hold-lean.XXXXXXXX")
trap 'rm -f "$build"/*.olean "$build"/log; rmdir "$build"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build:$LEAN_PATH"
bad='sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern'
if grep -En "(^|[^[:alnum:]_])($bad)([^[:alnum:]_]|$)" ./*.lean; then
  fail "Forbidden declaration or proof shortcut"
fi
for name in Windows History Evolution Contact Tiles Jumps AC Hold Checker; do
  echo "Checking $name"
  "$LEAN" -j1 -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
"$LEAN" -j1 -DwarningAsError=true Check.lean >"$build/log" || { cat "$build/log"; exit 1; }
cat "$build/log"

# Require exactly one result for each theorem and allow only standard dependencies.
awk '
  FILENAME != ARGV[ARGC-1] {
    if ($1=="theorem") expected["\047Hold." $2 "\047"]=1
    if ($1=="@[simp]" && $2=="theorem") expected["\047Hold." $3 "\047"]=1
    next
  }
  {
    if (!($1 in expected)) exit 1
    delete expected[$1]
    n++
    sub(/^[^ ]+ /, "")
    if ($0=="does not depend on any axioms") next
    if ($0 !~ /^depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/) exit 1
  }
  END {
    if (!n) exit 1
    for (name in expected) {print "Missing audit for " name; exit 1}
    print "Checked " n " theorem dependencies."
  }
' ./*.lean "$build/log" || fail "Unexpected or missing axiom report"
echo PASS
