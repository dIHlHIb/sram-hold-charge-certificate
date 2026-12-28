#!/bin/sh
# usage: [MATHLIB_ROOT=<built Mathlib 4.19.0>] ./check.sh <45nm HP model card> [--all]
#
# default: proves the 0.56 V +-30 mV and 1 V +-30 mV rows, audits both with the
#          separate program in audit/, and shows that B raised by 1% is refused.
# --all:   the same for the other six rows of the table afterwards.
# Lean:    with MATHLIB_ROOT set, the proofs in lean/ are checked at the end
#          (needs Lean 4.19.0 on PATH, or named by LEAN). Otherwise SKIPPED.
#
# CXX selects the compiler (default c++). Output also goes to build/check.log.
set -eu

usage() {
    echo "usage: ./check.sh <45nm HP model card> [--all]" >&2
    echo "The card is not part of this repository; see README.md, 'Run it'." >&2
    exit 2
}
[ $# -ge 1 ] && [ $# -le 2 ] || usage
[ -f "$1" ] || usage
all=0
if [ $# -eq 2 ]; then [ "$2" = "--all" ] || usage; all=1; fi
card=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
mathlib=
if [ -n "${MATHLIB_ROOT:-}" ]; then
    mathlib=$(cd "$MATHLIB_ROOT" && pwd) || { echo "MATHLIB_ROOT is not a directory" >&2; exit 2; }
fi
cd "$(dirname "$0")"
CXX=${CXX:-c++}
FLAGS="-std=c++17 -O2 -ffp-contract=off -fno-fast-math"

mkdir -p build
: > build/check.log
say() { echo "$*" | tee -a build/check.log; }
start=$(date +%s)

say "building with $CXX"
$CXX $FLAGS src/card.cpp -o build/card
build/card "$card" build/params.inc > build/card.log || { say "FAILED: card refused"; exit 1; }
say "$(cat build/card.log)"
$CXX $FLAGS -Isrc -Ibuild src/check.cpp -o build/check
$CXX $FLAGS audit/audit.cpp -o build/audit

# Face decay rates, 1/ps.
FINE=".015 .023 .035 .05 .073 .108 .15 .22 .32"
ONEV=".14 .21 .27 .35 .46 .65"

failed=0
proved=0
# row supply_mV offset_mV B_fC step_V grid_lo grid_hi directions links rates...
row() {
    tag=build/v$1_o$2
    out=build/row_$1_$2.log
    mv_=$1 off=$2 b=$3 step=$4 lo=$5 hi=$6 dirs=$7 links=$8
    shift 8
    say ""
    status=0
    build/check "$mv_" "$off" "$b" "$step" "$lo" "$hi" "$dirs" "$links" "$tag" "$@" > "$out" 2>&1 || status=$?
    grep -E '^(row|DC|grid [0-9]|certificate|PROVED|NOT|B raised)' "$out" | tee -a build/check.log
    [ $status -eq 0 ] || { say "FAILED: row $mv_ mV +-$off mV, status $status (see $out)"; failed=1; return 0; }
    status=0
    build/audit "$tag" "$b" > "$out.audit" 2>&1 || status=$?
    tee -a build/check.log < "$out.audit"
    [ $status -eq 0 ] || { say "FAILED: the audit rejects row $mv_ mV +-$off mV"; failed=1; return 0; }
    status=0
    build/audit "$tag" "$b" 1.01 > "$out.audit101" 2>&1 || status=$?
    [ $status -eq 1 ] || { say "FAILED: audit at 1.01 B did not reject (status $status)"; failed=1; return 0; }
    say "audit at 1.01 B: rejected, as it should be ($(sed -n 's/.* FAIL \([0-9]*\) .*/\1/p' "$out.audit101") failed contacts)"
    proved=$((proved + 1))
}

row  560 30 0.122875 .00125 -.1575 .1575 4 3 $FINE
row 1000 30 1.254    .005   -.55   .51   8 3 $ONEV
say ""
say "two required rows: $(( $(date +%s) - start )) s including the build"

if [ $all -eq 1 ]; then
    row  550 30 0.109510 .001    -.15   .15   4 3 $FINE
    row  590 60 0.116191 .001    -.15   .15   4 3 $FINE
    row  600 60 0.129091 .00125  -.1575 .1575 4 3 $FINE
    row 1000 60 1.165    .005    -.55   .51   8 3 $ONEV
    row 1000 10 1.314    .005    -.55   .51   8 3 $ONEV
    row 1000  0 1.498    .00125  -.55   .51   8 3 $ONEV
    say ""
    say "all rows: $(( $(date +%s) - start )) s"
fi

lean="SKIPPED (MATHLIB_ROOT not set): the proofs in lean/ were NOT checked"
if [ -n "$mathlib" ]; then
    say ""
    say "checking the Lean proofs"
    mkdir -p build/tmp
    if MATHLIB_ROOT="$mathlib" TMPDIR="$PWD/build/tmp" sh lean/check.sh > build/lean.log 2>&1; then
        lean="PASS ($(grep '^Checked ' build/lean.log))"
    else
        tail -n 20 build/lean.log | tee -a build/check.log
        lean="FAILED (see build/lean.log)"
        failed=1
    fi
fi

say ""
if [ $all -eq 1 ]; then expected=8; else expected=2; fi
say "C++: $proved of $expected rows PROVED, AUDITED (allowance 1e-12) and REJECTED at 1.01 B"
say "Lean: $lean"
say "total: $(( $(date +%s) - start )) s"
[ $failed -eq 0 ] && say "RESULT: OK" || say "RESULT: FAILED"
exit $failed
