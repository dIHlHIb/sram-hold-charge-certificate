"""Offline replay of the five-row exclusion. Supply the PTM card separately."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run with assertions enabled")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / "capacity"
PUBLIC = "c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410"
HEADER = "e79c1b3053b73fe0fbe41ae810771661da0deae79451856a2d80af8b2a1c7ee6"
CHECK = "0ac4b9687b6cb90ba35be2039943faf1445f84aff3dc46c6396d7d68c1450015"


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def inputs(card):
    file = BASE / "manifest.json"
    assert digest(file) == "593b56daf7b0c20931d0aaaa0a5b76090392f76c3f8afe767a330eaeabfb60fe"
    manifest = json.loads(file.read_text())
    for name, expected in manifest["files"].items():
        if name.startswith(("src/", "evidence/")) or name == "PROOF.md":
            assert digest(BASE / name) == expected, name
    for name, expected in {
        "paper/paper.tex": "9e80a247596245cdd2e08a41d7969c5609b210e882ba5413c47e42c67daab3b6",
        "read/PROOF.md": "787bb15829621b61142cb01b97bf76d8f8e788944fb62d80abca076eca7dd9aa",
        "resistive/PROOF.md": "65f82abd8f580555ab8bd29ca0f989075f2f6a0f269eb016b468b37ed4a77479",
        "delay/PROOF.md": "29bcf299ebe3229702452b97669969bcfffd74a53b27cc59586433ee79207ce9",
    }.items():
        assert digest(ROOT / name) == expected, name
    sha = digest(card)
    if sha not in (PUBLIC, manifest["card_sha256"]):
        raise SystemExit("Unrecognized PTM file SHA-256 " + sha)
    print("Card SHA-256", sha, "(archive)" if sha == manifest["card_sha256"] else "(public)")
    return manifest


def run(*args):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise RuntimeError(f"{Path(args[0]).name} exited {proc.returncode}\n{proc.stdout[-3000:]}")
    return proc.stdout


def simulation(cc, src):
    run(sys.executable, "-B", HERE / "tracegen.py", src)
    run(cc, "-std=c++17", "-O3", "-ffp-contract=off", "search.cpp", "-o", "search")
    trials = list(csv.DictReader(run("./search").splitlines()))
    keys = {(int(r["head_count"]), int(r["head_L"]), int(r["far_L"]), int(r["phase"]))
            for r in trials}
    assert len(trials) == 616 and keys == {
        (i, j, k, p) for i in range(6) for j in range(i+1)
        for k in range(6-i) for p in range(-1, 10)}
    print("Simulated", len(trials), "trials, sampled lower crossings",
          sum(float(r["minV"]) <= .70 for r in trials))
    for i, label in enumerate(("instantaneous", "delay", "pole", "full", "switch")):
        for n in (100, 200):
            lines = run("./search", str(i), str(n), ".01").splitlines()
            print("Simulation", label, "step", 1/n, "ps", lines[-1])
            if i == 3:
                print(lines[-2])


def replay(work, card, manifest, lean, search):
    # Compile from a clean directory. No pre-existing params.inc or outputs.
    os.environ.update(TMPDIR=str(work), CLANG_MODULE_CACHE_PATH=str(work / "modules"))
    for name in ("certificate.cpp", "Five.lean", "Audit.lean", "PROOF.md", "search.cpp"):
        shutil.copyfile(HERE / name, work / name)
    for name in manifest["files"]:
        if name.startswith("src/"):
            shutil.copyfile(BASE / name, work / Path(name).name)
    shutil.copyfile(BASE / "evidence/levels.csv", work / "levels.csv")
    os.chdir(work)
    sys.path.insert(0, str(work))
    from replay import check_arithmetic, compiler, FLAGS
    from compare import check
    from ledger import generate
    assert FLAGS == manifest["compile"]
    cc = compiler()
    run(cc, *FLAGS, "card.cpp", "-o", "reader")
    header = Path("params.inc")
    msg = run("./reader", card, header)
    assert msg == f"card values accepted (digest {manifest['value_digest']})\n"
    check_arithmetic(card, header.read_text())
    assert digest(header) == HEADER
    print(msg.strip(), "162 decimal enclosures and series tails checked", flush=True)
    run(cc, *FLAGS, "certificate.cpp", "-o", "certificate")
    result = run("./certificate")
    assert result.endswith("PASS device intervals\n")
    coverage = (BASE / "evidence/coverage.txt").read_text()
    assert result.split("Launch X")[0] == coverage.split("Identical port")[0]
    assert Path("repeat.csv").read_bytes() == (BASE / "evidence/ports.csv").read_bytes()
    print("Original coverage and ports matched. Fixed-drive interval tests passed.", flush=True)
    generate()
    check(speak=True)
    try:
        check(Fraction("3.4"))
    except AssertionError:
        print("Rejected 3.4 mA in the same sufficient test as expected")
    else:
        raise AssertionError("unexpected acceptance of the larger cap")
    assert digest("Check.lean") == CHECK, "generated Lean input differs from reference"
    print("Regenerated Check.lean SHA-256", CHECK, flush=True)
    if lean:
        result = run(lean, "-j1", "-DwarningAsError=true", "Check.lean")
        assert "sorry" not in result and "warning" not in result
        for name in ("certificate", "ranges_ok", "face31"):
            assert re.search(rf"'Five\.{name}' (?:depends on axioms: \[propext\]|does not depend on any axioms)", result)
        print(result.strip())
    else:
        print("Lean SKIPPED (executable absent). Only the generated input was compared.")
    if search:
        simulation(cc, work)
    print("PASS device and exact arithmetic checks" + (" and Lean kernel" if lean else " (without Lean)"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("card", type=Path)
    parser.add_argument("--require-lean", action="store_true", help="fail if Lean is missing")
    parser.add_argument("--search", action="store_true", help="also reproduce numerical trials")
    args = parser.parse_args()
    if hasattr(os, "getpriority"):
        priority = os.getpriority(os.PRIO_PROCESS, 0)
        if priority < 15:
            os.nice(15 - priority)
    card = args.card.resolve(strict=True)
    manifest = inputs(card)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if lean:
        lean = str(Path(lean).absolute())
        version = run(lean, "--version").strip()
        if "version 4.19.0," not in version:
            raise SystemExit("Use Lean 4.19.0")
        print(version)
    elif args.require_lean or os.environ.get("LEAN"):
        raise SystemExit("Lean 4.19.0 required but unavailable")
    previous = Path.cwd()
    with TemporaryDirectory(prefix="five-rows-") as tmp:
        try:
            replay(Path(tmp).resolve(), card, manifest, lean, args.search)
        finally:
            os.chdir(previous)


if __name__ == "__main__":
    main()
