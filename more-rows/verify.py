"""Offline replay for the four read controllers. No package dependencies."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Enable Python assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CELL = ROOT / "capacity"
PROBE = ROOT / "resistive/src/probe.cpp"
PUBLIC = "c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410"
HEADER = "e79c1b3053b73fe0fbe41ae810771661da0deae79451856a2d80af8b2a1c7ee6"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    file = CELL / "manifest.json"
    assert digest(file) == "13bef5bdcf55f14b14535eb6d458838ec3e63bc0c2ac0dfa6f2947916741628b"
    manifest = json.loads(file.read_text())
    for name, expected in manifest["files"].items():
        if name.startswith(("src/", "evidence/")):
            assert digest(CELL / name) == expected, name
    assert digest(PROBE) == "141692e3231c7f517b838d2785ceb3ed0fe8ef014205d10a4262bf5e9a436843"
    assert digest(ROOT / "paper/data/residual.csv") == "0cea8ecd242edd28f583c2d2906ad5f45f1090c81c9fe95a4149568c63b385e2"
    return manifest


def devices(work, card, manifest):
    sha = digest(card)
    if sha not in (PUBLIC, manifest["card_sha256"]):
        raise SystemExit("Unknown PTM card SHA-256 " + sha)
    print("Card SHA-256", sha, flush=True)
    src, ref = CELL / "src", CELL / "evidence"
    sys.path.insert(0, str(src))
    from replay import FLAGS, check_arithmetic, compiler, execute
    assert FLAGS == manifest["compile"]
    cc = compiler()
    execute(cc, *FLAGS, src / "card.cpp", "-o", work / "reader")
    header = work / "params.inc"
    msg = execute(work / "reader", card, header)
    assert msg == f"card values accepted (digest {manifest['value_digest']})\n"
    assert digest(header) == HEADER
    check_arithmetic(card, header.read_text())
    print("Checked value digest, generated header and decimal enclosures.", flush=True)
    execute(cc, *FLAGS, "-I", work, "-I", src, PROBE, "-o", work / "probe")
    result = execute(work / "probe", ref / "levels.csv", work / "ports.csv", work / "records.bin")
    assert result == ((ref / "coverage.txt").read_text().split("Identical port")[0] +
                      "residual checks complete\n")
    assert (work / "ports.csv").read_bytes() == (ref / "ports.csv").read_bytes()
    print("Matched storage coverage, port table and residual checks.", flush=True)
    return cc


def kernel(work):
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Put Lean 4.19.0 on PATH or set LEAN to the executable")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit("Lean 4.19.0 required")
    print(version, flush=True)
    cmd = [lean, "-j1", "-DwarningAsError=true"]
    src = HERE / "Check.lean"
    result = subprocess.run(cmd + [src], stdout=subprocess.PIPE, text=True)
    print(result.stdout.strip(), flush=True)
    result.check_returncode()
    for theorem in ("renewed", "within_one_nA", "next_count", "shared_check", "port_rounding",
                    "restoration", "head_check", "dual_check", "edge_check", "controls"):
        assert f"'Safe.{theorem}' does not depend on any axioms" in result.stdout
    bad = work / "Reduced.lean"
    original = src.read_text()
    assert original.count("4470000000") == 1
    bad.write_text(original.replace("4470000000", "3300000000"))
    result = subprocess.run(cmd + [bad], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert result.returncode != 0 and "tests five = true" in result.stdout and "is false" in result.stdout
    print("Lean rejected a one-number reduction to 3.300 mA.", flush=True)


def simulation(work, cc):
    gen = ROOT / "five-rows/tracegen.py"
    assert digest(gen) == "f36cede4e8f5623b3bfdb4a6f85a9876fd873b754b024143bdf2320d23d2a945"
    subprocess.run([sys.executable, "-B", gen, CELL / "src"], cwd=work, check=True)
    exe = work / "simulate"
    subprocess.run([cc, "-std=c++17", "-O3", "-ffp-contract=off", "-I", work,
                    HERE / "simulate.cpp", "-o", exe], check=True)
    print("Numerical search only. Running the baseline and four sweeps.", flush=True)
    rows = list(csv.DictReader(subprocess.check_output([exe], text=True).splitlines()))
    old = rows.pop(0)
    print("Old feedback, first sampled crossing (ps)", old["stop"])
    assert int(old["index"]) == -1 and 0 < float(old["stop"]) < 80
    for i, n in enumerate((5, 5, 9, 12)):
        part = [r for r in rows if int(r["design"]) == i]
        assert [int(r["index"]) for r in part] == list(range(6*(n+4)))
        low, high, h, l, storage, ret = [
            op(float(r[k]) for r in part) for k, op in
            zip(("minV", "maxV", "allH", "anyL", "storage", "return"),
                (min, max, min, max, max, max))]
        print("Simulation", i, len(part), "runs. V min/max, H min, L max, storage and return errors",
              low, high, h, l, storage, ret)
        assert low > .70 and high < 1.10 and h > .97 and l < .93 and storage < .35 and ret < .0045
        floor, cap, high_min, low_max = (
            (.7065, 1.0670, .9721, .9290), (.7069, 1.0831, .9718, .9276),
            (.7137, 1.0973, .9717, .9253), (.7068, 1.0970, .97018, .9275))[i]
        assert h > high_min and l < low_max and ret < .0041
        assert all(float(r["evalMin"]) > floor and float(r["evalMax"]) < cap and
                   float(r["stop"]) == -1 for r in part)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("card", type=Path, nargs="?", help="separately obtained PTM 45 nm bulk HP file")
    p.add_argument("--saved", action="store_true", help="assume the device results and skip C++")
    p.add_argument("--search", action="store_true", help="also run the numerical search")
    args = p.parse_args()
    if args.saved == bool(args.card) or (args.saved and args.search):
        p.error("supply a card for full replay or use --saved alone")
    if hasattr(os, "getpriority"):
        priority = os.getpriority(os.PRIO_PROCESS, 0)
        if priority < 15:
            os.nice(15 - priority)
    manifest = inputs()
    with TemporaryDirectory(prefix="more-rows-") as tmp:
        work = Path(tmp).resolve()
        os.environ.update(TMPDIR=str(work), CLANG_MODULE_CACHE_PATH=str(work / "modules"),
                          PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1")
        if args.saved:
            print("Using saved device evidence. No interval regeneration.", flush=True)
        else:
            cc = devices(work, args.card.resolve(strict=True), manifest)
        for name in ("compare.py", "actuator.py", "search.py"):
            subprocess.run([sys.executable, "-B", HERE / name], check=True)
        kernel(work)
        if args.search:
            simulation(work, cc)
    print("PASS", "saved inputs" if args.saved else "regenerated intervals",
          "+ exact comparisons + Lean kernel")


if __name__ == "__main__":
    main()
