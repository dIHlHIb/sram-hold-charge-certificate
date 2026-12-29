"""Build the delay proof from source with preinstalled Lean and Mathlib."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = """
Delay Cell Model Gap Lower Low Window Enclosure Steps Tail
Pair Limits Shift Upper High Signal Read
Grid Round Inputs Induct Cover Kernel Certificate
""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    if hasattr(os, "getpriority"):
        current = os.getpriority(os.PRIO_PROCESS, 0)
        if current < 15:
            os.nice(15-current)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Set LEAN_PATH for Mathlib and supply a local Lean executable.")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0.")
    subprocess.run([sys.executable, "-B", str(ROOT / "check.py")], check=True)
    reports = set()
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=tmp+os.pathsep+os.environ["LEAN_PATH"])
        for mod in MODULES:
            src = mod+".lean"
            shutil.copyfile(ROOT/src, Path(tmp)/src)
            print("Checking", src, flush=True)
            proc = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o",
                                   mod+".olean", src], cwd=tmp, env=env,
                                  stdout=subprocess.PIPE, text=True)
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",
                                           proc.stdout):
                if set(axioms.split(", ")) - ALLOWED:
                    raise SystemExit("Unexpected dependency in "+name)
                reports.add(name)
    if not {"Delay.Grid.verified", "Delay.Path.certificate"}.issubset(reports):
        raise SystemExit("Missing dependency report.")
    print("PASS. Arithmetic, Lean and dependency reports checked.")


if __name__ == "__main__":
    main()
