# Read timing for a modelled 64-row 6T SRAM column

**In this mathematical model, every allowed read preserves all 64 bits.** For any sequence of row choices, the line on the selected high side exceeds the other line by **at least 50.322 mV throughout 29–40 ps** and **at least 69.205 mV throughout 35–40 ps**, measured from precharge release. These guarantees apply to every solution of the [comparison law and protocol](PROOF.md#1-circuit-controls-and-quantifiers) below. The comparison law is a fixed BSIM4-inspired set of equations with public PTM 45 nm card values. It is not claimed to equal any simulator or silicon.

| Required at this interface | Range or rule |
|---|---|
| Cell and array | Ideal 0 and 1 V rails, 27 °C, six 1 µm × 45 nm devices per cell, 0.2 fF per storage node, any fixed data and 384 independent fixed gate offsets within ±30 mV |
| Shared pair | Equipotential lines, each with its own fixed external 90–110 fF plus all access drain charges. Ideal observation. |
| First release | Storage within 0.25 mV of the stored rails, lines within 3 mV of 1 V, all word lines at zero |
| Each evaluation | Precharge disconnected. One continuous word line in [0,1] V, initially zero, in [0.98,1] V throughout 10–40 ps, back at zero by 44 ps. Others zero. |
| Disturbance | In **every sliding 10 ps**, including across edges, at most 0.05 fC per storage node and 0.10 fC per line of absolute injected charge. Either sign, locally integrable, no impulses. |
| Between reads | From deselection, keep all word lines low and continuously restore **each** line to 1 V through a bounded measurable conductance of at least 25 mS (40 Ω or less) until the next release, for **at least 40 ps**. Switching adds no charge. |

Every storage voltage stays strictly within 0.32 V of its stored rail. After deselection the reusable storage invariant returns by **16 ps**. Both line errors are at most **2.619 mV by 40 ps** and stay there under maintained precharge. Later reads start in that recovered state, with the same disturbance histories.

**An AI wrote this package. No human has reviewed it.**

## What the numbers tell you

For a designer testing a **50 mV** input requirement, 29 ps is a sufficient strobe time in this model. A specific allowed input keeps the signed signal **below 49.990 mV through 22 ps**. The earliest universal window start lies above 22 ps and at or before 29 ps. Neither bound locates the exact threshold. No monotonic discharge assumption is needed.

For verification researchers the reusable part is the proof that a local storage invariant, integrated terminal currents and a closed pair of line equations suffice for arbitrary reselection. The [proof](PROOF.md) gives a separate simpler guarantee at 34 ps, the two stronger guarantees and the adverse input.

The 50 mV target, loads, slew envelope and budgets are design assumptions. There is no amplifier decision, write, unpowered gap, word-line jump, unbudgeted kickback or extra disturbance allowance at a cycle edge. The model omits distributed wiring, inter-line coupling, supply movement, aging and process variation beyond the offsets. The bounds give no claim about a fabricated part, simulator accuracy, yield or production sign-off. The very fast permitted edges and unrestricted peak currents matter.

## Run locally

Use Python 3.10 or later (standard library), a C++17 compiler with IEEE binary64, and **Lean 4.19.0** with its bundled standard library. No Mathlib, network access or package installation is needed during replay. The only external data file is the reader's original **PTM 45 nm HP bulk card, version 4.0**, available from the [PTM model collection](https://mec.umn.edu/ptm). The [public v4.0 file](https://drive.google.com/file/d/1H5eUrlxDpi2Sdmf5W9rCsjBRjttYPFZs/view), SHA-256 `c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410`, is accepted, and so is the archived copy whose SHA-256 is in [manifest.json](manifest.json). The checks after that are the same. The card and parameter table are excluded.

From this directory, with the card saved separately as `45nm_HP.pm` in the parent directory, run

```sh
./run.sh ../45nm_HP.pm
./run.sh ../45nm_HP.pm --paired
```

The first command checks the entire certificate. Expect a few minutes on a recent laptop. The second also requires ngspice with KLU and runs 32 paired draws and two repeated-read simulations. A missing simulator fails an explicit request. The optional experiments are numerical diagnostics. They use the original card with version set to 4.8.0, cvchargemod 1, rbodymod 0 and rgatemod 0. For each of 32 draws (seed 781931), the same offsets and pattern are tested with a 0–10 ps and a 9–10 ps rise. Two more runs halve the step limit from 100 to 50 fs for consecutive opposite reads. Their 2 fs conductance ramps approximate the ideal switches. Both commands report one final verdict and return nonzero on failure. Use `PYTHON`, `CXX` and `LEAN` to select executables if needed. Use a writable copy of this directory. The runner builds serially and removes its temporary files on normal exit or a check failure.

## What gets checked

| File | Role |
|---|---|
| [contract.def](contract.def) | Versioned `VALUE(key,unit,decimal)` rows shared by the C++ replay, Python fractions and generated Lean rationals |
| [manifest.json](manifest.json) | Hashes for law, code, proof, inputs, witness, coverage and reference outputs. Detects changes relative to this copy. It is unsigned. |
| [src/column.cpp](src/column.cpp) | Rebuilds interval tables, checks [32 faces and 17 levels](evidence/levels.csv), full-domain slopes, drift and all port tests. [Coverage log](evidence/coverage.txt) |
| [src/timing.py](src/timing.py) | Independent exact arithmetic for flight, sensing, early miss and recovery. [Directed bounds and exact fractions](evidence/timing.txt) |
| [lean/](lean/) | Conditional proof on an abstract ordered time axis and kernel-checked rational inequalities, including equality with the 15 Python fractions. [Dependencies](evidence/lean.txt) |
| [src/run.py](src/run.py) | Verifies inputs, compares replay to evidence, checks Lean and enforces [expected failures](evidence/negative.txt) |
| [audit/](audit/) | Optional simulations with a fixed seed and explicit devices. No simulation result enters the proof. |

Lean proves the abstract implication under local comparison hypotheses. Applying it to the circuit requires interpreting the time and arithmetic laws over the reals and identifying each sampled difference and reported error with the corresponding physical voltages. **Device enclosures, the continuous circuit reduction and their connection to those hypotheses remain outside Lean.** See [the trust boundary](PROOF.md#8-what-to-trust). Replay uses the same interval implementation that produced the evidence.

The interval and device code builds on the MIT-licensed [SRAM hold charge certificate](../README.md). The card values come from the Predictive Technology Model (W. Zhao and Y. Cao, IEEE TED 53(11), 2006), and the form of the equations follows BSIM4 of the UC Berkeley BSIM group. The hold result itself applies with a low word line and supplies no read guarantee. This package is distributed under the [MIT license](LICENSE).
