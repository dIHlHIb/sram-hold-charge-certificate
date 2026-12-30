# Four rows anywhere on a two-tap SRAM line

**In this model**, one instantaneous 3.300 mA clamp per line is enough to select any one to four rows, even if all four are at the far tap. Use a head-to-remote resistor of **at most 20 Ω** and the matched capacitances below. Sample the heads from 80 ps through D. The result covers every allowed sequence of reads.

The four-row count at 3.300 mA and the exclusion of five rows by one adverse input within 434 ps were already published for a line without resistance in [capacity](../capacity/README.md). New here are the resistor, the selection of rows at the far tap, the remote exclusion and the four-tap obstruction.

**An AI wrote this package. No human has reviewed it.**

| What a designer gives | What follows | What remains outside the guarantee |
|---|---|---|
| Two equipotential groups, 1–36 rows each, one positive resistor per line, matched loads under [§1](PROOF.md#1-statement) | Every tap stays inside 0.70–1.10 V. Storage stays within 0.35 V of its rail. | Replacing a finely distributed line by two taps needs a separate error bound. |
| The head clamp envelope with no delay, full word-line drive from 10 ps through D ≥ 80 ps | On [80,D] each head is above 0.97 V for all selected highs and below 0.93 V for any selected low. | No sense-amplifier loading, delay tolerance, silicon or yield prediction. |
| Deselection by D+4 ps, then at least 40 ps of head precharge at ≥40 mS | All taps return within 4.5 mV of 1 V and any rows can be chosen again. | The evaluation cap excludes precharge and power costs. |
| 32+32 rows with equal 45–55 fF shunts per half, sustained pulses allowed | Exactly four uniformly through 20 Ω. At 45 fF five unanimous rows with adverse offsets, storage disturbance and line disturbance take a line out of the guard by 434 ps under every capped policy with a continuing solution and no extra charge reservoir. | Loss of the guard alone says nothing about a bit flip. |

The cell is a test cell with all six transistors 1 µm wide and 45 nm long, described by the repository's own device formulas and the public predictive PTM 45 nm HP card. It is not a foundry cell, and the currents and resistances do not carry over to minimum-size cells. The model has no capacitance between the two bit lines or to neighbouring columns, no inductance, no disturbance at the far tap, and ideal supplies and transistor bodies.

Use the repository's 1 V, 27 °C comparison cell, fixed offsets up to ±30 mV, and sliding absolute charge limits of 0.05 fC per storage node and 0.10 fC per line in every 10 ps. The line disturbance is at the head. Read the [exact operating conditions](PROOF.md#1-statement) before applying the table.

With 32+32 rows and 45 fF per half, one [allowed adverse choice](PROOF.md#a-common-adverse-pattern) of offsets and storage disturbance lets four remote lows leave the guard by 160 ps at 160 Ω under **any** head drive with a continuing solution. At 55 fF the paper calculation gives 175 ps by adding 4 fC to the remote reserve. The Lean specialization uses 45 fF. With a long enough pulse this exclusion starts just above 144.93 Ω. The intervening range above 20 Ω remains open up to the exact threshold. There is no word-line slope limit. A fast local edge can defeat a fine line. The [four-tap obstruction](PROOF.md#7-exact-scope-of-the-four-tap-obstruction) rules out a specific proof method.

**What a transient simulation gives.** For a particular extracted circuit, controller, edge and disturbance trace, it estimates waveforms, failure times and actual margins. It can expose an omitted pole or a slow clamp. The proof bounds all histories inside a narrower mathematical model. Its conservative deadline need not match a simulated crossing.

## Offline check

Use a writable copy of this directory next to the repository's `capacity/` and `lean/`. A sibling `published/` containing those directories also works. Set `SRAM_ROOT` to select another repository copy. No files in that project are changed.

Use Python 3.10+ and an installed Lean 4.19.0 compiler on PATH, or name the executables with `PYTHON` and `LEAN`. Use the hold project's built Mathlib v4.19.0 via `MATHLIB_ROOT`, the project's prepared Lake packages or an existing `LEAN_PATH`. The script calls the compiler directly with one thread at low priority. It does not fetch dependencies.

```sh
./run.sh
./run.sh --device "$CARD" "$NEW_PRIVATE_DIRECTORY"
```

The first command checks pinned inputs, exact arithmetic, the four-tap cut dual and all local Lean proofs from source. It also generates Lean tests from [bounds.py](src/bounds.py) for the listed parameter tuples, combined coefficients and theorem types. A failed comparison stops the run. These tests do not compare every underlying literal separately. The numbers repeated in the [consistency examples](lean/Witness.lean) are not compared. **Lean does not prove the table above.** It proves the cut theorem for abstract paths, the lower-guard bound for such paths, the two exclusions for abstract charge balances, and the numerical inequalities behind the upper guard, both readouts and the return. That the transistor circuit satisfies those hypotheses, that storage stays bounded, that solutions continue, and the upper-guard, readout, return and repetition arguments are not proved in Lean. They rest on the paper proof and the interval programs.

The command trusts the published interval receipt and the additional residual and path bounds stated in [the proof](PROOF.md#3-from-the-cell-to-a-cut). The second also rebuilds and checks the device enclosures and every segment of the path. It needs a local copy of the PTM 45 nm HP v4.0 card named in the [capacity README](../capacity/README.md) (not distributed here), a C++17 compiler and a new private directory outside this folder. Keep all those outputs private. The 84 record numbers in [stop.py](src/stop.py) are positions in the list of 344,393 records that this second command rebuilds. They are indices, not device data. To recheck only the path against a previous private export alongside the ordinary public tests, use `--records FILE` with its `records.bin`.

Success ends in `VERDICT PASS`. The [manifest](manifest.json) lists every other file here and detects changes relative to this copy. It is unsigned. The audit checks Lean's dependency reports against `propext`, `Classical.choice` and `Quot.sound`. [Proof boundary](PROOF.md#8-proof-boundary-and-replay) · [Consistency examples](lean/Witness.lean) · [Literature search](prior.md)

This extension uses the repository's MIT-licensed hold and capacity code. Retain the repository license with it.
