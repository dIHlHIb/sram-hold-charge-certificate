# SRAM read and hold at 32 nm and 0.9 V

**In the PTM 32 nm HP model at 0.9 V, a 64-row column can repeatedly read the AND and NOR of any one to four selected bits with a 3.300 mA clamp per line.** Sense at 50 ps from release. After full deselection, precharge for at least 24 ps before the next release. For a cell in hold only, **1.029 fC per storage node in every sliding 10 ps** keeps both nodes on their original sides of half supply indefinitely.

**The planned comparison at 1 V failed the certificate checks with the original settings.** Only then was the 0.9 V comparison added. The choice of 50 ps sensing and 24 ps precharge for this card came later still, after the first 0.9 V results and a revised recovery proof. [How the numbers were chosen](#how-the-numbers-were-chosen)

These guarantees concern a mathematical transistor model. They give no guarantee for silicon. AI systems developed the proof and programs, tested the bounds, rewrote the text and replay, and reviewed the resulting package. **No human has reviewed this work.**

| Result | 45 nm at 1 V ([read](../capacity/README.md), [hold](../README.md)) | 32 nm at 0.9 V |
|---|---:|---:|
| Safe hold charge per node in every 10 ps | 1.254 fC | **1.029 fC** |
| Upper bound on charge per node for a constructed half-supply crossing | — | 1.425275 fC |
| Per-line cap that suffices for any 1–4 rows | 3.300 mA | **3.300 mA**, also 3.104 mA |
| Sustained adverse pattern that forces a guard exit | 5 at 3.300 mA by 434 ps | 5 at 3.104 mA by 745 ps<br>6 at 3.300 mA by 151 ps |
| Four-row upper / five-row lower rate bounds, rounded | 3.124 / 3.460 mA | 3.015 / 3.194 mA |
| Raw upper bound on leakage per ready cell | 0.401890 µA | 1.051096 µA |
| Upper bound on line error after 24 ps of precharge | 2.764 mV | 2.961 mV |

The guard is 0.70–1.10 V at 1 V and 0.60–1.00 V at 0.9 V. The exit examples use equal selected bits, specific offsets and disturbances, 90 fF loads and sustained full drive from 10 ps through the stated time, measured from release. They defeat every policy under the cap with a continuing solution and no extra charge reservoir. Guard loss alone establishes neither a wrong answer nor a lost bit.

**Why the proof changed.** The four-row rate bound changes little, but the raw leakage bound grows by a factor of 2.6. With one row selected, the old quiet-line comparison would require more than 76 µA from the keeper. [A tighter leakage estimate](PROOF.md#4-leakage-of-ready-rows) and [a new recovery argument](PROOF.md#5-recovery-counted-from-deselection) let the proof keep the 40 µA keeper and 40 mS precharge.

## Operating conditions

* At 27 °C each transistor is 1 µm wide and 32 nm long. Each storage node has 0.2 fF extra capacitance and starts within 0.25 mV of its rail. Each gate has its own fixed offset in ±30 mV.
* Disturbances are signed currents. The limits count the integral of the absolute current separately at each node or line over **every sliding 10 ps**. Narrow pulses are allowed. Ideal impulses are excluded.
* **Hold only.** The word line stays at zero. Bit lines stay in [0, 0.9] V with at most finitely many jumps in any bounded time interval and continuous motion between jumps.
* **Read and recovery.** Each line has 90–110 fF plus drain charges and starts within 3 mV of 0.9 V. All 384 offsets stay fixed. Each storage node has a **0.05 fC** budget and each line a **0.10 fC** budget throughout the sequence, including precharge and idle rows.
* Selected word lines start at zero, move continuously in [0, 0.9] V, stay at 0.88–0.90 V from 10 ps through D ≥ 50 ps and return to zero by D + 4 ps. The others stay at zero. The ideal clamp acts immediately and follows the [current rules](PROOF.md#1-statement).
* **From 50 ps through D**, a line with only selected highs exceeds 0.87 V. Any selected low puts its line below 0.83 V. If a stored one connects its high node to the first line, the two high flags give AND and NOR respectively. They do not resolve individual bits in a mixed selection.
* After all word lines return to zero, restore each line to the supply through at least 40 mS for at least 24 ps.

## How the numbers were chosen

The initial plan made 1 V the main comparison. The original read levels failed there. The 3.300 mA cap was certified for only three rows, and the four-row calculation used a higher cap and stronger drivers. That result prompted the 0.9 V trial. The first passing settings there were 52 ps, 18 ps, 80 µA and 60 mS. The revised recovery argument then allowed 50 ps, 24 ps, 40 µA and 40 mS. The proof checks this final choice. These earlier trials are background and are outside the replay.

The 45 nm column above uses the published results. An earlier comparison used a 45 nm file with a different SHA-256 (prefix `c9ed2e51`) from the [published file](../capacity/manifest.json) (`67416a8a`). The earlier check reported the same digest for the 88 parameters per polarity used or assumed by the law. This replay needs only the 32 nm card.

## Replay

Run from this folder inside the repository with Python 3.10+ and Lean 4.19.0. The device replay also needs a C++17 compiler. Get the 32 nm HP file under Bulk CMOS Models on the [PTM model page](https://mec.umn.edu/ptm). The card is omitted. Pass its local path to the script.

```sh
./run.sh 32nm_HP.pm
```

The script verifies the card SHA-256, regenerates the column bounds from the saved levels, compares the port and ready tables, repeats the hold search and audit, and checks the crossing input. It also runs the saved-data and Lean checks and a sample of simulations. Success ends in `VERDICT PASS`.

Without a card, `./run.sh` checks the saved tables, exact comparisons and column Lean files. It cannot verify the device calculations or the hold budget. For either command, setting `MATHLIB_ROOT` to a built Mathlib for Lean 4.19.0 adds the **conditional** hold theorem. Set `LEAN`, `PYTHON` or `CXX` to choose executables. Tested on macOS arm64 only.

## A separate attempt to break the bounds

An earlier AI check used a separately written [transistor law, card reader and integrator](independent). It reported agreement with the interval law to rounding error at 40,000 random bias points. The following counts are from that earlier study. The default device replay samples 200 random column traces, 2,000 hold traces and the two proved exit examples. The larger study and the 40,000-point comparison are outside this replay.

| Earlier simulations | Traces | Observation |
|---|---:|---|
| Random columns, one to three operations | 2,400 | No violation found |
| Columns with hand-built inputs targeting signal, leakage, pull-down and restart | 2,400 | No violation found |
| Column searches minimizing one margin at a time | 2,800 | No violation found |
| Hold at a target of 1.029 fC, random and searched | 20,000 | At least 0.122 V from half supply |
| Five rows at 3.104 mA | 1 pattern | Guard exit at 113–114 ps, proved by 745 ps |
| Six rows at 3.300 mA | 1 pattern | Guard exit at 55–56 ps, proved by 151 ps |

Half the random and hand-built column traces used each cap. The column checks included the 32 storage directions, selected currents and ready-row leakage. The largest reported line error after 24 ps was about 1.3 mV. **Five rows at 3.300 mA also left the guard in simulation, at about 231 ps.** The proof leaves this case open. Treat it as unsafe.

## Limits

* Both cards are predictive models from the same family. Supply and card change together. This exercise cannot isolate their effects or establish generality, foundry behavior or agreement with a circuit simulator. It covers one supply for the second card, one temperature and one cell size.
* Each line is a single node without wire resistance. Rails and bodies are ideal. Clamp implementation, response delay, observation loading, sense amplifiers and writing are outside the result.
* At four rows the return comparison has about 0.040 mV left and the low-signal comparison about 0.264 fC. At 23 ps or 49 ps the corresponding comparison fails. The circuit limit remains unknown.
* The checker refuses 1.030 fC, one grid step above the certified budget. The constructed crossing costs at most 1.425275 fC per node and uses a large overshoot. The threshold between the certified and adverse cases is unresolved.
* The simulations share the interpretation of the device equations and group many idle cells together. They sample in time and approximate very short pulses by charge steps. Some searched hold pulses exceeded the target budget by about 1%. Even at 5 µA keeper current, 35 ps sensing or 1.40 fC hold charge, the earlier tests found no violation. They can miss failures.
* [Lean](PROOF.md#8-what-lean-proves) checks scalar comparisons and conditional implications. The device intervals, the reduction to those hypotheses and the time arguments for the upper guard, logic and recovery remain outside Lean. **Lean never tests 1.029 fC.**

[Proof](PROOF.md) · [Comparison margins](evidence/slacks.txt) · [License](../LICENSE)
