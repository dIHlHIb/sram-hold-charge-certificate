# Conditional hold guarantee in Lean 4.19.0

Run `./check.sh` with Lean 4.19.0 (on `PATH`, or named by `LEAN`) and Mathlib v4.19.0. The script finds a local Lake build or accepts `MATHLIB_ROOT` pointing to a built Mathlib checkout. In a fresh copy with Elan, run `lake update` once to fetch the pinned dependencies and cache. The check rebuilds all project modules in a temporary directory with one Lean thread, treats warnings as errors and verifies every theorem's `#print axioms` output against `propext`, `Classical.choice` and `Quot.sound`.

## What follows from a certificate

`Hold.hold_056` assumes a `RowCertificate` for the 0.56 V row (none is constructed in this repository), six fixed independent gate shifts in ±30 mV, bit lines in [0, 0.56] V and a start within 0.25 mV of the stored rails. Each signed node current may spend up to 0.122875 fC in absolute area in **every sliding 10 ps window**. For all times the oriented voltage stays in a retained tile, the high node stays above 0.28 V and the low node stays below 0.28 V. Label the stored high node first for either orientation.

`hold_row` gives the general result and strict charge faces. `hold_target` covers 0.12 fC at both 0.56 V with ±30 mV and 0.60 V with ±60 mV. `hold_nominal` uses 1.498 fC at 1 V with zero offsets only.

## Proof map

- **Windows and History.** `window_bound` clips the oldest backward window and sums geometric weights. `common_history` bounds `A_q − c A_p` for every c ≥ 0. Its coefficient sums the positive parts of the window suprema of the kernel difference for each node. Lean proves summability.
- **Evolution, Contact and AC.** `ACPath` uses the primitive characterization of local absolute continuity with an arbitrary locally integrable density. `Solution.of_ac` identifies the density by Lebesgue differentiation and the a.e. ODE. At first contact an integral comparison on a left interval rules out reaching zero. `first_contact_ac` uses continuous F and allows ties between faces.
- **Tiles and Checker.** `first_contact_tiles_ac` allows discontinuous restoring currents enclosed by finitely many closed tiles. `Tile.passes` checks below-K, strict drift p·F + λₚ(p·z − Kₚ) < 0, or a conflicting history. `Audit.of_checker` accepts conservative outer limits and link bounds. The proof rules out a first grid exit and needs enclosures only on the closed chart.
- **Jumps.** `first_contact_jumps` drops the continuity of the voltages. At a contact it uses the closed charge box of a tile, not its voltage patch. `ChartPath` is a hypothesis: the times inside the chart form an open set, and at any exit some boundary point of the chart carries the same charge in the box of every tile containing it. [PROOF.md](../PROOF.md), sections 1 and 7, argues this for bit-line jumps.

## External inputs

The **device-law interval evaluation stays outside Lean**. `RowCertificate` assumes coverage, initial and per-tile enclosures, successful comparisons, and separation of retained tiles from the chart edge and half supply. Lean does not replay floating-point rounding, numerical kernel estimates or the device audit. The row theorems assume a solution with continuous voltages. The intended model has WL low, ideal supplies and bodies, six 1 µm × 45 nm devices at 27 °C, 0.2 fF loads, and injection only at the two storage nodes. Existence, silicon behavior and simulator agreement are outside the theorem.
