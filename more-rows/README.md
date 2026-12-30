# Five rows with a head driver, up to twelve with two

**At 80 ps the matched two-tap model admits any one to five rows with a revised head driver per line. With a local boost at each end, the largest configuration below covers any one to twelve.** These are sufficient counts. The [original feedback](../five-rows/README.md) still fails for five. Here the 3.300 mA cap is lifted. The head-only option keeps the 50 µA keeper and guarantees at least 4.470 mA total command by 0.886 V.

| Rows up to | Command floors, head + far (mA) | Example peak ≤ (mA) | Example lag ≤ (ps) | Either tap during evaluation (V) | Head all H > (V) | Head any L < (V) |
|---|---:|---:|---:|---:|---:|---:|
| 5 head only | 4.470 + 0 | 4.855 | .045 | .7065–1.0670 | .9721 | .9290 |
| 5 shared | 2.800 + 2.800 | 5.835 | .250 | .7069–1.0831 | .9718 | .9276 |
| 9 | 7.600 + 7.600 | 16.094 | .0075 | .7137–1.0973 | .9717 | .9253 |
| 12 | 12.300 + 12.300 | 25.686 | .005 | .7068–1.0970 | .97018 | .9275 |

**Certified conditionally.** Currents are per line. Floors apply to local commands below their respective voltage thresholds. Peaks and response times describe the [finite controller examples](DRIVER.md). Under the [proof assumptions](PROOF.md), both lines retain their 0.70–1.10 V guard through cutoff and return. Stored bits survive. Unloaded head flags hold throughout [80,D] for every plateau end D ≥ 80 ps. After 40 ps of precharge every tap is within 4.1 mV of 1 V and selection may change. The proof covers every placement, data pattern, allowed matched load and link through 20 Ω, fixed independent ±30 mV **cell** offsets and sliding disturbance budgets.

**Practical limits.** Shared five allows the longest response time here. Twelve uses 5 fs and a keeper offset within 20 µV in the example. No transistor implementation of these drivers or silicon result is claimed. The 13-row calculation limits one proof method. [Prior work](PRIOR.md) includes selective clamping and current compensation.

## Replay from the repository root

Obtain the [PTM 45 nm bulk HP card](https://mec.umn.edu/ptm/) separately and set `CARD` to its path. The [public v4.0 file](https://drive.google.com/file/d/1H5eUrlxDpi2Sdmf5W9rCsjBRjttYPFZs/view) has SHA-256 `c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410`. The [capacity archive](../capacity/manifest.json) has SHA-256 `67416a8a667c8e78398de4fc5500bb76cac63bb632de0cc0d3d5d49747d0a183`. Both require the same selected parameters and interval results. See [model identity](../five-rows/PROOF.md#model-identity).

```sh
python3 -B more-rows/verify.py "$CARD"
```

Use Python 3.9+ with assertions, C++17 and Lean 4.19.0 on PATH or named by `LEAN`. The offline replay rebuilds the device intervals, checks the storage and residual evidence, runs exact fraction comparisons and checks the integer inequalities with Lean, including a rejection test. No Mathlib is needed. Use `--saved` in place of the card to assume the saved intervals and skip C++. The continuous-time proof, device model and correspondence to the numerical inputs are outside Lean.

**Simulation only.** Add `--search` to the card command for [numerical trials](SIMULATION.md), including the original failure and all four new designs. No simulated voltage enters the proof. AI-assisted analysis, without human review or hardware validation.
