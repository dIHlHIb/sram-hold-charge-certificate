# Five rows can lose the voltage guard before 80 ps

**Four is the largest uniform guarantee** for the [paper’s matched two-tap model](../paper/paper.pdf) with its feedback and 3.300 mA per line, even for a first observation at 80 ps. One legal input with five selected remote lows and one idle head row forces a tap to reach a guard boundary before then. Guard failure alone does not establish a wrong read or a bit flip. The [proof](PROOF.md) rules out keeping **all four taps** in [0.70, 1.10] V through 80 ps. It does not locate the first exit.

* **Certified under the model assumptions.** The exclusion covers the instantaneous envelope, fixed delays through 1 ps and first-order poles through 2 ps. The positive one-to-four results use [instantaneous feedback](../resistive/PROOF.md), [delay](../delay/PROOF.md) and the paper’s [separate pole proof](https://github.com/dIHlHIb/sram-write-cycle-device-margins/blob/f958d9c9097e5856738df799c8d2fe1decbb8ebb/margins/FILTERS.md). The count covers all selection sizes up to four across the load class. The 80 ps exclusion does not cover arbitrary capped policies or establish failure at every load.
* **Simulation only.** With the nominal instantaneous command and a 0.005 ps step, the first sampled voltage at or below 0.70 V was at 47.445 ps. Forcing full supply on that line from release gave about 0.7344 V at the remote tap at 80 ps. That controller is outside the theorem.

## Replay from the repository root

Obtain the [PTM 45 nm bulk HP card](https://mec.umn.edu/ptm/) separately and set `CARD` to the file path. The [public v4.0 file](https://drive.google.com/file/d/1H5eUrlxDpi2Sdmf5W9rCsjBRjttYPFZs/view) used here has SHA-256 `c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410`. It differs in bytes from the [capacity manifest](../capacity/manifest.json). The reader also accepts that archived hash. Both must pass the same parameter and enclosure checks. See [model identity](PROOF.md#model-identity).

```sh
python3 -B five-rows/verify.py "$CARD"
```

Use Python 3.9+ with assertions and a C++17 compiler. The command rebuilds the device intervals, compares the original port table and coverage, checks the new inequalities with fractions and regenerates the full Lean input. With Lean 4.19.0 on PATH or named by `LEAN`, it also runs the kernel. Use `--require-lean` to fail if Lean is absent and `--search` for the optional simulations. No Mathlib or downloads are needed. Generated files stay in a temporary directory.

The continuous-time argument is on paper. The [verification boundary](PROOF.md#replay-and-trust) details what each computation checks. AI-assisted model analysis, with no human review or hardware validation.
