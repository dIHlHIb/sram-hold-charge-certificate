# Four rows at 3.300 mA per line in this model

In a mathematical model of a 64-row 6T SRAM column, how many rows can be switched on together while a clamp of limited current keeps both bit lines within a chosen guard, 0.70–1.10 V?

**The exclusion needs a sustained pulse.** At both currents a quick estimate gives the same counts. **The gain is a proof on both sides.** Every allowed sequence up to the stated count stays within the line guard. With one more row, one unanimous pattern with the adverse inputs of [§7](PROOF.md#7-why-another-row-can-be-impossible) defeats every policy under that cap with a continuing solution and no additional charge reservoir.

| Cap per line | Guaranteed selection | Unanimous selection that defeats the 0.70–1.10 V guard | Full drive from 10 ps through at least |
|---:|---:|---:|---:|
| 3.300 mA | 1–4 rows | 5 rows | 434 ps |
| 6.213 mA | 1–8 rows | 9 rows | 10,450 ps |

Times run from release. In the counterexample all selected low nodes face one line. The proof leaves shorter pulses open. With at least one selected high on each line, five rows at 3.300 mA still pass [every comparison](evidence/schedule.txt). With the same mixed-data condition, nine rows at 6.213 mA pass the scalar comparisons at 51 ps before sensing and 25 ps of precharge. These extra comparisons are separate from the two uniform counts in `Capacity.both`.

Losing the guard implies neither a logic error nor a lost bit. In [simulations](evidence/corners.txt), storage error stayed below 0.21 V through 434 ps for five rows and 240 ps for nine. Netlists for these runs and the quick estimate are not included.

Four rows allow 3.15–3.45 mA at full support. Eight illustrate the resolution of the test. The 6.213–6.219 mA band was chosen after computing the bounds. [Forcing a line to 0.70 V](evidence/estimate.txt) gives quick estimates of 2.864 and 3.578 mA for four and five rows, and 5.718 and 6.431 mA for eight and nine.

## Operating conditions

* The 64-row 6T column has 1 V rails at 27 °C, fixed gate offsets within ±30 mV and 90–110 fF per line plus drain charge. The currents apply to this 1 µm × 45 nm test cell. Minimum-size cells require separate sizing.
* Follow the [clamp and launch rules](PROOF.md#1-statement). Hold selected word lines at 0.98–1 V from 10 ps through D ≥ 50 ps. Every sliding 10 ps allows 0.05 fC per storage node and 0.10 fC per line of absolute disturbance.
* Both lines stay above 0.71 V during evaluation. From 50 ps through D, lines with only selected highs exceed 0.97 V and any selected low puts a line below 0.93 V. The two high flags give AND and NOR. After deselection restore through ≥40 mS for ≥24 ps before choosing again.

Reduced drive changes the problem. [Neural Cache, §II](https://arxiv.org/abs/1805.03718) reports **64 simultaneous word lines** without corruption on 28 nm silicon at lowered word-line voltage. See [Jeloka et al., JSSC 2016](https://doi.org/10.1109/JSSC.2016.2515510).

## Replay offline

Use a writable copy, Python 3.10+ and Lean 4.19.0 on your path. Set `PYTHON`, `LEAN` or `CXX` to select executables.

```sh
./run.sh
./run.sh ../45nm_HP.pm
```

The first checks archived bounds, exact arithmetic, Lean proofs, closed examples and rejection controls. The second also regenerates device bounds with C++17 and the PTM 45 nm HP v4.0 card from the [PTM site](https://mec.umn.edu/ptm). The card is not redistributed. The [public v4.0 file](https://drive.google.com/file/d/1H5eUrlxDpi2Sdmf5W9rCsjBRjttYPFZs/view), SHA-256 `c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410`, is accepted, and so is the archived copy whose SHA-256 is in the [manifest](manifest.json). The checks after that are the same. Both commands were tested on macOS arm64. Success ends in `VERDICT PASS`.

[Lean](lean/Decision.lean) proves conditional lower bounds on both lines and iterates them. The positive conclusion gives more than 710 mV in evaluation, more than 700 mV during restoration and at least 997 mV at launch. The upper guard needs the paper argument. The negative conclusion uses a fast-slice implication conditional on the guard. The [circuit reduction, storage, sensing and recovery analysis](PROOF.md#8-what-lean-proves) remain on paper. [Dependencies](evidence/lean.txt) · [Margins](evidence/schedule.txt) · [License](LICENSE)

**An AI wrote this package. No human has reviewed it.**
