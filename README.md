# sram-hold-charge-certificate

A six-transistor SRAM cell is holding a bit. Noise pushes charge into its two
storage nodes. How much can it push, on both nodes at once, over and over,
without any time limit, and still never flip the bit? This repository proves such
a number for **one modelled cell**. Example: at a 0.56 V supply, with each of the
six transistors mismatched by up to ±30 mV at its gate, **0.122875 fC of
absolute disturbance charge per storage node in every sliding 10 ps** is safe
for either sign of locally integrable current, including arbitrarily narrow
pulses, for unlimited time. Ideal impulses are excluded. Both bit lines may
move anywhere in [0, 0.56] V, continuously except for finitely many jumps
on each bounded time interval. A jump requires both one-sided limits
at positive times. Keep both total storage charges
fixed through a jump. Follow the connected voltage branch as the line pair moves along
straight segments from its left limit through its specified value to its
right limit. At time zero use only the outgoing segment. Neither storage node ever reaches half
supply. It is a guarantee in one direction: more
charge may or may not flip the cell. It is a statement about a mathematical
transistor model, **not about silicon**.

**AI-produced, not reviewed by a human.** The mathematics, the code, the text
and the separate check were all produced by AI systems. **Built only on macOS
arm64.**

**Corrected on 31 December 2026:** one step of the written proof, at jumps of the bit
lines. No number changes. See [the correction](#correction-of-31-december-2026).

Lean proves conditional retention. Interval programs enclose the device law. The inverse charge map, jump rule and existence argument are developed on paper in [PROOF.md](PROOF.md).

[Conditional bounds for multirow SRAM reads](paper/paper.pdf) brings together the conditional two-tap read proofs and the [separate write and margin results](https://github.com/dIHlHIb/sram-write-cycle-device-margins). In the specified model, the stated feedback and restart conditions allow any one to four rows, even all remote, with a 3.300 mA evaluation cap per line. Under sustained drive through 434 ps, a particular five-row input defeats the guard for every policy with that cap, the same charge stores and a continuing solution. The [five-row extension](five-rows/README.md) closes the 80 ps question for the paper’s feedback laws. One allowed matched load and input, with five selected remote rows and one idle head row, defeat the joint guard before the first strobe. Arbitrary capped policies at 80 ps remain open. Guard loss alone does not establish a wrong flag or a bit flip. The write result has its own line and driver requirements. The paper and checker used AI extensively. Independent AI checks re-derived parts of the underlying arguments. No human expert or journal has reviewed this paper.

The [higher-current read extension](more-rows/README.md) changes the evaluation feedback. At 80 ps the same matched two-tap cell and load model admits any one to five rows with a revised head driver per line, or up to twelve with a local boost at both ends. These conditional results lift the 3.300 mA cap. The twelve-row example assumes a 5 fs response time. Driver implementation and silicon feasibility remain open.

The [second transistor card](second-card/README.md) repeats the read and hold bounds with the PTM 32 nm HP model at 0.9 V: any one to four rows with a 3.300 mA cap per line, sensing at 50 ps, and 1.029 fC per storage node in every 10 ps for hold. The comparison planned at 1 V failed the certificate checks with the original settings. The 0.9 V point and its clock were chosen after that.

Run `python3 paper/check.py` for the saved-data arithmetic. See the [proof boundary and licences](paper/README.md).

## The table

`B` is the proved absolute charge per node in every sliding 10 ps window.

| VDD (V) | gate offsets, six independent | B (fC per node per 10 ps) | decision repeated by a second AI session |
|---:|---:|---:|:---:|
| 0.55 | ±30 mV | 0.109510 | |
| **0.56** | **±30 mV** | **0.122875** | yes |
| **1.00** | **±30 mV** | **1.254** | yes |
| 0.59 | ±60 mV | 0.116191 | |
| 0.60 | ±60 mV | 0.129091 | |
| 1.00 | ±60 mV | 1.165 | |
| 1.00 | ±10 mV | 1.314 | |
| 1.00 | zero | 1.498 | yes |

Every row passes the checker and the separate audit program with its `1e−12`
rounding allowance, and both reject it with `B` raised by 1 %.

Each entry is a lower bound found at that supply. There is no claim of a maximum,
of monotonicity in the supply, of a minimum supply, or of anything between the
rows. Other rows, mostly at lower supplies or wider offsets, were computed but
not confirmed, and none of them is claimed.

**1.498 fC is for zero offsets only.** With ±30 mV offsets the values are
1.254 fC at 1 V and 0.122875 fC at 0.56 V.

## Correction of 31 December 2026

**What was wrong.** The bit lines may jump. Section 7 of [PROOF.md](PROOF.md) argued
that at the first contact with a face the node voltages lie in every tile visited
just before. That is false if a bit line jumps at exactly that instant, because the
node voltages then jump too.

**Since when.** Since the first version, 28 December 2026.

**What it changes.** The proof now uses the stored charge, which does not jump and
which stays in the closed charge box of each of those tiles. The definition of a
solution at a jump and the existence argument, both missing or only asserted, are
written out. A new conditional Lean theorem, `first_contact_jumps`, covers the
corrected step. The finite test that the programs run is the same, so **no
published number changes**, here or in the [second card](second-card/README.md),
whose hold bound uses the same section. The read packages do not allow voltage
jumps on their controls and are not affected.

## Exactly what is claimed

For one fixed compact-model **comparison law**, no disturbance with at most `B` of
absolute charge per node in every sliding 10 ps ever flips the bit, under all of
these conditions:

* 27 °C;
* all six transistors 1 µm wide (the fC values belong to this size), 45 nm drawn
  length, and 0.2 fF extra capacitance on each storage node;
* word line exactly 0, ideal supply, ground and transistor bodies;
* each bit line anywhere between 0 and the **row's** VDD, independently, moving
  continuously except for finitely many jumps in any bounded time, with the
  fixed-charge continuation through each jump specified above;
* locally integrable current injected only at the two storage nodes `Q` and `QB`, zero before time zero;
* six independent, constant gate-voltage offsets within the stated box (a voltage
  source in series with each gate);
* start with each storage node within 0.25 mV of its stored rail (the start
  rectangle that the checker prints always contains this square).

The precise statement and its proof are in [PROOF.md](PROOF.md).

## Who shows what

The step from a checked row to the guarantee is also written in Lean 4
([lean/](lean/README.md)) as a conditional theorem. **The interval evaluation of
the device law is NOT in Lean**: what Lean proves starts from the numbers that
evaluation is supposed to deliver, taken as hypotheses.

| | |
|---|---|
| **Lean proves** (`lean/`) | Given a `RowCertificate`, the stated input and device hypotheses and a solution with continuous node voltages starting within 0.25 mV of the stored rails, the high node stays above half supply and the low node below it. A second theorem, `first_contact_jumps`, allows voltage jumps if every exit from the chart meets its boundary at the same charge. That condition, existence and the full start rectangle are justified on paper. |
| **The interval program computes** (`src/`) | outward-rounded enclosures of the law's charge and current on every tile, the start set, the face levels, and the comparisons that decide a row |
| **The independent audit re-checks** (`audit/`) | only those comparisons, with its own sums in ordinary floating point and a `1e−12` allowance; it takes the enclosures from the interval program |
| **Only assumed** | the device law (the comparison law stands for the cell), ideal supply, ground and bodies, word line at 0, at most `B` per node in every sliding 10 ps |

No Lean proof reads the program's output, and **no run of the C++ is turned into a
Lean certificate**: no `RowCertificate` is constructed for any row. That the computed numbers satisfy the
hypotheses of the Lean theorem rests on the C++ code. The existence of a solution
is argued on paper ([PROOF.md](PROOF.md), section 7), and the compiler and
arithmetic assumptions are in its section 8.

## What it does not say

* **Read is not covered by this table.** A separate package, [read/](read/README.md), treats one read protocol at 1 V with its own proof.
* [capacity/](capacity/README.md) gives a 0.70–1.10 V guard for up to four rows under its 3.300 mA clamp protocol. For five equal bits, one adverse choice of offsets and disturbances with both loads at 90 fF and full drive from 10 through 434 ps defeats every policy under that cap with a continuing solution and no extra reservoir. Lean checks the lower voltage comparisons and the conditional charge exclusion. The circuit reduction and the upper guard are on paper.
* [resistive/](resistive/README.md) puts a resistor of up to 20 Ω between the head and the far half of each line. For one model cell, any one to four rows can still be selected with one 3.300 mA clamp per line, even if all four are at the far tap. The lines are modelled with two taps each. Lean checks the numerical inequalities. The circuit argument is on paper.
* [delay/](delay/README.md) lets the clamp of that two-tap model react to a voltage up to 1 ps old, with a delay that is constant during one evaluation. The same cap, sampling time and precharge still work for any one to four rows. Lean checks both voltage guards and both readouts during evaluation for the stated charge model. Precharge, storage and repeated reads are argued on paper. A lag, jitter and silicon are not covered.
* **These results do not connect into one read chain.** This table needs the word
  line off, the read packages report voltages on unloaded lines, and nothing here
  establishes the held inputs and precharged drains that the separate
  [comparator certificate](https://github.com/dIHlHIb/voltage-time-comparator-certificate)
  assumes, so no path from a stored bit to a latched decision is proved.
* Nothing about write, a word-line edge during hold, power-up or a change of
  supply. A separate package, [sram-write-cycle-device-margins](https://github.com/dIHlHIb/sram-write-cycle-device-margins), treats writing the
  1 V cell and how far the line currents of the read guards may move.
* **Nothing about silicon, about a foundry process, or about ngspice itself.** The
  law is built from a public *predictive* card and is not asserted to equal any
  simulator.
* Nothing about other transistor sizes, temperatures, loads or cells.
* Nothing about supply or ground bounce, body noise, word-line noise, or charge
  injected anywhere else.
* The bit lines are free only between 0 and the row's VDD. A 1 V precharge on a
  cell at 0.56 V is not covered.
* The offsets are fixed mismatch, not noise, process corners or card changes.
* Currents are functions of time. Arbitrarily narrow pulses are covered; an ideal
  impulse (infinite current) is the limit and is not itself covered.
* How close each `B` is to the smallest disturbance that flips the cell is not
  stated: no program that searches for flips is in this repository. The proof
  forbids even reaching half supply, which is stricter than not flipping.

## The separate check

A second AI session, given the result, wrote its own programs. It repeated the
barrier decision for four cases (the three rows marked "yes" and one further
coarser-grid case) with no failed contact, and saw them rejected when `B` was
raised by 1 % (three cases tried); compared the law with the tile intervals at
15.5 million points (none outside); and searched for disturbances that leave the
certified region (none found). Of those programs only the audit is in this
repository, so the sampling and the searches cannot be rerun from it. Their
limits: the tile intervals come from the checker and were tested by sampling, not
derived again by other interval code; the sampling and the searches used the same
transistor code (with their own circuit assembly), so they would not reveal a
transcription error in the law; the searches with offsets were thin. It is not
peer review.

`audit/audit.cpp` is its audit program, changed in how it takes its input and
reports its result. It uses ordinary floating point; its `1e−12` allowance
was chosen, not derived from an error analysis. `./check.sh` runs it on every row
it proves.

## Run it

**The model card and its table of values are not in this repository. Get the card
yourself from PTM**, the [Predictive Technology Model site](https://mec.umn.edu/ptm) ("45nm
PTM: HP" under bulk CMOS). You also need a C++17 compiler.

```sh
./check.sh /path/to/45nm_HP.pm          # the 0.56 V and 1 V ±30 mV rows + audit
./check.sh /path/to/45nm_HP.pm --all    # then the other six rows
MATHLIB_ROOT=/path/to/mathlib4 ./check.sh /path/to/45nm_HP.pm   # and the Lean proofs
```

The Lean step needs Lean 4.19.0 (on `PATH`, or named by `LEAN`) and a built
Mathlib v4.19.0 named by `MATHLIB_ROOT`. Without `MATHLIB_ROOT` the script says
`SKIPPED` and the proofs are not checked. The Lean proofs need no model card and
can be run alone with `lean/check.sh`.

On the machine used the default run took 34 s, or 80 s with the Lean step.
`--all` needs about 6 more minutes of processor time (more wall time on a busy
machine) and about 70 MB in `build/`. The C++ part uses one thread and well under
1 GB. Logs go to `build/`. Tested only on arm64 macOS with Apple clang. Set `CXX` to choose a compiler; it needs IEEE binary64 without
extended precision.

## The law and its numbers

The transistor equations in `src/` were written for this work, following the
BSIM4 4.8 formulation. **No BSIM source code and no model card is included.**

The parameter values are those of the **PTM 45 nm high-performance bulk card**
(header "PTM High Performance 45nm Metal Gate / High-K / Strained-Si, nominal
Vdd = 1.0V"), from the [Predictive Technology Model site](https://mec.umn.edu/ptm)
("45nm PTM: HP" under bulk CMOS). That site states no permission to redistribute
its files. `src/card.cpp` reads the values the law uses,
turns them into `build/params.inc` and checks a digest over them
(`e1a3fde4d8cf5cb7`); a card in which any of these values differs is
refused. Other card entries are not compared: the law fixes them itself (for
example `cgidl`, `dvt0`, `a0`), so the table does not depend on them.

Three copies give that digest: the [public v4.0 file](https://drive.google.com/file/d/1H5eUrlxDpi2Sdmf5W9rCsjBRjttYPFZs/view)
(SHA-256 `c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410`), an
archived one with `version = 4.0` in its header lines (SHA-256
`67416a8a667c8e78398de4fc5500bb76cac63bb632de0cc0d3d5d49747d0a183`) and the one
used in the work, which sets `version 4.8.0`, `cvchargemod 1`, `rbodymod 0`,
`rgatemod 0` (SHA-256
`42f411f1a4b2ba5871a7a0fa68448073c0c2bdc01a6a69c20e03e3f20e7689c2`). Those
switches do not enter the law, which is fixed by the code and the values.

Please credit the model: W. Zhao and Y. Cao, "New generation of predictive
technology model for sub-45nm early design exploration", *IEEE Trans. Electron
Devices* 53(11), 2006; and BSIM4 is the work of the UC Berkeley BSIM group.

## Prior work

Found in a scoped search during the work. **It does not establish priority.** The
summaries are from that search.

In the comparison below, “any waveform” for this result means a locally
integrable current subject to the sliding absolute-charge budget above.

* Song, Yu and DinakarRao, TCAD 2014:
  [SRAM reachability under transistor variation](https://mason.gmu.edu/~spudukot/Files/TCAD14.pdf)
  (40 nm, threshold shifts as linearised added drain currents, finite read and
  write tests). The closest circuit-level precedent found.
* Song, Yu, Dinakarrao and Shi, ISPD 2013, §4.3:
  [reachability with threshold variation](https://mason.gmu.edu/~spudukot/Files/Conferences/ISPD13.pdf),
  which already checks **hold** under injected current: one node, 12.5 ns, 5 %
  threshold variation, recovery at 300 µA and a flip at 315 µA. Here the budgets
  apply to both nodes, for any waveform and without a time limit.
* Miller and Brewer, DATE 2013:
  [formal variation bounds](https://past.date-conference.com/proceedings-archive/2013/PDFFILES/10.5_3.PDF),
  SAT-based study of SRAM steady states.
* Dong, Li and Huang, ICCAD 2008:
  [SRAM dynamic margin](https://www.cecs.uci.edu/~papers/iccad08/PDFs/Papers/05C.1.pdf),
  which already discusses injected current and the hold separatrix.
* Garg, Li and Khatri:
  [critical charge of a held cell](https://people.engr.tamu.edu/sunilkhatri/projects-web/papers/rg-sramseu.pdf)
  for a double-exponential strike, simplified gate model compared with PTM 90 nm
  HSPICE.
* General methods: Prajna, Jadbabaie and Pappas,
  [barrier certificates](https://web.mit.edu/~jadbabai/www/papers/TAC05-Barrier.pdf);
  Sontag, [integral input-to-state stability](https://sontaglab.org/FTPDIR/iiss.pdf).

No comparable demonstration of the joint claim (all admissible current shapes, all offsets in
a box, free bit lines, unlimited duration) was found. The contribution claimed is
narrow; this is neither a first SRAM verification nor a guarantee for silicon or
a commercial simulator.

## Files

| | |
|---|---|
| `PROOF.md` | the statement and the argument |
| `check.sh` | build and run; the table of rows with grid and face settings |
| `src/card.cpp` | reads the model card values |
| `src/law.hpp`, `src/device.h`, `src/jet.hpp`, `src/clip.h` | the transistor law |
| `src/interval.h` | outward-rounded interval arithmetic |
| `src/enclose.hpp` | the cell and its tiles |
| `src/start.hpp` | the start set |
| `src/proof.hpp` | faces, search and decision |
| `src/check.cpp` | proves one row |
| `audit/` | the separate audit |
| `lean/` | the conditional theorem in Lean |

The MIT licence applies except for the [paper text](paper/LICENSE-TEXT.md), which uses CC BY 4.0.
