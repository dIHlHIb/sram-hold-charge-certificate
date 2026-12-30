# Reading up to four SRAM rows with 1 ps of clamp delay

**The 3.300 mA evaluation cap, 80 ps sampling time and 40 ps precharge still work in this two-tap comparison model.** The feedback delay may be anywhere from zero through 1 ps. It must be **constant during one evaluation**. Each line and each new evaluation may use a different constant.

**An AI wrote this package. No human has reviewed it.**

Only the evaluation clamp sees an old head voltage. Launch, switching at deselection and precharge are immediate. The clamp can sink current. Use exactly this law, in mA, with v the head voltage in V at time t − τ.

    k(v) = clip(5(1 − v), −0.05, 0.05)
    j(v) = clip(81.25(0.89 − v), 0, 3.25)
    p(t) = k(v) + j(v)

## What the observer sees

| Quantity | Guaranteed bound in V | Margin to requirement |
|---|---:|---:|
| Either tap through the end of evaluation | > 0.703000 | > 3.000 mV above 0.70 |
| Either tap through the end of evaluation | < 1.053636 | > 46.364 mV below 1.10 |
| Head, all selected terminals high, from 80 ps through D | > 0.970493 | > 0.493 mV above 0.97 |
| Head, one or more selected terminals low, from 80 ps through D | < 0.929300 | > 0.700 mV below 0.93 |
| Either tap, absolute error from 1 V after 40 ps of precharge | < 0.004179 | > 0.321 mV inside the 4.5 mV allowed at the next launch |

The read margins are small. The ideal observer draws no current. With complementary lines the two high flags give AND and NOR when a stored one puts a high terminal on the first line.

## Conditions to check first

- Use the 1 V, 27 °C, equal-width 6T comparison cell and the device, charge, offset and noise assumptions of the base resistive package. Each transistor has width 1 µm, length 45 nm and its own fixed gate shift within ±30 mV.
- Group each line into two equipotential taps, with 1–36 rows per tap and one positive resistor of at most 20 Ω. Both lines use the same row groups. Only the head has a supply and line disturbance. There is no mutual capacitance.
- On each line the **same** c ≥ 70 fF must satisfy the following load match at each tap, with n attached rows and external shunt C in fF.

      c ≤ C + 0.7977 n ≤ C + 0.8623 n ≤ min(1.035 c, 82.6)

  Equal 45–55 fF shunts with 32 rows per tap are one example.
- Select one to four distinct available rows, possibly all remote. Other word lines stay at zero. Each selected word line starts at zero, stays continuous in [0, 1] V, lies in [0.98, 1] V from 10 ps through D ≥ 80 ps and is zero at E, with D < E ≤ D + 4 ps. Keep its selection label through E. Then keep all word lines off and apply head precharge with bounded measurable conductance at least 40 mS for at least 40 ps. The current cap applies to evaluation.
- In **every** sliding 10 ps, limit absolute disturbance charge to 0.10 fC at each line head and 0.05 fC per storage node. Budgets persist through phase changes. See [the proof](PROOF.md) for initial conditions, history and the device inputs.

## Scope and checks

[Certificate.lean](Certificate.lean) proves the first four rows of the table for each line of the integrated charge model. Both voltage guards hold on [0,E]. The read bounds require a time in both [0,E] and [80,D]. The theorem also accepts shorter prefixes and zero selected terminals. The finite first-ps calculation is included in Lean. The load match, the launch state (each tap within 4.5 mV of 1 V, the head above 0.89 V during the preceding 1 ps), device and residual-charge intervals, storage faces and disturbance-history properties enter as hypotheses. The residual-charge intervals and the storage bound at high cell current come from the base device run. The public port table does not contain them. The paper argument covers the reduction to these inputs, precharge, storage, continuation and repeated reads. No device run is part of this replay.

Use Python 3.10 or newer with the standard library, a local Lean 4.19.0 executable on PATH or in LEAN, and an absolute LEAN_PATH for a built Mathlib v4.19.0. Run from this directory.

```sh
python3 -B replay.py
```

The checker uses a fresh temporary directory, one compiler thread, low priority and warnings as errors. It checks the dependency reports and runs the separate fraction calculation. For the latter alone use `python3 -B check.py`. Its output label “lag” refers to the pure delay calculation. Neither command installs packages or requires a device card.

**1 ps is a chosen proof target.** The largest safe delay and the feasibility of this circuit speed are unknown. This gives no guarantee for jitter within an evaluation, RC lag, slew limits, a different clamp, distributed wiring, sense-amplifier loading, other supplies or temperatures, yield or silicon. [The first-order calculation](NEXT.md) explains why a 1 ps pole needs a separate argument.
