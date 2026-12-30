# Search for counterexamples

Use `python3 -B more-rows/verify.py "$CARD" --search` from the repository root. The numerical part runs after the proofs and can take several minutes. It specializes the same [device formulas](../five-rows/tracegen.py) to binary64 points. [simulate.cpp](simulate.cpp) assembles two lines, four taps and both storage nodes of each group of identical cells. It solves implicit trapezoidal charge balance at each step, with a residual tolerance of 2×10⁻¹⁰ fC. It integrates a piecewise linear command for fixed delays and first-order poles and integrates the imposed current pulses directly. This is a separate integrator from the [earlier Euler search](../five-rows/search.cpp).

The baseline uses five remote lows, an idle head row, 20 Ω and the instantaneous 3.300 mA paper law. At 0.005 ps steps the first sample below 0.70 V was at 47.450 ps. The [exclusion proof](../five-rows/PROOF.md) establishes loss of the joint guard before 80 ps. It gives no exact crossing time.

The revised driver sweep uses six cases at each head/far split of the maximum count and 18 smaller selections per design. Half repeat after exactly 40 ps of precharge. Across the sweep cases include unanimous bits, a single low, mixed data, fixed gate offsets at ±30 mV, up to 36 attached rows per tap, resistance of 1, 10 or 20 Ω, low and high matched loads, unequal shunts, early, late and oscillatory continuous word lines, and controller parameter corners. The filters are direct, a pole or a delay at the listed lag. Each choice is fixed for the trial. Disturbances are constant or periodic 0.1 ps rectangular pulses every 10 ps. They spend at most .05 fC per storage node and .10 fC per head in every sliding window, with the same time origin across cycles. Cutoff is immediate and precharge conductance is 40 mS.

The table gives sampled extremes in volts, rounded to four decimal places, for a maximum step of 0.05 ps with extra steps at edge knots and subdivision on solver failure. H and L refer to the observed heads during [80,D]. Return is the largest absolute tap error at the end of precharge.

| Design | Trials | Tap min | Tap max | H min | L max | Storage error | Return |
|---|---:|---:|---:|---:|---:|---:|---:|
| 5 head only | 54 | .7875 | 1.0249 | .9961 | .8899 | .2242 | .0014 |
| 5 shared | 54 | .7986 | 1.0249 | .9961 | .8470 | .2249 | .0014 |
| 9 | 78 | .8029 | 1.0447 | .9980 | .8643 | .2215 | .0014 |
| 12 | 96 | .7797 | 1.0593 | .9987 | .8491 | .2248 | .0014 |

There was no sampled violation. The point law shares the device transcription with the interval check. Grouping identical cells exercises a subset of allowed variations. Time steps may exceed the response time, and neither the continuous path between samples nor numerical integration error is enclosed. The proof uses none of these traces.
