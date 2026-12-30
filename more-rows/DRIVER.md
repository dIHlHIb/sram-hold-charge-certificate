# Actuator, tolerance and hardware cost

## Guaranteed envelope

The head command is the **sum of keeper and boost**. The far command, when present, is the local boost alone. A minimum is a guaranteed lower bound on that total at the specified local voltage. Actual commands can be higher. The current delivered at the same instant may be lower because of response time.

Each line uses a head keeper and boost. The shared five-row option, nine and twelve add one boost at the far tap of that line. The two lines act independently. Commands are bounded, continuous in local voltage and measurable in time. Deliveries are locally integrable. Delivered current is allowed to lag. All currents below are per line in mA. A positive current charges the line.

| Maximum rows | head command min | far command min | f (V) | on (V) | off (V) | up (V) | keep | ceiling | head tracking (fC) | far tracking (fC) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4.470 | absent | .114 | .890 | .0101 | .0101 | .047 | .055 | .250 | 0 |
| 5 shared | 2.800 | 2.800 | .161 | .846 | .0101 | .0101 | .047 | .056 | .750 | .750 |
| 9 | 7.600 | 7.600 | .153 | .863 | .005 | .005 | .085 | .094 | .065 | .065 |
| 12 | 12.300 | 12.300 | .160 | .847 | .00025 | .005 | .081 | .086 | .065 | .065 |

* Apply each test at the voltage of its **own** tap. For each present tap at b≤1−f the total command is at least the tabulated minimum. For b₀≥on the head command is at most ceiling−.001 with a helper or ceiling otherwise. For b₁≥on the helper command is at most .001 regardless of b₀. An absent helper has zero command and delivery.
* At b₀≥1+up the total head command is at most −.041. The keeper command alone is at least keep for b₀≤1−off and everywhere at least −.055 for five or −.050 otherwise. All applicable tests hold together, with a positive voltage neighborhood beyond each threshold, uniform in time. Both commanded and delivered boost currents are nonnegative.
* For each tap let the integral of command minus delivery, starting from release, have range (maximum minus minimum) no larger than its tracking width throughout evaluation. The head keeper by itself must also have range ≤.030 fC for the shared five-row option and ≤.005 fC otherwise. This allows nonzero delay and settling error. Independent persistent gain or offset error is part of the permitted command envelope. A constant additional unaccounted delivery bias cannot be charged to a finite tracking width indefinitely.
* At E disconnect all evaluation branches immediately, including any filter tails, and switch back to the original head-only precharge. Each new release needs the stated initialization or an independent check of the tracking bounds for that evaluation. As in the base protocol switching is current-only. Precharge can exceed every evaluation rating. The old 3.300 mA evaluation limit is explicitly lifted. Nothing here changes the release clock, word-line amplitude or edge windows.

## One finite-response example

For a positive saturation B, the boost command can be

    clip((u−b)/(u−l),0,1) min(B, G max(1−b,0)) + leakage.

Use leakage in [0,.0005] mA, even when off. Use the following independent ranges in volts, mS and mA. The endpoints l,u are the unity and zero points of the multiplying factor. G is a finite on-conductance. The limiter has a permitted current range. Both knees can wander anywhere in their intervals.

| Rows | l | u | G | head B | far B |
|---|---:|---:|---:|---:|---:|
| 5 | .8868 ± .0005 | .8892 ± .0005 | 40–48 | 4.43–4.80 | absent |
| 5 shared | .8405 ± .001 | .8445 ± .001 | 18–22 | 2.80–2.89 | 2.80–2.89 |
| 9 | .850 ± .002 | .860 ± .002 | 51–60 | 7.60–8.00 | 7.60–8.00 |
| 12 | .8415 ± .001 | .8455 ± .001 | 78–90 | 12.30–12.80 | 12.30–12.80 |

Keeper command is clip(g(1+δ−b),−s,k), with s in [.043,.050] mA. The first row includes the original g=5 mS, s=k=.050 mA, δ=0.

| Rows | g (mS) | k (mA) | absolute δ | example common maximum lag |
|---|---:|---:|---:|---:|
| 5 | 4.9–5.2 | .047–.054 | .30 mV | .045 ps |
| 5 shared | 4.9–5.2 | .047–.054 | .30 mV | .250 ps |
| 9 | 19–23 | .085–.092 | .25 mV | .0075 ps |
| 12 | 380–450 | .081–.084 | .020 mV | .005 ps |

Filter each branch independently by a fixed first-order pole with any time constant from zero through the listed value. For positive τ use τ i'=command−i. For positive pole times start each boost at zero and each keeper within its possible output interval at every launch. A zero time uses the command directly. The output stays between branch extrema and the tracking primitive is τ times the output change. Summing ranges therefore costs at most .045(4.8005+.104), .250(2.8905+.104), .0075(8.0005+.142) or .005(12.8005+.134) fC at the respective heads. The keeper alone fits its individual budget. For a fixed pure delay τ with in-range prehistory the primitive is the integral of command over [t−τ,t] minus the integral over [−τ,0]. Its range is at most τ times the branch span. For a cascade it suffices that the sum of delay and pole times on each branch fit the corresponding row. The stage errors telescope and their ranges add. Arbitrary jitter is covered only if it satisfies the integral test. A pole is a finite dynamical example in the model. These very short times are sufficient limits for this proof. They are not predicted achievable circuit speeds.

At b=1−f+.0001 V the lower bound on boost alone is min(B_min,G_min(f−.0001)). It is 4.430, 2.800, 7.600 and 12.300 mA respectively. The corresponding guaranteed **head totals** including keep are at least 4.477, 2.847, 7.685 and 12.381 mA. The proof uses the weaker head floors 4.470, 2.800, 7.600 and 12.300 mA. For instance, a 4.800 mA limiter can still be conductance-limited at .886 V. The claim concerns the current floor, without requiring saturation of every limiter.

Off conditions hold from on−.0001. Keeper activation holds with .0001 V of room for five and nine and .00001 for twelve. Summed positive evaluation currents are bounded by 4.855, 5.835, 16.094 and 25.686 mA per line respectively, including leakage. Both lines could draw concurrently. No lower bound on required energy is inferred. With D=80 and E≤84 the corresponding positive source-energy bounds at 1 V are 407.82, 490.14, 1351.896 and 2157.624 fJ per line for evaluation alone. Auxiliary bias power is outside the model.

## What would have to be built

The baseline defines a transfer law, without a transistor schematic. With adjustable knees and sufficient output width, five needs zero extra control branches or new sensing taps. Simply increasing width without changing the transfer curve has no such certificate. With a fixed implementation both sizing and an altered gain/reference may be needed. The original 50 µA keeper can remain on the head-only design. For shared five, nine or twelve allow one new far-end sensor and pull-up per line, two per differential pair, with a shared bias reference if available.

A budgeting example per helper is a five-device differential stage with active load, one output pMOS and an enable switch, seven devices per line before bias generation, current limiting, additional gain or trimming. This is an illustrative count. No transistor count or delay has been validated by layout or transistor simulation. The certified cost is the number of ports, conductance and current envelopes. Added capacitance must fit the given shunts. Extra signal-dependent charge would need separate residual accounting.

The ±30 mV box applies to the six transistors of every memory cell. An uncompensated ±30 mV shift of the new sense threshold is **outside** these interface guarantees. Supply rails, the ideal observer, the two-node reduction and the switching model are inherited idealizations. Especially at twelve, the 20 µV keeper offset and 5 fs full-branch response make a physical implementation an open question.
