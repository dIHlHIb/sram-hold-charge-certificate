# Five remote lows cannot stay guarded through the first strobe

## Statement and input

At 3.300 mA per line, one admissible first launch makes it impossible to keep both taps of both lines in the **closed** interval [0.70, 1.10] V through 80 ps. This contradicts the joint read guarantee even if the ideal flag would be correct. Use the [paper](../paper/paper.tex), pp. 1–3, with the selection limit alone extended to five. Time starts at release. Units are V, ps, fC, fF, mA, mS and kΩ. Decimal bounds are rational.

Use the [capacity cell](../capacity/PROOF.md) and the [scalar branch rules](../read/PROOF.md#scalar-device-specification) at 1 V and 27 °C, with ideal rails, bodies and controls. Each of the six transistors per cell is 1 µm by 45 nm. Each storage node has an extra 0.2 fF. Both lines have the same row groups. Only the heads have supplies and unloaded observers. Use no mutual capacitance or additional charge store. Charge is evaluated at actual voltages. Each device permits the closed convex hull of joint terminal current limits, including storage observation errors up to 10⁻¹² V on storage inputs only.

* Use six attached rows. The only head row is idle. Select all five remote rows. Put L on the first line for all six cells. Start at the storage rails, all four taps at 0.997 V, all word lines off. For both lines use 20 Ω, head shunt 69.2023 fF, remote shunt 66.0115 fF. The attached counts (1,5) each lie in 1–36. Both values of Cᵢ + 0.7977 nᵢ equal 70. The upper expressions Cᵢ + 0.8623 nᵢ are 70.0646 and 70.323, below min(1.035 × 70, 82.6) = 72.45. Thus c = 70 works on each line. The first release allows storage error ≤ 0.25 mV and tap error ≤ 3 mV, including this endpoint. No initial equilibrium is required.
* On every cell set the physical offsets of both inverter devices with drain H to −0.030 V and those with drain L to +0.030 V. Set both access offsets to +0.030 V. The shifts precede pMOS normalization. Each selected word line rises linearly to 1 V in 0.01 ps, stays there through D = 80 ps, then falls linearly to zero at E = 84 ps. The idle word line stays at zero, so its effective gate is +0.030 V. Keep selection labels until E. Disconnect evaluation at E without charge injection and restore each head with 40(1−b₀) mA for 40 ps with all word lines off. Each waveform stays in [0,1] and is at full drive throughout [10,D]. The paper sets no minimum rise time.
* During evaluation inject −0.005 mA in **each signed storage coordinate** of each selected row, physically +0.005 into H and −0.005 into L. Withdraw 0.010 mA at the first head. All remaining inputs, including those before release and after cutoff, are zero. Each absolute integral over any sliding 10 ps is at most 0.050 fC per storage node or 0.100 fC per line head, including across switches. There is no remote injection. The signs use fixed data. The injections into H and L are separate budgets.

A concrete controller on both lines is

    C(b) = clip(5(1−b),−0.05,0.05) + clip(81.25(0.89−b),0,3.25).

It meets the instantaneous envelope, including full supply at b ≤ 0.85, at least 0.04 at b ≤ 0.99 and at most −0.04 at b ≥ 1.01. The exclusion also holds for any bounded member of that envelope measurable in time and continuous in head voltage, for C with fixed delay τ ∈ [0,1] and constant prehistory 0.997 V, or for T p′ + p = C with fixed T ∈ (0,2] and |p(0)| ≤ 0.05 mA. These are alternatives per line. There is no combined delay and pole.

Suppose there is a solution in the closed guard on both lines through 80 ps. Work only on this prefix. On the first line we will use either of the following consequences of the controls, with p always at most 3.300 mA.

1. Whenever the present head voltage is at least 0.89 V, p is at most 0.06 mA. This includes the general instantaneous envelope, even with no common lower bound on p.
2. Current p is at least −0.05 mA. As long as the head has stayed at or above 0.89 since release, p is at most 0.06. This follows for a delay from the constant launch history and the range of C. For τ = 0 use the present voltage. For a pole it follows by the positive exponential averaging formula including the initial value in [−0.05,0.05]. The initial weight is exp(−t/T) and the nonnegative command weights integrate to 1−exp(−t/T). The same comparison gives the full cap and lower bound.

Nothing more is required of the other line than the joint guard and the model. In particular its voltage can vary anywhere in the guard when taking device bounds. A policy allowed to supply full current at launch without these restrictions is outside the result.

## Reduction to two charges

Use b₀, b₁ for the first line, xᵢ = bᵢ − 0.70 and w = 50(b₀ − b₁) in mA. Let Pᵢ be physical shunt plus drain charge at tap i, I₀ the idle draw at the head and I the conductive current into one selected low drain. Use the upstream signed storage charges z = (−ΔQ_H, ΔQ_L), with inverter references at the rails at the actual offsets, and access source references at the rails with drain 1 and effective gate zero. In particular z need not be zero at launch. Use the following definitions in fC, with J in mA.

    B = 0.500 z_L + 0.120 z_H             J = I − B′
    X = P₀ − 49 − 0.080                  Z = P₁ − 49 + Σ B
    X = 70 x₀ + e₀                        Z = 70 x₁ + e₁.

The sum runs over the five selected lows and 49 = 70 × 0.70. The head residual e₀ is the idle drain charge minus 0.7977 b₀ and 0.080. The remote residual e₁ sums Qd − 0.7977 b₁ + B. These identities use the chosen shunts. The balance laws give almost everywhere

    X′ = p − 0.010 − I₀ − w,             Z′ = w − Σ J,
    w  = r (X − Z − e₀ + e₁),            r = 5/7.

Indeed P₀′ = p − 0.010 − I₀ − w and P₁′ = w − Σ I. All word-line feedthrough stays in terminal charge. The total charges X, Z and signed storage charges are absolutely continuous. No bound on the derivative of a terminal residual is used. In particular the wire cancels exactly in S = X+Z.

## Device checks

The interval program [certificate.cpp](certificate.cpp) includes the original capacity code. It first reruns the storage and port bounds, including the original fast contraction. See [the base proof](../capacity/PROOF.md) §§1–3 and [the two-tap reduction](../resistive/PROOF.md) §3. We use the following bounds.

* The original 32 signed charge bounds hold with the selected levels K0 and the idle ready levels K16. These levels are nested. The test starts every row in K16, enlarges only selected rows to K0 and tests the idle row with its own off atlas at K16. Each absolute input is at most its budget divided by 10, so the running excess is identically zero. The inequalities at a possible first contact test the outward flow, including the 0.005 budget per unit one-norm. The tested upper bound is strictly negative. At a contact all closed tiles accumulating from the left pass the test. Finiteness and integration exclude that contact. The initial test and the exclusion of the chart boundary are also rerun. In particular (1−H,L) of a selected row is covered by [−0.166,0.236] × [−0.096,0.321], and idle L by [−0.046,0.046].
* The original strict diagonal dominance checks precede tile removal. Adding shunts and summing line rows preserve dominance. On a segment at fixed controls the row of greatest absolute voltage change gives an inverse Lipschitz estimate. The resulting local continuous inverse and the compact convex current inclusion give local solutions as in the base proof. The instantaneous source is a bounded Carathéodory term. For positive fixed delays use steps no longer than the smallest positive delay, treating old voltages as known. Add the current of each pole as a state. On a guarded prefix the integrable derivative bounds, continuity of the controls, interior storage bounds and inverse estimate permit continuation up to guard contact. In particular a maximal solution ending before 80 while still in the open guard either reaches a boundary in the limit or can continue. A first contact only at 80 would give a closed guarded prefix including its endpoint. The contradiction below excludes this as well. It uses no uniqueness or extrapolation of the device law past the guard.
* On the original selected tiles, including during the rise, |J| ≤ 3 mA. The fixed idle access check gives |e₀| ≤ 0.03 fC and 0 ≤ I₀ ≤ 0.001 mA. At the exact rail start X lies in [20.76,20.82] and Z in [21,21.4].

For full drive let **a = t − 0.01** in ps. The following bounds apply from the indicated a onward. A is a per-cell current floor after subtracting 0.164 x₁. The other two columns apply to all five cells together.

| a | A | lower e₁ | upper e₁ = U |
|---:|---:|---:|---:|
|0|0.656|−2.84|2.60|
|1|0.684|−1.90|2.16|
|2|0.693|−1.35|1.90|
|3|0.702|−0.95|1.68|
|4|0.704|−0.68|1.56|
|5|0.706|−0.49|1.45|
|5.5|0.7074|−0.40|1.41|
|8|0.7091|−0.14|1.29|
|11|0.7100|0|1.21|
|16|0.7105|0.09|1.15|

Throughout full drive, A ≤ J − 0.164 x₁ ≤ 0.728. To compute this quantity let f_L be the inverter flow into L and I_s the physical current into the access source. Then

    J = 0.5 I + 0.5 (I + I_s − f_L + 0.005) − 0.120 z_H′.

Indeed z_L′ = f_L − I_s − 0.005. The channel cancels in I+I_s. The high flow in this formula includes its signed injection. The calculation is affine in joint currents and survives their convexification. Independent rows need no symmetry of solutions.

There is no projection from a simulated path. The fixed grid evaluates the four inverter devices with the physical offsets and both access devices at effective gate 1.030. It uses the full voltage rectangles above, with finer spacing near the limiting cells, including quarter-mV L bins. Both drain domains cover 700–1100 mV, in 2 mV bins on L, 10 mV on H. For 1−H and L, respectively, the cut points in mV are (−166,−50,40,236) and (−96,158,180,240,250,322), with consecutive spacings (2,1,4) and (2,1,0.25,1,4). The last L bin extends beyond 321. The resulting 197 × 417 closed rectangles have shared edges. The low current inequality is formed within a drain bin before taking the hull. Storage inputs to devices get 2×10⁻¹² V padding, covering the current allowance and the exact charge inputs. Charge is evaluated directly relative to the same fixed references. No inversion from sample voltages is used.

At a = 0 start with the original K0 levels enlarged by at least 0.05 fC in each direction of unit one-norm. The original strict K0 inequalities continue to hold independently of these new tests. For each of 32 half-ps steps move each threshold from c to d ≤ c linearly, then hold the last set. Keep a tile unless some interval lower projection exceeds its starting threshold. For direction n, if the ending threshold is still the original enlarged one the base result suffices. Otherwise every kept tile whose upper projection reaches d must satisfy

    sup n·z′ + 2(c − d) < 0.

The code proposes shifts and checks this inequality afresh, including unchanged tightened faces and the final hold. All exclusions are strict. At first equality the left limit lies in the starting bounds and has projection at least d. Any tile occurring arbitrarily close from the left contains that limit and must have passed the contact test. There are finitely many tiles. Thus throughout a short left interval the projection minus its moving level has strictly negative derivative almost everywhere. Its integral excludes equality, even at simultaneous contacts. At a knot close the preceding slice first. The charge and current bounds at a step use **all** tiles kept at its start, and hence cover its interior. All later levels are nested. The exported contact and range summaries are checked again in exact arithmetic. Printed decimal extrema only aid inspection.

## Cost of waiting for feedback

Write G = X−Z. During the rise |w| ≤ 20. In either control case S′ ≤ 3.29+15 and Z′ ≤ 20+15. In case 2 we also have X′ ≥ −0.061−20, S′ ≥ −0.061−15 and G′ ≥ −0.061−40−15. Integrating for 0.01 ps gives S < 44.1 and 2Z−1.6 < 44.1 at a = 0. Since 13.33 = 70(0.89−0.70)+0.03, X > 13.33 forces b₀ > 0.89. In case 2, X ≥ 20.76−20.061(0.01) > 13.33 throughout the rise. We also have S > 41 and G > −1.6 at a = 0 in that case.

**Claim.** At a = 5.5, S ≤ 26.15. Define W and g by linear interpolation.

| a | 0 | 1 | 2 | 3 | 4 | 5 | 5.5 |
|---|---:|---:|---:|---:|---:|---:|---:|
| W |44.1|40.9|37.7|34.4|31.1|27.8|26.15|
| g |−1.6|−1|−0.40|0|0.28|0.56|0.70|

On each piece put v = −W′, b = g′ and Δ = 2r(g_right+U+0.03), using the left-end device row. The six exact tests in [Five.lean](Five.lean) give

    W+g > 2(13.33),     5A − 0.05 > v,
    10A − Δ > v+b,      5A − 0.061 − Δ > b.

The first follows from the right endpoint since v>b.

**Case 1.** Maintain S < W and 2Z+g < W. At a first contact of the first bound, X ≥ (W+g)/2 > 13.33, hence b₀ > 0.89. Thus S′ ≤ 0.05−5A < −v on a left neighborhood. At a first contact of the second, G ≤ g, so 2w ≤ Δ there and (2Z+g)′ is bounded above by Δ−10A+b < −v at the limiting state. The strict bound persists just to the left by continuity of the voltages and charges, with the device floor valid a.e. there. Integrating excludes either contact, including a tie. Use the preceding piece at a knot.

**Case 2.** First maintain G > g. At equality G′ ≥ 5A−0.061−Δ > b in the same limiting sense. On the first three ps after the rise, S′ ≥ −4.1 by the upper J bound. Thus 2X = S+G > 41−3(4.1)−1.6 > 26.66. If S(5.5) ≥ 26.15, integrate S′ ≤ 3.29−5A ≤ −0.22 backwards on [3,5.5]. This gives

    2X > 26.15 + 0.22(5.5−a) + 0.28(a−3) ≥ 26.70.

Then b₀ has remained above 0.89 since release, so p ≤ 0.06 throughout. The comparison S′ ≤ 0.05−5A < −v on every piece contradicts S(5.5) ≥ W(5.5). This proves the claim in both cases. All further reasoning allows full current continuously.

## Propagation to 80 ps

Choose ρ = 100/100.82, k = (1−ρ)r and Y = X+ρZ. At a = 5.5 the lower bound on e₁ gives Z ≥ −0.40, so Y < 26.16. The choice 50(1−ρ) = 0.82ρ−50(1−ρ) makes the two voltage coefficients equal. For each remaining piece,

    Y′ ≤ 3.29 − 5ρA − 50(1−ρ)(x₀+x₁) ≤ −D − kY,
    D = 5ρA − 3.29 − k(U+0.03).

Here D denotes a local rate, distinct from the plateau end. Indeed xᵢ ≥ 0 and Y ≤ 70(x₀+x₁)+0.03+U. Integrating gives the following successive upper bounds.

| a | 5.5 | 8 | 11 | 16 | 74 |
|---|---:|---:|---:|---:|---:|
| Y (fC) |26.16|25.263|24.176|22.382|4.82|

For adjacent entries y,z over duration h the checked inequality is

    ky+D < (kz+D) P₆(kh),    P₆(s) = Σ from j=0 to 6 of sʲ/j!.

Multiplying the inequality for kY+D by exp(ka) makes the product nonincreasing. The left-end row supplies D>0. Since kz+D>0 and P₆(s) ≤ exp(s) for nonnegative s, this implies the strict bound at the next endpoint. No floating exponential is needed.

**Final comparison.** At t = 74.01, X ≥ −0.03 gives Z < 5. Write s = 80−t, initially 5.99. On this last interval

    Y < 3.4 + 0.24s

by the initial inequality and D+k(3.4)>0.24. Indeed the difference from that line has derivative bounded above by −k times the difference plus a strictly negative term. Use G = Y−(1+ρ)Z in the remote equation. With λ = (1+ρ)r,

    Z′ ≤ r(3.4 + 0.24s + 1.15 + 0.03) − 5(0.7105) − λZ.

The constant term is below −0.121 and λ(0.121) > r(0.24). Thus the derivative of Z−0.121s is at most −λ times that difference. The initial difference is less than 5. Multiplication by the positive integrating factor exp(λ(t−74.01)) and λ > 1.42 give at t = 80

    Z < 5 / P₆(1.42 × 5.99) < 0.004 fC.

But Z = 70 x₁ + e₁ ≥ 0.09 fC. This contradiction rules out the simultaneous closed guard through 80 ps. By continuity the open guard must already fail before the strobe. The reasoning does not identify the first exiting tap. It does not require that any voltage after exit be defined. In particular there is no conclusion about a flag error or flipped cell.

## What the count means

For each controller family, define K as the largest integer for which **every nonempty selection of at most K available rows** is guaranteed for all allowed data, offsets, inputs and matched loads. The [instantaneous theorem](../resistive/PROOF.md#1-statement) and [fixed-delay theorem](../delay/PROOF.md#1-circuit-timing-and-history) give K ≥ 4. The pole result additionally uses [the separate filter proof](https://github.com/dIHlHIb/sram-write-cycle-device-margins/blob/f958d9c9097e5856738df799c8d2fe1decbb8ebb/margins/FILTERS.md) with [the T2p assumptions](https://github.com/dIHlHIb/sram-write-cycle-device-margins/blob/f958d9c9097e5856738df799c8d2fe1decbb8ebb/margins/PROOF.md) at zero widening. It requires a reset at every launch. These are positive results for the 1–36 per tap load class, including the very same six attached cells and shunts. Changing the number selected leaves the number attached and the shunts unchanged. The two-tap model borrows the cell law from the lumped proof, without imposing the lumped column size, load or 50 ps timing.

The positive results give the open guard, bit preservation and both flag margins throughout [80,D] for the ideal 0.950 V test, with immediate cutoff and at least 40 ps restore. They include D = 80. The five-row witness belongs to every proposed guarantee K ≥ 5. Therefore K = 4, both across the class and for this particular attached layout under the same universal quantifiers. This inference needs no monotonicity of device responses. It makes no claim about exactly six or more selected rows, restricted data, every individual layout, the 32+32 example at 80 ps or a different driver. The older 434 ps exclusion for arbitrary capped policies has a different scope.

## Model identity

Use the PTM 45 nm HP comparison law fixed by [the original reader](../capacity/src/card.cpp) and the selected decimal parameters. The [public file](README.md#replay-from-the-repository-root) and the [archive](../capacity/manifest.json) have different SHA-256 digests. The archive digest is `67416a8a667c8e78398de4fc5500bb76cac63bb632de0cc0d3d5d49747d0a183`. The byte difference is unresolved. Neither a card nor its parameter table is included.

For either input the replay checks the reader’s value digest `e1a3fde4d8cf5cb7` and the generated header SHA-256 `e79c1b3053b73fe0fbe41ae810771661da0deae79451856a2d80af8b2a1c7ee6`. It checks the 162 used decimals as exact fractions against outward intervals around their binary64 values. These intervals contain every decimal rounding to the same reader values. All such values are covered together. Relating the public file to the paper through the repository’s value digest assumes that the selected values match at that precision. A matching digest and reproduced port table alone cannot prove identity of the files. Supplying the archived card tests its decimals directly.

## Replay and trust

See the [one-command replay](README.md#replay-from-the-repository-root). It uses this repository’s capacity source, coverage and port table. It regenerates the new bounds from the card on every run. Simulations are optional and furnish no proof input.

* [certificate.cpp](certificate.cpp) first repeats the storage and port checks. It then computes fixed-offset intervals and rechecks each proposed contraction. A face record gives the step, direction, retained and candidate counts, old and new levels, largest candidate flow and largest upper projection among the remaining tiles. Each maximum starts at −1000, a conservative floor for an empty set. A range record gives the step and the two endpoints apiece for the adjusted current and five-cell residual. Values are written as exact binary64 hexadecimal literals.
* [ledger.py](ledger.py) checks continuity of the 32 chains, nesting, excluded maxima and inward drift, and the 33 range comparisons, using integers in units of 2⁻¹²⁸. [compare.py](compare.py) compares the printed device table with the C++ thresholds and uses fractions for the scalar argument. The replay also checks rejection of a stronger terminal floor and of 3.4 mA in this sufficient test. Neither rejection is a physical limit.
* [Five.lean](Five.lean) checks the scalar inequalities. [Audit.lean](Audit.lean) supplies the predicates for the 1,056 face records and the ranges. The generator joins them with the reconstructed records in Check.lean. Running Lean 4.19.0 checks these closed decisions by kernel reduction. A byte comparison of that input alone is a reproducibility check. The replay reports separately whether the kernel ran.
* The circuit law, current conventions, storage proof, interval code, tile coverage and completeness of the exported maxima remain outside Lean. So do existence, continuation, the links between equations and bounds, the continuous comparisons and the use of the earlier positive results. The replay trusts the source transcription, compiler, ordinary IEEE binary64 with round-to-nearest and gradual underflow, correctly rounded square root, decimal conversion and the checking implementations. It does not rebuild the upstream positive theorems.

With `--search`, [tracegen.py](tracegen.py) specializes the same formulas to point evaluation. [search.cpp](search.cpp) groups identical cells, steps the physical charges by explicit Euler and solves for voltages after each step. The sweep uses a 0.2 ps rise, 0.1 ps steps, 56 selected placement and data classes, constant inputs and ten phases of periodic 0.2 ps pulses. The separate witness trials use the stated 0.01 ps rise with 0.01 and 0.005 ps steps. The two additional stress controls force immediate full supply or switch discontinuously below 0.89 V. Neither is a paper controller. The search stops at the first sampled lower crossing or 80 ps. It gives no certified crossing time.
