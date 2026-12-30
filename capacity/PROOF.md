# Row counts within a voltage guard

An AI wrote this package. No human has reviewed it. This is a proof for a fixed comparison model. [Section 8](#8-what-lean-proves) maps the charge comparisons to Lean and identifies the analytic hypotheses. Units are V, mA, ps, fC, fF and mS. One mA for one ps transfers one fC.

## 1. Statement

Connect 64 cells to one pair of equipotential lines with fixed, possibly different external shunts of 90–110 fF each. Supply is 1 V at 27 °C. Each stored high node H has an inverter pull-down and pull-up gated by the low node L, and vice versa. Sources and bodies of the inverters are at the corresponding supply rails. Each access nMOS has source at its storage node, drain at its line, body at ground and gate driven by its row. Lines connect in either order according to the bit. All transistors have width 1 µm, drawn length 45 nm, drain/source areas 1.0/1.1 × 10⁻¹³ m² and perimeters 1.3/1.2 µm. Each storage shunt is 0.2 fF.

Use the four-terminal law of the [hold](../PROOF.md) and [read](../read/PROOF.md#scalar-device-specification) certificates. The formulas in [device.h](src/device.h) and [law.hpp](src/law.hpp) are read as real expressions with the original decimal parameters selected by [card.cpp](src/card.cpp). The [manifest](manifest.json) identifies the PTM 45 nm HP v4.0 card. Use continuous quasi-static terminal charges at the actual voltages. Take the closed convex hull of the joint terminal current limits for each device, including storage-observation errors of at most 10⁻¹² V per storage voltage, even on storage-driven gates. No allowance applies to the word line or bit line. There are 384 separate fixed series gate offsets anywhere in ±30 mV. They affect both charge and current. A state-dependent choice of a permitted current is allowed. No distribution, independence in probability or simulator equivalence is assumed.

Start with all word lines at zero, storage within 0.25 mV of its intended rails and lines within 3 mV of 1 V. On each storage node and each line allow an arbitrary locally integrable signed current. On **every sliding interval of 10 ps** the absolute integral (integral of the magnitude) is bounded by 0.05 fC per storage node and 0.10 fC per line. Extend inputs by zero before first launch. These are separate budgets and persist across phases. They allow correlation and unbounded peak but exclude impulses.

Time in each operation is measured from release.

1. At release choose any nonempty subset of up to K distinct rows. Unselected word lines stay at zero. Each selected word line independently follows any continuous waveform in [0,1], starting at zero and in [0.98,1] throughout [10,D], then back to zero at E with D < E ≤ D+4. Require D ≥ 50. There is no upper bound on D. All selected rows stay subject to that envelope until E, even if some fall earlier.
2. During [0,E] provide a current p into each line, with no added charge state. It is bounded, measurable in time, continuous in the local voltage b and subject to the envelope below. A fixed voltage-dependent function suffices. At E replace this current by g(t)(1−b) with bounded measurable g ≥ 40 mS. Hold all word lines at zero for at least 24 ps before the next release. Switching changes current only. The two loads include all external lumped capacitances. Observation draws no current.

| Line voltage | Required current in mA, all applicable rows apply |
|---|---|
| Full domain [0.70,1.10] | p ≤ M |
| b ≤ 0.85 | p ≥ m |
| b ≤ 0.99 | p ≥ 0.04 |
| b ≥ 0.89 | p ≤ 0.06 |
| b ≥ 1.01 | p ≤ −0.04 |

For example, use the sum of 5(1−b) clipped to [−0.05,0.05] and (M−0.05) times (0.89−b)/0.04 clipped to [0,1]. This is an ideal behavioral clamp and weak keeper. It can sink overshoot. The source budget applies to each line in evaluation. The separate precharge conductance, supply, wiring and control energy are outside the optimization.

**Positive result.** Use K=4 and m=M=3.300, or K=8 and m=M=6.213. For every allowed choice, all solutions continue, every storage node stays within 0.35 V of its original rail, both lines stay strictly in (0.70,1.10) and both return to within 3 mV of 1 V by 24 ps of precharge and stay there. Throughout [50,D] on either line,

* if no selected L is attached, b > 0.97 V,
* if at least one selected L is attached, b < 0.93 V.

Thus for a bit defined as one when its H is attached to the first line, the first high flag gives AND and the other high flag gives NOR. The thresholds can vary separately anywhere in [0.93,0.97]. For two inputs, both low flags together indicate XOR. Digital regeneration is outside the claim.

**Converse for the voltage guard.** Use a single unanimous pattern with the fast offsets of §3. Hold full drive from 10 ps to D ≥ 434 ps for five rows at 3.300 mA or D ≥ 10,450 ps for nine at 6.213 mA. No policy bounded above by that per-line current can maintain even the closed guard [0.70,1.10] on both lines through D. This includes policies with the data and future inputs available. Require locally integrable delivered currents, a continuing solution and the same charge law with no extra reservoir. Section 7 explains the quantifiers. There is no assertion of a wrong answer or bit loss.

## 2. Cell comparison on paper

[The column checker](src/column.hpp) adapts the read certificate. It covers [0.70,1.10] for **both** access drains during selection and recovery, and extends the H deviation grid to 0.38 V. A selected high node can now face a line that other selected cells discharge. The 0.92 V bound in the single-read argument cannot be presumed here.

For x=(1−H,L) use signed total storage charges z=(−ΔQ_H,ΔQ_L). Inverter and shunt references are at x=0 with actual offsets. The access source reference uses the corresponding storage rail, b=1 and effective gate zero. Write z′=F+u in these signs. All terminal displacement is in z, including control feedthrough. Let I and Q denote physical current drawn from a line into one drain and charge at that drain.

The 5 mV closed grid has 12,720 storage tiles. [The evaluator](src/enclose.hpp) combines outward interval bounds with charge Jacobian integration along both orders of the two coordinate axes, intersecting the results. All allowed offsets are included. The access evaluation covers the whole drain range, both orders of source and drain and the effective gate range −30 to 1030 mV. Two access gates that share a word line differ by at most 60 mV. Only strictly disjoint possibilities are discarded. Plateau records include both effective gates at least 950 mV. At a bin boundary a covering plateau bin exists. The active atlas has 1,806,240 records before exclusions. The checker applies the K0 face exclusions while building it. All full-domain slope tests precede these exclusions.

Every storage charge row has positive diagonal slack even after accounting for the other storage node and its own line. Every drain row has positive slack against its storage source. These tests cover the whole rectangle before exclusions, with printed lower slacks about 2.381 and 0.413 fF respectively. Summing each line's rows and adding its shunt preserves strict dominance. Integrate along a segment between two voltage vectors, choosing a coordinate of greatest absolute difference. Its charge change in magnitude is bounded below by the uniform slack times that distance. This gives injectivity and a Lipschitz inverse on the image. The diagonal sign is preserved under the paired sign changes.

Continuous charges, matching at exchange, give a local inverse on interiors by invariance of domain. The uniform separation of an interior ball from its boundary in charge coordinates gives continuity also under small control changes. In charge coordinates the current inclusion has compact convex nonempty values, closed graph in state and locally integrable bounds, with measurable explicit inputs. The local existence theorem for such differential inclusions applies. On a bounded time interval, away from the domain boundary, the integrable derivative bound gives limiting charges at an endpoint and the inverse gives continuous voltages. The joint first-exit arguments below permit continuation without assuming uniqueness or differentiable word lines.

For each storage input use

    A(t) = max over 0 ≤ s ≤ t of integral from s to t of (|u| − 0.005).

Subtract the running minimum from the absolutely continuous primitive. Its running minimum is absolutely continuous since its variation on each interval is bounded by that of the primitive. Hence A′ ≥ |u|−0.005 almost everywhere. Complete 10 ps windows contribute at most zero and the remaining fraction at most 0.05, so 0 ≤ A ≤ 0.05. No history is cleared.

The 32 directions p and 17 sets of levels are in [levels.csv](evidence/levels.csv). Maintain

    p·z < K_p(t) + |p_H| A_H + |p_L| A_L.

Use K0 for selected cells, K16 for ready cells and interpolate one level per ps from K0 to K16 after deselection. Releasing a ready cell into K0 enlarges its bounds. Start conditions and inward drift for a clamped initial DC state are checked directly. In a one-ps slice from levels k to h, a record is discarded only if some lower bound p·z exceeds k_p+0.05 ‖p‖₁. Kept records avoid the border. If their upper bound p·z reaches h_p, require

    sup p·F + 0.005 ‖p‖₁ + k_p − h_p < 0.

Use k=h for constant levels. At first equality every record approached from the left belongs to this finite closed covering and passes the applicable test, even at a tie. The residual therefore decreases strictly just before equality, which is impossible. Use the old phase first at a switch. The checks include 344,393 kept active records and 693,292 active contacts. Extrema across the retained sets give storage error ≤0.320000001 V. The levels, port slopes, controls and all joint boundaries are inclusive during this argument.

## 3. Integrated port bounds

[ports.cpp](src/ports.cpp) exports [ports.csv](evidence/ports.csv). Endpoints are integer multiples of 10⁻⁹ of the stated unit. Products by 10⁹ are interval operations followed by floor and ceiling. Coefficients are specified as integers per thousand, with the unique enclosed integer recovered both by the Python reader and by Lean. The [independent scalar checks](src/exact.py) use exact fractions.

Let f be the signed L inverter flow and J_s the physical current into the access source. Since F_L=f−J_s,

    J = I_L − a F_L − b F_H
      = (1−a) I_L + a [(I_L+J_s)−f] − b F_H.

Here b is a dimensionless coefficient only in the port formulas. The common channel cancels in the sum of drain and source currents. A linear inequality true for every joint terminal choice survives convexification. The search adds affine constraints for adverse records. It only proposes coefficients. A fresh interval pass checks every applicable record with the chosen coefficients.

| Use | a | b | Checked bound on J in mA |
|---|---:|---:|---:|
| Any WL, low terminal line ≤0.85 V | .514 | .166 | ≤0.769066387 |
| Plateau, full voltage range | .522 | 0 | ≥0.531360803 |
| Specified fast plateau before further restriction | .502 | .018 | ≥0.654137753 |
| Same fast plateau after 16 ps | .516 | .116 | ≥0.686815713 |

For the first row only, re-evaluate the L access port on [0.70,0.85], using the same source and gate bin as the retained record. The H port remains unrestricted. For any duration t, each storage input can spend ≤0.05+0.005t and a line ≤0.10+0.01t by partition into windows. Put Z=a span(z_L)+b span(z_H), r=a+b, with spans from the first four faces plus history. Substitute F=z′−u in J. The integrated draw is bounded above by Jmax t + Z + a∫|u_L| + b∫|u_H|. Applying the window bounds gives

    ∫I_L ≤ (Jmax + 0.005r)t + Z + 0.05r.

For the second row use (Jmin−0.005r)t−Z−0.05r as the lower bound. The endpoint cost is paid once even under continued word-line motion.

**Fast restriction.** Use −30 mV on the n and p gates whose drains are at H, +30 mV on the n and p gates whose drains are at L, and +30 mV on both access gates. During full drive both access gates see 1.030 V. The original K0 invariant still applies. Hence all possible states have a retained representation in the two final gate bins. For these records re-evaluate fixed gate offsets on every inverter, and fixed effective gates for access, leaving both lines anywhere in [0.70,1.10]. Recompute the access charge relative to the same reference. The broader inverter charge enclosure remains valid. The new atlas has 2,366 records before the next exclusions.

Starting at K0, propose 16 more one-ps contractions under sustained full drive. Allow negative levels in this proposal. Check each slice by the same drift test and check the final set indefinitely. This restriction is only used in the converse. It leaves 467 records for the last row of the port table. These 16 full-drive levels are proposed afresh and audited on every device replay. The [coverage log](evidence/coverage.txt) records the result at each layer. Only the 17 main levels are archived. For the chosen constant signed injections of −0.005 mA on both storage nodes the corresponding integrated lower bound is (Jmin+0.005r)t−Z. Here the injection sign helps.

## 4. A line with k selected rows

Orient each terminal as H or L independently of its neighbors. Let n=64−k. Between any two times within evaluation let d be the starting line voltage minus the ending voltage. Integrate each idle drain charge first in line voltage, then in source voltage. The interval slopes include the whole intervening source range. This yields

    Ceff d = ∫(Σ I − p − u_line) + Σ_selected ΔQ + ε
    C− ≤ Ceff ≤ C+ ,   |ε| ≤ e.

The sum of currents includes all 64 rows. C−=90+n c_min, C+=110+n c_max using idle drain slopes. Write A_i for the largest ready source excursion times the largest ready cross-slope magnitude. Then e=2n A_i. Each idle terminal draws between i_min and i_max from the idle bounds, both nonnegative. Define q as the span of the union of all selected Q ranges. The plus sign on ΔQ counts word-line kick correctly. Let H_min,H_max be the global selected H current limits. Selected L current is nonnegative. Throughout this section 1 ≤ k ≤ K. Apply the checks to each line separately and keep a common first exit. Write ΔQ for final minus initial charge and let u_line be positive for injection. To derive the identity, start from the change of shunt and all drain charges, equal to the integral of p + u_line − Σ I. The idle line terms move to the left with the shunt when the voltage change is written as a drop. The other terms have exactly the signs above.

The [exact table](evidence/charges.txt) gives the following values. U and the transient cost refer to the smaller count. L and B refer to one more row under sustained full drive (§7).

| K | U (mA) | Transient cost (fC) | Available at 0.14 V (fC) | L for K+1 (mA) | B for K+1 (fC) |
|---:|---:|---:|---:|---:|---:|
| 4 | 3.123978948 | 7.5001349057405198 | 19.3013248008 | 3.459880630 | 65.09110798017444447 |
| 8 | 6.212236936 | 14.90000464987621848 | 18.85456981408 | 6.219783342 | 70.70510322575014315 |

**Upper voltage.** A first hit of 1.09 requires a rise after the last visit to 1.01. The 0.04 mA sink beats the 0.01 mA disturbance rate plus all possible reverse currents. The remaining rise charge kq+0.10+e is less than 0.08 C−.

**Lower voltage.** A first hit of 0.71 requires a drop after the last 0.85 visit. Throughout that suffix the protector supplies at least m. The sufficient source condition is

    m > U_k = k max(Jmax+0.005r, H_max) + n i_max + 0.01.

Use the first port row. The remaining charge k(q+Z+0.05r)+0.10+e is less than 0.14 C−. This covers the entire operation including both edges. For clarity, if the suffix has length t and net charge demand N before supply, conservation and the port estimates give

    0.14 C− + m t ≤ Ceff d + ∫p = N
                 ≤ U_k t + k(q+Z+0.05r) + 0.10 + e.

The rate comparison cancels t and leaves an impossible endpoint inequality. The upper and lower comparisons hold up to any first storage or line exit. Thus neither the storage argument nor the drain enclosures need voltage bounds from beyond that exit. Equivalently, up to a closed prefix at or above the lower threshold on both lines, first exclude upper or storage exits by their separate tests. This justifies the closed-prefix interface in Lean.

## 5. Logic level at any time t in [S,D]

**All H.** If the line is at or below 0.97 V, start at the last 0.99 V visit. The keeper supplies at least 0.04 mA, exceeding k H_max + n i_max + 0.01. Use the selected H plateau maximum Q at the end and the minimum Q at exactly 0.99 for arbitrary WL at the start. Their difference times k plus 0.10+e is less than 0.02 C−, a contradiction.

**One or more L.** Suppose the line is at least 0.93 V. Start at its last 0.89 V visit or launch if there is none. On that suffix p ≤ 0.06. Write

    R = 0.06 + 0.01 − (k−1) min(0,H_min)
    B = k (Qmax − Qend_min) + 0.10 + e.

Qend_min covers both terminal types on plateau with line at least 0.93. Pay for only one L terminal's drive. If the last visit is at or after 10 ps, even the direct minimum plateau L current exceeds R and B < 0.04 C−. The rise is impossible. Otherwise the suffix contains the whole [10,t] plateau. Before 10 the chosen L draws nonnegative current. The second port row ensures at least this much net drop charge

    (Jmin−0.005r)(t−10) − R t − Z − 0.05r − B.

The slope is positive. At S=50 the bound exceeds 0.073 C+ for every count. This contradicts a starting voltage at most 1.003 and final voltage at least 0.93. These tests apply at every observation time separately, without assuming monotone discharge.

## 6. Returning to launch

At deselection all previously active rows are recovering. Use the idle slope extremes for n and the recovering ones for k. Let C0,C1 be the resulting shunt extremes including the external load. Let A=n A_i + k A_r, using the recovering analog of A_i. Put M₀ equal to the sum of the absolute current bounds in these two classes. These limits hold through later idle time because the recovery levels are nested.

To exit at 0.70 or 1.10 V the line must first revisit 0.71 or 1.09 respectively. From that visit the restoring current toward the rail is at least 0.09 G. It exceeds M₀+0.01 and 0.10+2A < 0.01 C0. Integrating the all-idle line equation therefore excludes either exit.

With x=1−b put Y equal to the total charge at b=1 and storage sources at their respective rails minus current total charge, with the same gate offsets at zero WL. Then

    Y = Ceff x + ε,    |ε| ≤ A,    C0 ≤ Ceff ≤ C1,
    Y′ = Σ I − u_line − g x.

Use λ=G/C1. For either sign, when ±Y ≥ A the corresponding signed x is at least (±Y−A)/C1. Apply an integrating factor to the positive part of ±Y−A−M₀/λ. The initial positive part is bounded by 0.29 C1. The convolution of line disturbance is bounded by summing 0.10 times the largest exponential weight in successive 10 ps windows. Thus

    |x(t)| ≤ [0.29 C1 exp(−λt) + 2A + M₀/λ + 0.10/(1−exp(−10λ))] / C0.

No derivative of a variable capacitance is used. For x≥0 the reciprocal of the degree-24 positive Taylor sum for exp(x) bounds exp(−x) above. The result at P=24 is below 2.979 mV and decreases thereafter. All storage cells are ready by 16 ps. For a common bound take the worst C0 (smallest), C1, A and M₀ over 1…8 rows. All four extrema occur at eight rows, allowing ties. [The schedule check](evidence/schedule.txt) prints the individual residuals using S=50, P=24 and G=40. At eight rows the signal residual exceeds 0.40296 fC and the return margin is about 0.02118 mV. The comparisons fail separately at S=49 and P=23. These are limits of this test.

The original release hypotheses for subsequent cycles are the ready charge inequalities and the line range. The first cycle's small initial storage rectangle is only needed to establish readiness once. The duration lower bounds prevent finite accumulation of cycles.

## 7. Why another row can be impossible

Choose k selected low terminals on one line, all with the specified fast offsets. Set both loads to 90 fF and start at the rails. Raise the selected WLs linearly from zero to 1 by 10 ps and hold until D. Use the constant signed storage injections of §3, remove 0.01 mA from the loaded line, and take zero other disturbances. Idle orientations may be arbitrary. Suppose both lines stay inside the guard. The cell argument up to a line exit and the 16 ps restriction then apply.

The selected storage injections and loaded-line withdrawal spend respectively 0.05 and 0.10 fC per complete 10 ps of drive. Setting them to zero outside evaluation also respects every sliding window. The fast comparison starts at 10+16=26 ps. The terminal positions there need only lie in the guard. Here k=K+1 and n=64−k.

On [26,D] the minimum sustained rate and maximum endpoint reserve are

    L_k = k (Jfast_min + 0.005r) + n i_min + 0.01
    B_k = 0.40 (90 + n c_max) + k (span(Q_L) + Z) + e.

Indeed, let t=D−26. Summing the individual lower bounds gives at least L_k t − kZ before the supply and endpoint terms. The selected drain charge can subtract at most k span(Q_L), and the idle cross term at most e. Even a rising line obeys Ceff d ≤ 0.40 Ceff ≤ 0.40 (90+n c_max). Any source capped at M can deliver at most M t. Thus the line identity requires

    (D−26)(L_k−M) ≤ B_k.

For five rows, 408 ps after contraction suffices at 3.300 mA. For nine rows, 10,424 ps suffices at 6.213 mA. The net deficits beyond the entire reserve are respectively **0.14018905982555553 fC** and **0.00445378224985685 fC**. Thus the endpoints measured from release are 434 and 10,450 ps. A longer pulse contains the same prefix. A universal guarantee for more rows would have to include this subset. If the other line exits first the guard has already failed. The proof does not locate the first failure time.

**Why unanimity matters.** All selected high nodes in this pattern face the other line. The guard is a design choice that protects the comparison domain for *all* patterns. Its loss here does not imply that any operand flipped or that the low line was read as high. For a mixed selection at least one H is on each line. Replace one L rate by H_max while keeping the larger endpoint cost. The five- and nine-row sufficient rates then become 3.123577589 and 6.211835577 mA. For mixed patterns the other comparisons pass at S=50, P=24 for five rows and at S=51, P=25 for nine. At nine the original schedule misses the signal and return tests. See the [exact-fraction comparison](evidence/schedule.txt). No mixed nine-row claim at the shorter schedule follows.

The same table of rates in §4 separates full-support bands of 3.15–3.45 mA for four and 6.213–6.219 mA for eight. Use the lower end as m and the upper end as M. Every smaller nonempty count passes the sufficient test. The positive gap L−M forces a violation eventually. The deadlines in the headline are for the fixed caps only. The narrow band was selected after computing the bounds.

## 8. What Lean proves

Start at [Decision.lean](lean/Decision.lean). The theorem `Capacity.both` has one explicit parameter, an ordered arithmetic structure. It packages both implications at each current. The positive side quantifies over runs and disturbances satisfying the budget, initial lower launch bound and all local hypotheses. It gives lower bounds only. A constant trace at 1200 mV for both lines, with zero noise and a legal schedule, has no required low-voltage suffix and passes these lower tests despite violating the upper guard. On the negative side, fix the pattern of §7. If staying in the guard would supply its fast slice, then both lines cannot stay in the guard. This formulation does not require the local bounds to survive a line exit. For either checked design at its deadline D, `Corner` is equivalent to failure of `Guard` through D. The substance of the negative half is [`necessary`](lean/Pulse.lean). `Corner` only packages the paper argument of §7.

| File | Hypotheses and conclusions |
|---|---|
| [Axis](lean/Axis.lean) | `Windows` asks only for monotone absolute area and a sliding bound. Divide each cumulative absolute integral by its own allowed rate. The result q grows by at most 10 in 10 ps. `Windows.affine` splits any interval into full windows and a tail, proving q(b)−q(a) ≤ b−a+10. |
| [Slice](lean/Slice.lean) | `Slice.Balance` is the equality of §4. `Protected` supplies one H or compensated L inequality per selected terminal, with its two actual normalized noise increments, plus idle, withdrawal, endpoint, capacitance, coupling and clamp bounds. `Protected.demand` sums them. `floor` and `offFloor` apply conservation and the two strict tests to eliminate a first hit. |
| [Cycles](lean/Cycles.lean) | `Run` chooses distinct rows afresh at each launch. The same 128 storage channels and two line channels persist. `Crossings` supplies first contacts and last visits. `Local` gives the slice laws on closed prefixes and the lower recovery estimate of §6 from 24 ps onward if evaluation and precharge obey their floors. `nextLaunch` obtains the 997 mV launch bound. `repeated` handles every finite prefix including zero operations. `forever` and `allTimes` give the phase bounds and coverage of every time on the chosen axis from the first launch, including on a discrete axis. |
| [Pulse](lean/Pulse.lean) | `Fast` bounds each integrated draw from below on the specified full-drive suffix. The policy contributes only an upper bound on its total charge. `necessary` derives the reserve inequality, using the upper capacitance **after** bounding the drop by 400 mV. `five` and `nine` rule out the guarded endpoints. |
| [Numbers](lean/Numbers.lean) and [Agreement](lean/Agreement.lean) | Recover the integer coefficients, check scales, prove both strict comparisons for **every** relevant count, and check the deadline and its preceding ps. Python independently computes the eight columns in [charges.txt](evidence/charges.txt) for counts 1–9. Lean proves all 72 equalities by kernel reduction. |
| [Auxiliary](lean/Auxiliary.lean) | Check the storage extrema, overshoot, logic margins, common recovery comparison, Taylor polynomial and shorter-schedule controls. The dynamical arguments using those scalar checks stay on paper. |

**Units and consistency.** [Inputs.lean](lean/Inputs.lean) contains the decimal endpoints used from the port receipt as exact fractions. [Rational.lean](lean/Rational.lean) adapts the read package's subtype with a proof that each denominator is nonzero. The raw default 0/0 is excluded. The numerical proofs use `decide +kernel`. All divisors used here are positive. For the Taylor recursion the successive divisors are 1 through 24.

The abstract comparison needs no laws about arbitrary rational representations. Voltage is measured in mV, time in ps, capacitance in units of 10⁻¹⁵ fF, current in 10⁻¹⁸ mA and charge in 10⁻¹⁸ fC. The products then agree exactly. `exactUnits` checks conversion back to the original rationals. For example, `wa` is 0.514 times 0.005 mA in current units, multiplying the normalized area of the selected L channel. The natural numbers index constants only. The ordered axis can be the real line with its usual operations. No time or voltage sampling is imposed.

**Closed examples.** [Integer.lean](lean/Integer.lean) fills every arithmetic field on the integers. [Example.lean](lean/Example.lean) supplies an infinite four-row run at 3.300 mA. In [Witness.lean](lean/Witness.lean), `run8` checks an infinite eight-row run at 6.213 mA. Both use all channels at their window limit. Every 100 ps both lines visit 850 then 849 mV. In the last ps the four-row demand is 3.440 fC and the eight-row demand is 6.353 fC. In each case the drop on 140 fF provides 0.140 fC beyond the supply. `live` proves the active suffix occurs on this shared voltage trace.

Neither run reaches 710 mV, so `Local.idle` holds vacuously. Only the separate rising slice in `recharging` exercises `Resting`. The file also checks a short nine-row slice, both long pulses and a direct application of the exclusion. `earlier` gives guarded endpoints and positive capped sources at **433 and 10,449 ps**, using all favorable allowances. `inhabited` has no parameters. These examples establish consistency of the comparison hypotheses. Realizability of their charge terms together in a transistor is a separate question.

**What stays on paper.** The scalar law and its enclosure, charge inversion, local existence and continuation, the storage faces and fast contraction argument, integration to the per-terminal hypotheses, the derivation of conservation itself, and continuity at crossings are outside Lean. So are the upper guard, logic and exponential recovery arguments, the passage from admissible controls to `Local` and `Corner`, and the interpretation of the axis as real time. In particular the lower guard for both repeated phases is a conditional theorem. Sensing, bit preservation and the physical applicability of the premises require §§1–7.

## 9. Replay and interpretation

Run [run.sh](run.sh) in this directory. The no-argument path trusts the archived [port receipt](evidence/ports.csv). [The driver](src/run.py) checks the unsigned [manifest](manifest.json), the receipt digest, units, ordering and coefficient ranges. It regenerates the Lean inputs and agreement statements in memory and requires byte equality. It checks the two exact tables, compiles each Lean module afresh with warnings fatal, checks [the printed dependencies](evidence/lean.txt) against the standard Lean axioms, and requires [negative controls](evidence/negative.txt) to fail for the intended reasons. The manifest detects changes relative to this copy. It supplies no independent trust anchor.

With a separately supplied card, [the device replay](src/replay.py) first verifies its SHA-256 and the reader's value digest. It checks decimal enclosure and elementary series bounds, rebuilds the device tables, audits the levels, compares the receipt byte for byte and requires an altered L face to fail the drift check. The interval implementation is shared with the generator. This path assumes IEEE binary64, round to nearest, gradual underflow, correctly rounded basic arithmetic and square root, accurate decimal conversion, and no excess precision, contraction, reassociation or fast math. Neither this code nor the mapping from CSV to Lean expressions is verified by the kernel.

**Why a quick estimate also chooses eight.** In the [archived measurement](evidence/estimate.txt), hold one line near 0.70 V with a 1 mΩ sense resistor and the other at 1 V. Measure a fast selected cell and an idle cell separately. Sum k selected currents, 64−k idle currents and 10 µA opposing current. Gear integration gave settled estimates of 2.864 and 3.578 mA for four and five, and 5.718 and 6.431 mA for eight and nine. The 0.85 V test agrees on the counts. Trapezoidal integration showed appreciable movement between 100 and 200 ps and was discarded. This estimate does not cover all histories or arbitrary controllers.

[Separate transient examples](evidence/corners.txt) used a 100 fs maximum step. In the unanimous fast examples the loads were 90 fF, the line starts 0.997 and 1.003 V, the rise 0.1 ps and the offsets those of §3. Five rows at 434 ps reached about 0.480 V, nine at 240 ps about 0.595 V. The sampled maximum storage error stayed below 0.207 V in both. These ngspice diagnostics used model version 4.8.0, cvchargemod 1, rbodymod 0 and rgatemod 0. They are archived observations, outside the replay and proof.

The current is specific to this equal-width test cell and an ideal instantaneous protector. The model excludes precharge power, clamp realization, supply droop, thermal limits, distributed wiring, observation loading, statistical yield and any claim about silicon. Reduced word-line drive changes the problem. [Neural Cache](https://arxiv.org/abs/1805.03718) reports simultaneous selection of 64 word lines on fabricated 28 nm chips with reduced drive. See also [Jeloka et al.](https://doi.org/10.1109/JSSC.2016.2515510).

The comparison uses Predictive Technology Model parameters and BSIM4-inspired formulas. The device sources and rational subtype build on the [hold](../README.md) and [read](../read/README.md) packages under the [MIT license](LICENSE).
