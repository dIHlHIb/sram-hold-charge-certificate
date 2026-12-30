# Conditional read certificates for one or two drivers per line

## Scope and units

Use V, fF, fC, mA, mS, kΩ and ps. All terminating bounds in the proof denote rationals. Take any of the four [driver configurations](DRIVER.md) and its maximum N. At each release choose any nonempty set of at most N distinct available rows. Data stay fixed. The [table](README.md) gives strict bounds at both taps on both lines up to E and on each head throughout [80,D]. A separate 0.950 V test at each unloaded head gives AND and NOR if a stored one puts H on the first line. The guard (0.70,1.10) holds also through precharge, storage errors stay below 0.35 V, and every tap is within 4.1 mV of 1 after 40 ps of precharge and until the next release.

Use the [two-tap model, §§1–3](../resistive/PROOF.md), the [cell law](../capacity/PROOF.md) and [scalar conventions](../read/PROOF.md). Replace the evaluation law and lift the 3.300 mA cap. For the last three configurations permit an additional local current source per line at the far tap. Physical charge stores, word-line windows, head-only disturbance and observer, precharge and cell uncertainties are unchanged.

In particular use the fixed 1 V, 27 °C comparison law, with independent fixed gate shifts in ±30 mV for **each cell transistor**, both access devices included, the stated current hull and observation error, and a continuing charge solution. The two lines have the same row groups with 1–36 rows per tap, 0 < R ≤ 0.020 between taps, no coupling, and a common c ≥ 70 per line with

    c ≤ C + .7977 n ≤ C + .8623 n ≤ min(1.035 c, 82.6)

at each tap including all fixed driver loading in C.

Start once within 3 mV on lines and 0.25 mV on storage with word lines off. Each selected word line starts at zero and is continuous within [0,1], in [.98,1] from 10 to any D ≥ 80, off at E in (D,D+4]. Keep its classification through E. Every other word line is off. Use the same unloaded head observations throughout [80,D]. Precharge at the head only with current g(t)(1−b₀) for at least 40 ps after E, for bounded measurable g ≥ 40 mS. Evaluation accepts tap error up to 5 mV on subsequent releases. Return proves the stronger bound above. Storage readiness is unchanged. The 0.05 fC storage-node and 0.10 fC head-only line budgets are absolute integrals in every sliding 10 ps, including across switches. Inputs are locally integrable with zero extension before first release. Peaks need no common bound. Impulses are excluded.

This proof takes the public interval evidence as premises. It uses the audited 32 storage faces, active and idle drifts, 16 recovery steps, ready set and strict inverse slacks in [the capacity evidence](../capacity/evidence/coverage.txt). These are local statements valid everywhere on the closed line chart [.70,1.10]. Changes of line current, including a far source, do not enter any of those checks. Apply all comparisons up to a common first exit of the line chart, storage faces or observation horizon, whichever comes first.

In the notation below, maintain p·z−Σ|pᵢ|Aᵢ below the published level for each unit one-norm face p. Use the nested [levels](../capacity/evidence/levels.csv) K16 on ready rows, K0 on selected rows through E, then contract one level per ps for those rows. The initial rectangle satisfies K16. At a possible face contact all closed tiles accumulating from the left pass the strict drift test with history cost .005. Finiteness and integration rule out that contact. The retained tiles exclude the storage chart boundary and bound storage error by .320000001 V. Unselected rows stay ready. The bounds below exclude a first line failure.

For the finite examples, the fixed-control charge Jacobian keeps strict row dominance after summing device drains and adding shunts. As in the two-tap proof, integration on voltage segments and the largest changed coordinate give an inverse Lipschitz bound. The local inverse varies continuously with the controls. Wire terms are bounded for each fixed positive R in the chart. Append pole states for positive time constants, and use steps no longer than the shortest positive delay for delayed branches. Zero times use direct commands. The same local existence argument for the convex current inclusion applies. At a finite endpoint the integrable bounds give limits for charges and pole states, hence also for voltages. The strict interior comparisons permit continuation. For arbitrary black-box tracking specifications we assume continuing solutions. At a switch compare closed phases and carry actual voltages, device charges and histories continuously. No uniqueness hypothesis is needed.

## Charges and rates

For each disturbance u use the persistent reflected excess A(t) = max over s in [0,t] of the integral from s to t of |u| minus its budget rate. This is the primitive less its running minimum. A is absolutely continuous, A' ≥ |u| minus the rate almost everywhere, and 0 ≤ A ≤ the budget by division into whole windows and a remainder. Rates are .005 on storage and .010 on the head. Never reset A.

For storage, z=(−ΔQ_H,ΔQ_L) uses the rail references of the two-tap proof. The inverter references use the actual offsets. The access source reference uses the ideal rail, line 1 and effective gate zero. Then z′=F+u in signed coordinates. Write I for current entering a drain and Q for its charge. Thus P′ equals delivered current minus total I plus wire inflow and the line input if present.

Use sign σ=+1 for rise, −1 for drop, and x=σ(b−1) where b is physical line voltage. Let h(x) be σ times the reference charge of the shunt, idle drains with rail sources, and .820 b per selected drain. Its secants lie in [c,min(γc,82.6)] with γ=1.035. Outside the chart extend by a compatible slope. Write P for physical charge, e for a driver tracking primitive satisfying e'=command−delivery, and ψ for the chosen sum of cell storage potentials. Use

    Y = σ(P + e + ψ) − A_head − Σ |a_i| A_i − constant,
    h(x) − B ≤ Y ≤ h(x).

Here |a_i| are storage slope bounds. Subtract the upper endpoint of the signed residual as the constant, separately at each tap. Sum separate upper endpoints for independent terms. In particular fix the upper endpoint of σe over the whole evaluation for each test. One can use the actual range on the closed prefix under consideration. Its choice affects neither derivatives nor controller causality. Each charge width includes the range of e, not its absolute value twice. For the all-high test use only the small-branch e and discard delivered nonnegative boost. The rates below bound Y' apart from wire current. Derivatives use only total charge and absolutely continuous corrections.

The inputs are the [port bounds](../capacity/evidence/ports.csv), [probe](../resistive/src/probe.cpp) and [residual table](../paper/data/residual.csv). Both idle and recovering secants fit the slope interval. Twice the maximum idle cross-slope times source excursion over 36 drains gives width .00016 per tap. Head history adds .100. A uniform idle plus selected-H draw ceiling per tap is J=.01448 since there are at most 36 terminals, each at most .000402. For a rise, idle draws are nonnegative, each selected reverse contribution is at most r=.000507.

The residual q=Q−.820 b has bounds [−.300,.080] for H and [−.372494,.079314] for L. On the plateau the upper ends shrink to −.197 and −.206625. Use widths .452 in general, .380 for H and plateau widths .103 (H), .166 (either). The plateau improves the full rise upper endpoint by at least .277 per **actual** selected terminal, including L.

For the lower guard on an L use either raw draw 1.336 globally or 1.241 on b≤.85. On b≤.85 another choice uses

    ψ = min(.514 z_L + .166 z_H, .6604)

for the public signed storage charges. Below the clip the joint bound I−.514 F_L−.166 F_H ≤ .769066387 holds before history cost. This is the combination in the derivative for σ=−1. At or above the clip the pure draw bound holds by the probe's keep test. On a kink level the absolutely continuous argument has zero derivative a.e. The probe lower bound on q plus the linear potential is −.590570, and q+.6604 has a higher lower endpoint. Thus the rate and width including histories are ≤ .772467 and ≤ 1.365. Using a fraction α of ψ interpolates the rates and widths by convexity. H needs neither potential nor extra charge.

For signal on one L use ψ=.522 z_L, with the positive sign. Here I−.522 F_L ≥ .531360803 on the plateau. After .005·.522 in history cost, the credit is .52875. The added width is bounded by .522(1.191350479+.370557001+.05) < .842. Every L also gives .20135 directly on plateau. See compare.py and Check.lean for the conversions.

## Three inequalities per phase

Let y_i=Y_i−h_i(T_i) at fixed references. Control y₀<X, y₁<Yₘ, y₀+y₁<S, with X,Yₘ≤S whenever sum contact requires both coordinates nonnegative. At sum contact the wire cancels. When X,Yₘ≤S, contact implies y₀≥S−Yₘ≥0 and y₁≥S−X≥0. Both local voltage tests then apply at once, even if the controllers and their tracking errors are independent. A singleton contact uses only that tap’s command bound. The other tap can supply its full boost. Its effect enters through the opposite voltage and the wire. The two exceptions with caps larger than the sum use unconditional or separately justified sum rates below.

At head singleton contact the opposite y is ≤ S−X. If X>0 the outward wire current is at least

    [T₀−T₁ + X/(γc) − max(0,S−X+B₁)/c] / R.

The remote formula interchanges indices. This follows immediately by the two secant slopes even if the other voltage is below its reference. The maximum with zero matters when a singleton cap exceeds the sum cap. At a simultaneous contact use any applicable strict test. Bounds on actual voltages at contact have continuous limits and all device and command requirements have room on a left neighborhood. A strictly negative upper rate for the difference from a cap persists there a.e. Integrate backwards to contradict first contact. This uses no derivative of word-line or line voltage. Hold final decreasing caps constant for later observations, making all rate tests weakly easier.

### Static guard

Multiply charges and elapsed time by 70/c. Rates are unchanged, the new slope range lies in [70,70γ], and using the unscaled widths is conservative. Take X=Yₘ=S=K. For positive K and upper rates p,q including the applicable commands and disturbance rates require

    p+q < 0
    K/γ > B₁+70(T₁−T₀)+ρp
    K/γ > B₀+70(T₀−T₁)+ρq,     ρ=70R.

The output at tap i is bounded by T_i+(K+B_i)/70. Check both voltage ceilings, both activation thresholds and all three inequalities at ρ=0,1.4. Linearly interpolate K and both references between the witnesses. All inequalities are affine in that interpolation, even when the two endpoints use different active maxima. Zero checks only the closure. No division by zero occurs. Initial x_i ≤ .005 and Y_i ≤ h_i(x_i) guarantee strict entry.

Pad total count to N by assigning vacant selections to the far tap in upper bounds. Let k be actual head count, m=N−k. Use head/remote widths .10016+e, .00016+a plus the chosen widths per selected row. Here e,a denote the respective total tracking widths. In a sum test both active taps have xᵢ≥Tᵢ. In a singleton test the drop load and the minimum command are used only at the touching tap. With σ=−1 the command subtracts from the outward rate at that tap. With σ=+1 it adds. This sign is unaffected by a delivery lag because (P+e)′ uses command, with e here denoting the primitive.

For rises at both fives and nine use T_i≥up, p=.01+rk−.041, q=rm+.001. For drops p=.01+J+load₀−head, q=J+load₁−far, using the minimum total commands in the driver table. At nine and twelve use raw 1.241 and T_i≥f>.15 at both taps. At five use the following choices. A zero count has zero selected load.

| k | head choice | far choice | minimum drop references |
|---|---|---|---|
| 0 | empty | α=.88 | f, .1501 |
| 1 | global raw | α=1 | f, .1501 |
| 2–5 | α=1−1.2/k | α=1 | .1501, .1501 |

The table applies to the head-only five-row option. Count H in J and give each actual L the listed rate and width. Charging the same selected allowance even for H and missing terminals is conservative. An absent far source is identically zero. The shared five-row option instead takes α=.38 on both taps with both references at least .161. The interpolation mixes proof bounds, with no row count or location input to the circuit. For k=1 the head-only sum test alone demands head > .03896+1.336+4(.772467) = 4.464828. For k≥2 the analogous bound is .03896+5(.772467)+1.2(.468533). These explain the cost of the retained head-only witness.

### What minimum means here

Within this head-only static lower-guard test with .250 fC of head tracking range and the same padded J, the infimum of passing command floors is bracketed to 1 nA. The lower endpoint itself fails the strict test. Keep the single K shared by all three cuts, one voltage reference per tap, the published raw and clipped rate/width pairs above, and the same convex mixing rule. Allow arbitrary continuous choices of the weights and references for each split. The limiting input to the test is one near low and four far lows.

If the head reference is below .15 the head must pay the global 1.336. Even fully compensated far loads then require M>4.464828 by the sum cut. Otherwise suppose M≤4.464828. Let a be the head weight and b the sum of far weights. The raw .85-limited rate is at least as favorable as the global rate. Thus necessarily

    2J+.01+5(1.241)−.468533(a+b) < M,     a+b > 3.79.

At 20 Ω, K/γ > B₀+1.4q−70(T₁−T₀) and K>0. Consequently the test's remote drop ceiling exceeds T₀ plus the following cost divided by 70,

    B₀+B₁+1.4q ≥ .35032+5(.452)+1.4(J+4·1.241)+.913a+(.913−1.4·.468533)b
                > 10.5.

This exceeds .300 V, so the test fails. Conversely the entire test still passes at M=4.464829. The Lean file checks the strict scalar comparisons and the upper witness. The argument makes no lower-bound claim for physical current or for other certificates. The engineering target 4.470 leaves slack. The tracking range and the permitted uncertainty of the command itself are separate quantities.

### Moving caps at equal references

Work now in physical charge, so cR≤1.652. With remaining duration s let the head cap be X+vs and both remote and sum caps S+vs. Require 0<X≤S, v≥0 and

    p+q+v < 0
    X/γ > S−X+B₁+1.652 max(0,p+v)
    S/γ > B₀+1.652 max(0,q+v).

This is the singleton rule above. Earlier times add the same positive amount to all caps and cost at most the same v. At entry each cap must dominate the previous strict bound. Convert to a head voltage using X+B₀ and c≥70.

### All selected terminals high

Use drop reference off at both taps. With only the small tracking width, B₀=.10516+.103k (.13016+.103k for five shared), B₁=.00016+.103m on the plateau. Full widths add .277 per padded selected terminal. Since σ=−1, retaining just the keeper tracking primitive at the head and none remotely allows both nonnegative delivered boosts to be dropped from the upper rate. Use p=.01+J−keep, q=J whenever the corresponding voltage test is active. At nine use the moving test at v=0 and full widths for 10 ps, then v=keep−.039 and plateau widths through 80 ps.

For five and twelve, through 10 ps use a separate growing total bound. Each individual starts below E by the 82.6 slope bound or the sign. Here E denotes a local charge cap, distinct from cutoff time. At launch the sum is ≤140(.005−off) if off≥.005, and ≤165.2(.005−off) otherwise. Its rate is at most 2J+.01 plus the maximum keeper sink (.055 or .050). Thus through 10 ps use the respective constant bounds K=.240 or 1.680. Both individual caps E=1.18 or 3.25 are valid from entry by the singleton comparisons with max(0,K−E+opposite width) and raw upper rates including the sink. At five start the plateau comparison from E with v=.008 for 70 ps. At twelve use v=.041 for 64 ps followed by .010 for six. Keep the head and total entry bounds separately at the second switch. The drop residual uses the same lower q endpoint across the transition, so Y does not increase. Every head readout is strictly above .97.

### At least one selected low

Use rise reference on−1 at both taps. Write l=ceiling+.01+rN. Let W=.10032+e_head+e_far+.452N, using the two tracking **widths**. Use full residual upper endpoints through the first 10 ps. Start all three caps at

    A₀ = 165.2(1.005−on)+.001

and increase them at l+.0001. Even the sum at entry is strictly below A₀, by the upper slope and the .005 launch allowance. A₀/γ > W+1.652l. At singleton contact the opposite y is nonpositive, so the wire bound suffices. At sum contact both local commands are small. The head contributes at most ceiling−.001 with a helper or ceiling without one. The far contribution is at most .001 with the helper or zero without it. This uses the two local thresholds separately.

At 10 ps **change the upper residual origins** to their plateau values. With σ=+1 this can increase y. Each actual H contributes a jump of .277 and each L contributes .079314−(−.206625)=.285939 fC. Each of the three bounds therefore needs at most .452N ≤ W extra. All other raw origins stay fixed. Add the signal correction .522(z_L−A_L) at one L, subtracting its own fixed upper endpoint. This last addition belongs to [−.842,0]. Thus the following common cap is strict for both individual charges and their sum after the change.

    P = A₀ + 10(l+.0001) + W

During the plateau let B be the sum of raw plateau widths, using one L and N−1 H for exactly one low, or N low widths for two or more lows. The sum including the correction is bounded by B+.842 in width. At the next switch remove only the correction. Its removal increases any cap requirement by at most .842.

For each stage decrease three equal caps at speed v. At singleton contact the corresponding non-wire rate is ≤ l. At sum contact both commands are small and the sum rate is ≤ l−credit. The single-L correction gives credit only at its own tap, which suffices for the sum. The required end cap is any positive S at least the entry cap minus elapsed time times v with

    l+v < credit,      S/γ > width + 1.652(l+v).

Use .52875 then .20135 for the first low, plus .20135 in both stages for a second low if present. This includes any location of the second low. Take v=credit−l−.0001 in the first stage, and min(.120,credit−l−.0001) in the second. The first durations for one or many are (40,25), (58,38), (62,39), (69,45) ps respectively in table order. The second stage uses the rest of 70 ps. Hold its end cap through D. The head result is below on+(S+B)/70 < .93. The Python checker independently minimizes this expression over integer switch times. These switches happen only in the proof.

### Twelve-row rise through release, plateau and turn-off

Here use full rise residues throughout and threshold .005. Keep the full upper origins even on the plateau. In contrast to the low-flag comparison, there is no origin change at 10 or D. Let S start at .001, increase at l+.0001 for 10 ps to P, stay there through D, then increase for at most four more ps to at most K. At any nonnegative sum both voltages exceed on. Otherwise the deficit at one tap costs at least 70(1.005−on) while the other gains at most 82.6(.095) on the closed chart. Hence both commands are small at a sum contact. At a positive singleton only the local command needs to be small.

Use fixed positive caps X,Yₘ determined from the singleton rule with K, full widths and local rate l. For head and remote respectively require

    X/γ  > max(0,K−X+B₁)  + 1.652l
    Yₘ/γ > max(0,K−Yₘ+B₀) + 1.652l.

At entry both y are nonpositive. At a singleton contact the local voltage exceeds 1.005. The opposite voltage enters only through the wire estimate. These caps stay fixed. They can exceed the current sum bound. On the plateau only, if the sum contacts P then y₀ ≥ P−Yₘ > −.277k. The improvement in the upper residual at the head forces b₀>1.005. Thus the total head command is at most −.041 while the far command is at most .001, and .011+rN−.041<0. The sum cannot cross P. Outside the plateau the small commands and rising sum bound suffice. This is where finite edge durations enter the upper proof.

## Restart

After E return to raw off-state charge, with widths .1014 and .0014. Each tap draws at most .0362 including 12 recovering rows. Use the public precharge pair argument separately for both signs with p=−.0366, q=.0363. At .00208 head error the 40 mS minimum suffices. Use d=γ(.1014+.0014)/2 and w=[R(q−p)+.100/c]/2. The head and far voltage allowances beyond the head reference are respectively (d+B₀)/c and w+(d+B₁)/c. For the three equal caps d the two singleton margins are −(p+q)/2. For instance [−w+d/(γc)−B₁/c]/R−p equals this quantity. The sum test uses p+q<0. The .00209 reference below allows a left neighborhood down to .00208. At any switch of references or off-state widths start a new comparison using Y≤h(x) and the just-proved voltage bound. Set the head reference to .2976 or .0976 and the far reference higher by w. Each extra error is below .0024, preserving the chart. Separately take

    v=.298 exp(−.16 t)
    T₀=.00209+v,    T₁=.00209+w+(1+18R)v.

At a touching head the reference supplies the constant restoration and an extra 40v. Motion costs at most 82.6(.16)v and 82.6(.16)(1+18R)v at the respective taps. The extra 18Rv in the reference gap subtracts 18v from the head singleton allowance and adds 18v to the remote one. The motion coefficients are strictly below 22 and 18, so both comparisons and their sum retain strict inward rates. At 40 ps v<.000500 by the positive Taylor terms of exp(.8) through degree five raised to the eighth power. Both errors are then below .005 and decrease in this bound. The storage comparisons have reached ready by 16 ps. Induct over any finite number of cycles. Only the first launch needs the original initial rectangle.

The stronger restart comparison recovers the published 4.5 mV interface. At 16 ps the first estimate is below .0365 even with the .0024 allowance and the far factor 1.36. All rows are now ready. Recenter the comparison on the actual voltages with widths .10016 and .00016, leaving all histories in place. Take p=−.015, q=.0149, recompute d=γ(B₀+B₁)/2 and w with these widths and rates, and replace .00209 by .00111. Even at .00110 the available head margin is strict. Use the same moving references with v=.0365 exp(−.16(t−16)). After another 24 ps, v<.0008. The two Taylor estimates use exp(.64)>1.895 from the terms through degree four. Both terminal errors are below .0041. These bounds decrease thereafter. The .005 release allowance throughout the evaluation proof has slack. With a minimum of 120 ps per cycle there is no finite accumulation of releases.

## Stop test at thirteen

Put all thirteen highs at the head. Keep the same fixed plateau widths and the final moving-cap format, even allowing zero tracking error. The plateau head width alone is at least B=.10016+13(.103). In the limit of small positive resistance the remote singleton requires S≥γB and the head singleton requires X≥γS/(1+γ). Even granting a zero drop threshold, the conversion requires X+B<2.1 fC at c=70. But (1+γ²/(1+γ))B>2.1. More drive cannot change this test. The failure concerns this comparison family, and gives no upper limit on physical row count.

## Boundary of the proof

Lean checks exact integer numerical inequalities, including all padded splits, the specified schedules and the voltage bounds in the table. The rounding of synthesized witnesses is followed by direct strict tests. It does not formalize trajectories, first contact, the transistor calculations, the translation to these inputs, or a fabricated implementation. Python independently checks the public interface and evaluates the comparisons with fractions. The parameter search and point simulation are diagnostic only. The analysis is conditional on the public interval enclosures and transistor law, including the [compiler and arithmetic assumptions](../capacity/PROOF.md). The full replay regenerates the port receipt, storage audit and residual checks. Saved mode assumes them. A hardware implementation would need measured or verified interface bounds for the complete added circuit and any coupling, power supply and observer effects.
