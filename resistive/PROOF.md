# One clamp on a resistive SRAM bit line

The guarantee is conditional on a specified comparison model and outward interval bounds. An AI wrote this package. No human has reviewed it. Units throughout are V, mA, fC, fF, mS, ps and **kΩ** in formulas. Thus 20 Ω means R = 0.020 and a current of 1 mA for 1 ps moves 1 fC. All terminating decimals used as bounds are rational.

## 1. Statement

**General theorem.** On any finite undirected resistor graph, the cut test of §2 preserves all strict subset charge bounds and gives a voltage bound at every node. It allows a different moving reference at each node, a bounded charge residual, an absolutely continuous compensated charge and local a.e. current inequalities. No order, connectivity or path assumption is needed. Section 6 gives a necessary inequality in the opposite direction from integrated conservation.

**Two-tap theorem.** Under all the conditions below, choose any one to four distinct available rows at each release. The four may all be remote. For every data pattern, allowed fixed offsets, input history and sequence of choices, every solution can continue. Storage stays within 0.35 of the intended rails. Both taps of both lines stay strictly between 0.70 and 1.10. Throughout [80,D] the **head** of each line is above 0.97 when all its selected terminals are H and below 0.93 when at least one is L. Every tap is within 0.0045 of 1 by 40 ps after deselection and stays there until release. Selection can repeat indefinitely. If a stored one puts H on the first line, the two high flags compute AND and NOR. No regeneration or load at the observer is included.

### Circuit and controls

* Use the 1 V, 27 °C, equal-width 6T cell of the repository's `capacity/PROOF.md` §§1–3, including the charge and current law there. The inverters have ideal rail sources and bodies. The two access nMOS devices have grounded bodies, storage sources, line drains and a common row control. Each device is 1 µm wide with drawn length 45 nm, drain/source areas 1.0/1.1 × 10⁻¹³ m² and perimeters 1.3/1.2 µm. Each storage shunt is 0.2 fF. Use the real expressions of `capacity/src/device.h` and `law.hpp`, the decimal parameters selected by `card.cpp` and the card digest in the capacity manifest. Use instantaneous continuous quasi-static charges at actual voltages. Currents belong to the closed convex hull of joint terminal limits per device, with up to 10⁻¹² V storage-observation error, including on storage-driven gates. No such tolerance applies to bit or word lines. Every transistor has its own fixed series gate shift in [−0.030,0.030], affecting charge and current. There is no probabilistic assumption.
* Each line has two equipotential taps, 0 at the head and 1 remote, joined by **one resistor with 0 < R ≤ 20 Ω**. Use the same row grouping on both lines, 1–36 rows per tap. Both lines meet the resistance limit. Each tap has a fixed external shunt to ground. There is no capacitive coupling between taps or lines. Per line, one common c ≥ 70 must work at **both** taps. With n attached rows and shunt C require

      c ≤ C + 0.7977 n ≤ C + 0.8623 n ≤ min(1.035 c, 82.6).

  For example, 32+32 rows with **equal** shunts of 45–55 fF per half meet this condition, as do 36+36 with 50 fF each. Opposite endpoints 45 and 55 on the same line do not. The general condition permits some imbalance.
* Precharge, evaluation clamp, ideal observer and the sole line disturbance are at the head. There is no remote supply. Initially all word lines are off, storage is within 0.00025 of its designated rails and **each tap** is within 0.003 of 1. At each storage node and each line take any locally integrable signed disturbance. The integral of its magnitude over **every sliding 10 ps** is at most 0.05 per storage node or 0.10 per line. Use zero extension before first launch. These separate budgets persist across all edges and allow correlated inputs and unbounded peaks. Impulses are excluded.
* Measure time from each release. Each selected word line starts at zero, is continuous in [0,1], is in [0.98,1] from 10 through D ≥ 80 and is back at zero at E, D < E ≤ D+4. Earlier falls after D are allowed. Other rows stay off. D has no upper bound. Keep the selection classification through E. Then all word lines stay zero and each head gets g(t)(1−b) with bounded measurable g ≥ 40 for at least 40 ps. Switching changes only current.
* During evaluation the delivered current p into each head is bounded, measurable in time and continuous in the local voltage b. It obeys **all applicable inequalities at the same instant**, with no delay or additional charge reservoir. All physical loading in this model is already in the shunts and device charges.

| Head voltage b | Current constraint in mA per line |
|---|---:|
| 0.70 through 1.10 | p ≤ 3.300 |
| b ≤ 0.85 | p ≥ 3.300 |
| b ≤ 0.99 | p ≥ 0.04 |
| b ≥ 0.89 | p ≤ 0.06 |
| b ≥ 1.01 | p ≤ −0.04 |

For instance add 5(1−b) clipped to [−0.05,0.05] to 3.25 times (0.89−b)/0.04 clipped to [0,1]. This continuous controller reaches 3.300 below 0.85. It can sink current. The cap concerns evaluation alone.

### Limits of the statement

**Delay.** The evaluation drop bound leaves over 5.294 mV to the guard. In the four-remote comparison at c = 70 and R = 20 Ω, add a single missed charge of (3.300−0.040)δ fC to the head width. At δ = 0.11 ps the drop allowance becomes 299.91833 mV. At 0.12 ps it exceeds 300.392 mV. This calculation measures sensitivity to one shortfall. A delayed feedback law can miss support repeatedly or supply the wrong current during sensing. No positive delay tolerance is certified.

**Exactly four** is a uniform count for the 32+32 family with equal halves in the stated range, **only for 0 < R ≤ 20 Ω** and with sustained pulses allowed. Five unanimous rows at 45 fF per half, with the offsets, storage injections and 0.01 mA loaded-line withdrawal of §6, defeat every head policy capped at 3.300 by 434 ps. For four remote lows with the same offsets and storage injections, and no line withdrawal, a separate exclusion applies for R > 0.40/2.759903832 kΩ (about 144.933 Ω) with sufficiently long drive, even with unlimited head current. At 160 Ω and 45 fF per half it applies by 160 ps. Strictly above 20 Ω and up to and including that exact threshold the four-row guarantee and the optimal controller limit are unresolved here. Failure of a sufficient test or of one particular controller cannot settle the latter. Neither converse asserts a bit flip, a wrong logic result or a minimum failure time.

**Mapping a wire.** R measures the entire connection from the ideal head node to the ideal remote node. There is zero internal resistance within each group. For a layout, a resistance between centers of halves and a resistance to the far end describe different reductions. Neither extraction alone proves that all local voltages follow these two nodes. A reduction would need error bounds for local charge and voltage through both edges, sensing and return. There is **no word-line slew bound** here. No positive guarantee follows for a finely divided line even at the same total resistance. Section 6 gives an exact obstruction with one far leaf.

**Four taps.** The sufficient test must handle clustered selections as well as one per tap. On the four-tap path of §7 the cluster (0,4,0,0) defeats the specified static test at **every positive equal link resistance**, even with free reference offsets and arbitrary continuous piecewise affine storage potentials on the independent interval records. This is a limitation of that proof class. It leaves the circuit and other certificates open.

## 2. The cut theorem

Use one signed voltage xᵢ = σ(bᵢ−1), with σ = +1 for a rise and −1 for a drop. Write gᵢⱼ = gⱼᵢ ≥ 0 for conductance, summing parallel wires and putting zero on absent edges. On a closed phase [0,E] let xᵢ, Tᵢ, Dᵢ be continuous. For a scalar hᵢ assume

    lᵢ(v−u) ≤ hᵢ(v)−hᵢ(u) ≤ uᵢ(v−u)     for u ≤ v,   0 < lᵢ ≤ uᵢ.

Use an absolutely continuous normalized charge Yᵢ, with hᵢ(Tᵢ) absolutely continuous, and set

    yᵢ = Yᵢ − hᵢ(Tᵢ),        −Bᵢ ≤ Yᵢ − hᵢ(xᵢ) ≤ 0,       Bᵢ ≥ 0.

The integration below only uses absolute continuity of yᵢ if the law is stated directly for yᵢ′. The Lean statement uses the split above, as supplied by the circuit, so both derivatives in the next display exist almost everywhere. For each i assume, on an active set of times,

    Yᵢ′ − (hᵢ ∘ Tᵢ)′ ≤ Dᵢ − Σⱼ gᵢⱼ (xᵢ−xⱼ)       almost everywhere.

Whenever t > 0 and xᵢ(t) ≥ Tᵢ(t), the active set must contain a left neighborhood of t within the phase. A pointwise derivative at equality would not suffice. D includes whatever cost is needed for moving the reference.

Take a nondecreasing real K on subsets with K(∅) = 0. For each nonempty S require Σᵢ∈S yᵢ(0) < K(S). Put Δᵢ(S) = K(S)−K(S∖{i}) for i ∈ S. If, for all such S and all t,

    Σᵢ∈S Dᵢ < Σᵢ∈S,ⱼ∉S gᵢⱼ [
         Tᵢ − Tⱼ + Δᵢ(S)/uᵢ − (Δⱼ(S∪{j})+Bⱼ)/lⱼ ],

then Σᵢ∈S yᵢ(t) < K(S) throughout. In particular

    xᵢ(t) < Tᵢ(t) + (K({i})+Bᵢ)/lᵢ.

At a single observation time the last Bᵢ can be replaced by any nonnegative tighter lower-residual allowance valid then. The full set tests just the total D. Fixed references give linear constraints on K, up to exponentially many sets.

**Proof.** Finitely many continuous sums give a least bad time if any fails. All inequalities are weak there and one or more sets touch. Choose any touching S. Deleting i gives yᵢ ≥ Δᵢ(S) ≥ 0, including a singleton by the empty identity. Hence xᵢ ≥ Tᵢ and the upper slope gives xᵢ ≥ Tᵢ + Δᵢ(S)/uᵢ. Adding j outside gives yⱼ ≤ Δⱼ(S∪{j}). Its lower residual and lower slope give xⱼ ≤ Tⱼ + (Δⱼ+Bⱼ)/lⱼ, also true below Tⱼ.

Symmetry cancels the internal wires in the sum of outflows. The remaining sum dominates the displayed crossing expression. Thus the continuous sum of D minus actual outflow is negative at contact. It stays negative on a common left interval on which every inside law applies a.e. Integrating the AC increments there makes the sum at contact at most its strictly smaller earlier value. Ties require no tie breaking. The singleton conclusion follows from the lower residual and the positive lower slope. ∎

[Cut.lean](lean/Cut.lean) uses the primitive characterization of absolute continuity, extends paths constantly outside the phase when necessary, and uses the project's `Hold.primitive_deriv_ae` and `Hold.first_failure`. The first bad time is proved to lie no later than a proposed failure on the closed phase. Only the local laws on the open phase are used. The field `on` may select different neighborhoods for different vertices.

## 3. From the cell to a cut

On storage coordinates (1−H,L) use signed total charges z = (−ΔQ_H,ΔQ_L) with z′ = F + u as in `capacity/PROOF.md` §2. The inverter and shunt references use the ideal storage rails with actual offsets. The access source reference uses its storage rail, b = 1 and effective gate zero. I denotes current from line into an access drain and Q denotes that drain's charge. All statements below about devices use **interval enclosures** on the closed line domain [0.70,1.10] for both drains. Point simulations supply none of them.

### Storage and continuation

Apply the published 32 storage faces, 17 levels and idle contractions locally. The full-grid storage rows and single-drain charge rows have positive diagonal dominance slack before exclusions. Summing drain rows at each separate tap and adding C preserves strict dominance. A resistor changes only current. Integrate the charge Jacobian on a segment at fixed controls and use a coordinate of largest voltage change. The corresponding charge change is bounded below in magnitude by that change times the uniform slack. This proves injectivity and a Lipschitz inverse on the image. Continuity across source/drain exchange, invariance of domain and the uniform separation of an interior ball from its boundary give a continuous local inverse also as controls vary.

For an input u with 10 ps budget b use the persistent history

    A(t) = max over 0 ≤ s ≤ t of ∫ₛᵗ (|u|−b/10).

This is the primitive minus its running minimum. On any interval the change of the minimum is bounded by the variation of the primitive, hence A is AC and A′ ≥ |u|−b/10 a.e. Complete windows contribute at most zero. The remaining shorter interval spends at most b, so 0 ≤ A ≤ b. Use b = 0.05 on storage and 0.10 at a line head, without restarting the history at any phase change.

For each direction p keep p·z below its level plus |p_H|A_H + |p_L|A_L. The initial rectangle satisfies the ready levels. Selected cells use K0, ready cells K16. On deselection contract linearly through one level per ps to K16 in 16 ps. For a slice k to h the interval test at every retained possible contact is

    sup p·F + 0.005 ‖p‖₁ + k_p − h_p < 0.

The finite closed tile cover includes every left limit at contact. The same left-interval argument excludes a first storage contact, and retained records avoid the chart boundary. The selected atlas has 344,393 retained records and 693,292 drift checks. The storage enclosure reaches at most 0.320000001 in absolute deviation. Returning a ready row to the selected limits only enlarges the bounds. All of this uses the existing interval audit, including gate-bin coverage and the shared word-line constraint.

Work up to a common first chart, storage or line exit on either line. In charge coordinates the published local existence argument uses nonempty compact convex current sets, upper semicontinuity in state, time measurability and locally integrable bounds. The extra wire terms are continuous and bounded on each fixed guarded graph. At a prospective finite endpoint charges have limits by the integrable bound, and voltages have limits by inversion and control continuity. Each comparison below ends strictly inside the required domain on that closed prefix. This excludes exit and permits continuation. At changes of law close the old interval first. No uniqueness of trajectories is used.

### Charge construction and the interval premises

Multiply total physical tap charge **plus** the chosen sum of cell potentials by σ. Subtract head A where applicable and the storage histories weighted by the absolute slope budgets of the potentials. Call the result Z. Define h(x) to be σ times shunt charge plus the similarly signed idle drain charges evaluated at their stored source rails and 0.820 b per selected terminal with the same sign, where b = 1+σx. In precharge use zero-gate rail-source drain charges for all rows. Extend h linearly outside the guarded chart for evaluating references. Idle and recovering drain slopes lie in [0.7977,0.8623], so h has slopes in [c,min(1.035 c,82.6)]. Enclose Z−h(x) in [U−B,U] with a **fixed** U for this test. Set Y = Z−U. Thus x ≤ T at entry implies y ≤ 0. The derivative uses total charge balance and AC storage, never a word-line derivative.

The following is the interface to the repository. `capacity/src/ports.cpp` uses `column.hpp`, `enclose.hpp` and the underlying interval law. The receipt is `capacity/evidence/ports.csv`. [probe.cpp](src/probe.cpp) includes that program and adds interval evaluations on exactly its retained records. [bounds.py](src/bounds.py) checks the rounding and charge arithmetic. It also writes the constants it used as Lean statements, which Lean must accept against the definitions and theorems in `lean/`. Quantities ending in `_dd` and `_ds` are the drain and source partials of Q.

| Bound assumed by the reduction | Evidence and program |
|---|---|
| Storage faces, launch, inverse slacks, plateau coverage, 16 ps contraction | `levels.csv` and `coverage.txt` in the capacity evidence, audited by `column.hpp` and `ports.cpp` |
| Ready/recovery terminal excursions, idle/recovery I and slopes, selected currents, Q, z, launch and plateau bounds | `ready_*`, `recovery_*`, `idle_*`, `rec_*`, `IH`, `IL`, `QL`, `zH`, `zL`, `launch_QH`, `plateau_QH` from `ports.cpp` |
| Joint bounds on I−a F_L−b F_H and the coefficients in thousandths | `load`, `signal`, `fast` and their coefficient entries from `ports.cpp`. The last uses the additional fast contraction |
| Residual Q−0.820 b, joint residual with P and the high-current restriction on P | `residual` and `experiment` in [probe.cpp](src/probe.cpp), evaluated before taking hulls |
| Independent record boxes for §7 and the path bound | Private export of `experiment` and [stop.py](src/stop.py). Only the path instructions and dual calculation are distributed here |

The two idle error products Aᵢ and Aᵣ are the largest source excursion times largest absolute cross-slope in the corresponding ready or recovery class. Each signed difference from a rail-source drain charge costs one product. The width pays twice. Thus 72 Aᵢ ≤ 0.00016 and 2((36−k)Aᵢ+k Aᵣ) ≤ 0.00058 for k = 0,…,4. Idle currents are nonnegative and at most 0.000402. The selected H current is in [−0.000507,0.000001], and L current is nonnegative.

On a low terminal with b ≤ 0.85, the load interval gives

    P = 0.514 z_L + 0.166 z_H,
    I − 0.514 F_L − 0.166 F_H ≤ 0.769066387.

The enclosure retains cancellation of the common channel by bounding (1−a)I + a(I−F_L)−b F_H jointly. The load restriction re-evaluates the low access drain only on [0.70,0.85]. On records where I could exceed 0.769066387, P ≤ 0.660347221. Use ψ = min(P,0.6604). Above the clip I alone suffices. At the kink P′ vanishes almost everywhere on the level set, so the chain rule gives the same comparison a.e. The histories cost 0.005·0.680 in rate and 0.05·0.680 in width even when clipped.

Put q = Q−0.820 b. For L, q lies in [−0.372494,0.079314] and q+P in [−0.590570,0.887138]. Thus q+ψ lies between min(−0.590570,−0.372494+0.6604) and 0.079314+0.6604. Adding the history span gives width < 1.365. The rate rounds up to 0.772467. H uses no potential, with q in [−0.300,0.080]. Plateau upper endpoints shrink to −0.197 for H and −0.206625 for L. Separate fixed origins per terminal are allowed since the data do not change. Either plateau width is below 0.176.

For the low signal use ψ = 0.522 z_L on **one** selected L. On the plateau the signal interval gives I−0.522 F_L ≥ 0.531360803. After paying history this supplies at least 0.52875. The extra width 0.522(span z_L + 0.05) is at most 0.842. All other signal potentials are zero.

## 4. Two taps and evaluation

Take l = c and u = 1.035 c in the cut test. For the motion cost one can still use the sharper upper slope 82.6. Use the same positive level d on **all three** nonempty sets. For base costs D₀,D₁ put

    d = 1.035 (B₀+B₁)/2
    w = [ R(D₁−D₀) + (B₀−B₁)/c ] / 2
    eᵢ = (d+Bᵢ)/c.

Set T₁ = T₀+w. The singleton crossing bounds minus the corresponding D's are

    (−w + d/(1.035 c) − B₁/c)/R − D₀ = −(D₀+D₁)/2
    ( w + d/(1.035 c) − B₀/c)/R − D₁ = −(D₀+D₁)/2.

The full set needs D₀+D₁ < 0. Thus this one strict inequality suffices, with the starting test. If T₁ gains R s, the two current budgets can be replaced by D₀−s and D₁+s. This observation pays for unequal motion during return.

In evaluation let k count selected rows at this tap, including either terminal kind, and let a be 1 at the head and 0 remotely. From §3 use

    B = 0.00016 + k W + 0.10 a
    D = k r + (36−k) j + (0.01−m) a.

Here D inside a calculation denotes the derivative allowance, distinct from the pulse endpoint. The 36 is an upper bound on attached count. Table entries precede the adjustments below.

| Comparison | σ | W | r | j | m | Reference rule |
|---|---:|---:|---:|---:|---:|---|
| Lower guard | −1 | 1.365 | 0.772467 | 0.000402 | 3.300 | min T = 0.1501 |
| Upper guard | +1 | 0.452 | 0.000507 | 0 | 0.040 | min T = 0.0101 |
| Only H | −1 | 0.380 | 0.000001 | 0.000402 | 0.040 | T₀ = max(0.0101,0.0045−w) |
| Some L | +1 | 0.176 | 0.000507 | 0 | −0.060 | T₀ falls from 0.0751 to −0.1099 |

For each guard test with minimum F use T₀ = F+max(−w,0) and T₁ = F+max(w,0). Only the lower guard uses clipped P, on selected lows. In the relevant direction every contact has a left neighborhood with b ≤ 0.85 for the low load, or b ≥ 1.01 for the upper guard. The head support therefore applies whenever needed. The signed storage histories dominate the injected contribution even at variable potential slope. All taps start below the references, hence every subset starts at most zero, strictly below d. The two guard tests cover both edges through E.

For **only H** use the stated references from release through E. T₁ ≥ 0.0045 and T₀ ≥ 0.0101, so this includes a repeat launch. At the head b ≤ 0.99 locally whenever needed. At observation the largest H residual falls from 0.080 to −0.197. For the negative sign this raises the lower bound on Y−h(x) by 0.277 per H. In the singleton readout subtract 0.277 k₀/c from T₀+e₀. Keep d and w unchanged.

For **some L** start a fresh comparison at physical time 10 with the same histories. Pick a single selected low, add 0.842 to B and subtract 0.52875 from D at its tap. This takes credit for the plateau signal. Counting the generic reverse-current allowance even for that terminal is conservative. Add 82.6·0.00265 = 0.21889 to both D's. Compute w with these changes. The reference T₀ falls linearly by 0.185 over 70 ps, then stays at −0.1099 through D. Its speed is less than 0.00265. Both initial references exceed 0.055, above the proved rise bound. Locally at a head contact b ≥ 0.89, so p ≤ 0.06. The positive sign and the upper bound on p explain the negative m in the table. Throughout [80,D] the head rise is below −0.1099+e₀.

### Exact comparisons on the box

[Pair.lean](lean/Pair.lean) proves the singleton identities' strict consequences and the graph cuts for two vertices. [Numbers.lean](lean/Numbers.lean) works in millionths of a fC and millionths of a mA. It expands every required maximum into separate inequalities. Each signed voltage slack, multiplied by 7·10¹², has the form

    a + x X + z Z,       X = 70/c,    Z = 50 R.

For example the coefficients of w are (0,50000(b₀−b₁),70000(d₁−d₀)) for integer widths b and rates d. The expansion back to physical units is proved in Lean. Since 0 < X,Z ≤ 1, a + min(0,x) + min(0,z) > 0 proves strict positivity throughout the real box. This even relaxes the lower bound on X. It does not relax the physical slope limit used for motion. Lean's kernel checks the finite choices, including all 14 count splits and all 20 choices of split and compensated location. The first three comparisons ignore that location. Existence of one occupied tap suffices to index them. [Readout.lean](lean/Readout.lean) translates the signal and return bounds. [Apply.lean](lean/Apply.lean) constructs the two-tap test and applies it directly to a lower-guard path.

| Signed bound in V | Strict result |
|---|---:|
| Largest drop through E | < 0.294706 |
| Largest rise through E | < 0.051468 |
| Only H, head drop on [80,D] | < 0.029396 |
| Some L, head rise on [80,D] | < −0.074212 |
| Either sign by 40 ps of precharge | < 0.004175 |

The separate fraction check uses the endpoints c = 70,82.6 and R = 0,0.020. The zero endpoint checks only the affine closure, never a division by zero. No voltage or time trajectory is sampled.

## 5. Return and reuse

With word lines off take either sign, no potential and B = (0.10058,0.00058). The total absolute cell current at either tap is at most 32·0.000402+4·0.002212100 = 0.0217124, including late idle time. For the head, at x₀ ≥ 0.0015 the precharge supplies at least 0.060 of signed restoration. Put D = (−0.028,0.022), using 0.022+0.010−0.060 at the head. Even at x₀ ≥ 0.0015−0.000005 the 0.0002 loss is covered by the rounding slack. This gives a genuine neighborhood for the a.e. law.

First keep the guard with T₀ = 0.295 for drop and 0.055 for rise, T₁ = T₀+w. Entry follows from §4. Here w > 0 and max(e₀,w+e₁) < 0.005. Hence both guard boundaries are excluded during restoration. For the sharper comparison, measure t from E and put

    v = 0.295 exp(−0.16 t)
    T₀ = 0.0015 + v
    T₁ = 0.0015 + w + (1+18 R)v.

Both references start above the evaluation errors. Extra head support is at least 40v, with the same 5 µV neighborhood allowance. The moving references cost at most 82.6·0.16v and 82.6·0.16(1+18R)v respectively. The first coefficient is less than 40−18 and the second less than 18 for R ≤ 0.020. Use s = 18v in §4. The difference R s pays the remote motion while the head still has enough current. References can leave the chart without evaluating a device there.

For t ≥ 40, v < 0.000490160. Lean lower-bounds exp(0.8) by its positive Taylor sum through degree 9, raises to the eighth power, and uses monotonicity. The fraction check instead uses degree 24 at 6.4. Both

    0.0015 + v + e₀,       0.0015 + w + (1+18R)v + e₁

are below 0.004175 and decrease thereafter. Storage is ready after 16 ps. The next launch needs readiness and at most 0.0045 tap error. The special initial rectangle is used only once. Induction gives the result on every finite prefix, and the minimum cycle length rules out finite accumulation. Nothing in the comparisons clears the history of a previously selected row.

## 6. Necessity from charge balance

Let S be any set of nodes, τ the length of a guarded interval and V the width of the guard. At i write dᵢ for the voltage drop and φᵢ for the time integral of voltage above the bottom of the guard. Then dᵢ ≤ V and 0 ≤ φᵢ ≤ Vτ. Suppose that

    Cᵢ dᵢ = drawᵢ − supplyᵢ + Σⱼ gᵢⱼ (φᵢ−φⱼ),
    Cᵢ ≥ 0,    Σ_S Cᵢ ≤ C⁺,    Σ_S drawᵢ ≥ Lτ−A,    Σ_S supplyᵢ ≤ Mτ.

Summing cancels internal currents. Each cross term is at least −gᵢⱼ Vτ. Bound the left side by V C⁺, first using dᵢ ≤ V even for a rising node. Necessarily

    τ (L − M − V Σᵢ∈S,ⱼ∉S gᵢⱼ) ≤ V C⁺ + A.

[Balance.lean](lean/Balance.lean) proves this implication, the two exclusions below and the edge charge inequality. It assumes the local integrated balance and the summed input bounds. For example, a positive deficit imposes a deadline regardless of what signal generates the supply.

### A common adverse pattern

Use 32+32 rows, equal 45 fF halves on both lines, start at the rails, put all selected L terminals on the loaded line, and use the specified fast offsets on those cells. The two inverter devices draining at H have −30 mV, those draining at L have +30 mV and both access offsets are +30 mV. Raise the selected word lines linearly to 1 by 10 and hold there. Use constant signed storage injections −0.005 at both nodes of each selected cell during evaluation. Idle orientations can be arbitrary. Except as specified below all other injections are zero. These choices spend at most the sliding budgets even across their edges.

Suppose both lines remain in the **closed** guard under any head policy giving locally integrable currents and a continuing solution with the same charges, no extra storage and no remote source. The storage results apply up to the prospective exit. Full drive at the fixed offsets allows the 16 further contractions in `capacity/PROOF.md` §3. The 467 sustained records give, from 26 ps onward,

    I − 0.516 F_L − 0.116 F_H ≥ 0.686815713.

For τ = D−26, integrate using F = z′−u. The injection sign adds 0.005·0.632 to the rate. Endpoint storage changes cost at most 0.516 span z_L + 0.116 span z_H per selected terminal. The selected drain charge contributes **final minus initial** Q to draw. Its adverse endpoint costs at most span Q_L. For idle drains separate the line-voltage secant at rail source and pay for source excursions at both ends. This gives the displayed balance with shunt plus idle slope in Cᵢ and the remaining corrections included in draw. No derivative of a changing capacitance is taken.

For k selected, n idle, total external shunt C and loaded-line withdrawal wᵤ in the cut, take

    L  = k (0.686815713 + 0.005·0.632) + n·0.000000035 + wᵤ
    C⁺ = C + n·0.862240186
    A  = k (span Q_L + 0.516 span z_L + 0.116 span z_H) + 2 n Aᵢ.

The program checks the intervals at their published precision, including Aᵢ = 0.055000001·0.000037665. In the following table V = 0.40.

| S | k,n,C | wᵤ | M + V Σ g across cut | L | V C⁺ + A | D | Excess charge |
|---|---|---:|---:|---:|---:|---:|---:|
| Whole loaded line | 5,59,90 | 0.01 | 3.300 | 3.459880630 | < 65.092 | 434 | > 0.140 |
| Remote tap at 160 Ω | 4,28,45 | 0 | 2.500 | 2.759903832 | < 34.651 | 160 | > 0.176 |

For the first row the head cap is the only policy restriction on supplied charge. The resistor disappears, independent of the five rows' placement. For the second row all four are remote, and the head is unrestricted. Staying guarded limits the single crossing inflow to 0.40/R. A longer pulse contains the indicated prefix. The exact positive-deficit criterion in §1 follows by varying R, including the small interval just below 145 Ω. If the opposite line exits first the joint guard has already failed. A policy can know the data and future inputs. The argument excludes a continuing guarded solution and gives no benefit to a policy that prevents continuation.

### A fine line with an arbitrarily fast edge

Give each of 64 taps one row and 110/64 fF. Start at 1 V with storage at the rails and no noise. Raise the far leaf's word line continuously to 1 in τ ≤ 10 ps and hold it. Consider the H line. The launch drain charge is at least 0.880753542 and the plateau value at most 0.704485384 while guarded. Even a rise to 1.10 absorbs only 0.171875 in the shunt. Conductive draw is at most 0.000000531 and outward wire current at most 0.40/R. Integrated conservation requires

    (0.40/R + 0.000000531) τ ≥ 0.004393158.

For every positive last resistance choose a shorter ramp. At 10 Ω, 0.0001 ps suffices. The model permits such ramps because it has instantaneous charge and no slope restriction. This is a counterexample to unrestricted transfer to fine lines, without any claim of physical validity for such an edge.

## 7. Exact scope of the four-tap obstruction

Use a path of four taps, 16 rows and 22.5 fF each, equal positive R per edge. Only the **static lower-guard test** is at issue. Let l = 35.2632, u = 36.2968, allow any nondecreasing K and independent fixed Tᵢ ≥ 0.150 (relaxed from 0.1501), and demand singleton drop bounds at most 0.300. For counts k = (0,4,0,0) starting at the head use

    Bᵢ = 0.00016 + kᵢ W + 0.10 [i=0]
    Dᵢ = kᵢ r + (16−kᵢ) 0.000402 − 3.29 [i=0].

The full set requires r < r* = 0.816470. Put δ = r*−r. The charge test and the cut test impose incompatible bounds on W.

**Potential lower bound.** Use one continuous piecewise affine function ψ(X,Y) of the two signed storage charges X = z_L, Y = z_H. Allow arbitrary finite subdivisions and either sign of slope. Each retained record provides a rectangle in (X,Y) and independent intervals for q = Q−0.820 b, I, J = I−F_L and f = F_H. The q interval uses the entire guarded range. The low load is re-evaluated on [0.70,0.85]. On every piece meeting the rectangle require, for every independent triple,

    ∇ψ · (I−J,f) ≥ I−r + 0.005 C,
    W ≥ span over all records of (q+ψ) + 0.05 C.

Here C is the sum of the two global absolute partial-derivative bounds. Closed intersections test adjacent slopes at a kink. Dropping both history terms only weakens the necessary conditions.

Take joined segments of increments τᵢ(Iᵢ−Jᵢ,fᵢ) inside the corresponding rectangles. Integrate the slope inequality on each segment, splitting at piece boundaries. Along a shared edge the tangential derivatives agree. Interior potential values telescope, giving

    W ≥ q_end − q_start + Σ τᵢ(Iᵢ−r) + (0.05 + 0.005 Σ τᵢ) C.

[stop.py](src/stop.py) specifies 84 record indices and durations. Start at (−0.370,0.340−15·10⁻⁹), with endpoint records 122327 and 197570, zero based. Take high I and J and low f, moving each inward by two nano-units. Use low q at the start and high q at the end with the same inward padding. Both endpoints of every segment lie inside its rectangle with more than two nano-units to spare. The total duration is 2.865497. The right side without history at r* exceeds 0.793304. This is an aggregate interval premise of the public replay. The device replay verifies containment, the joined increments and the strict bound with rational arithmetic against the pinned 344,393 records. Record 87231 additionally gives C ≥ (I−r*)/(max(|I−J|,|f|)−0.005) at its padded point, with positive denominator. Including history forces W > 0.819970 at r*. The weaker bound already gives

    W ≥ 0.793304 + 2.865497 δ.

These are paths through independent boxes used to sum constraints on a function. No continuous trajectory through those device states is asserted. The same history-free inequality per row applies to a joint piecewise affine potential tested on the product of four identical independent records, by moving all copies along the diagonal and dividing by four. This presumes the same uniform summed rate and width accounting.

**Cut upper bound.** Write tᵢ = l(Tᵢ−0.150) ≥ 0 and h ≥ tᵢ + K({i}) + Bᵢ for every i. Passing requires h ≤ 0.150 l. In addition to nonnegative inclusion increments use the relaxed proper cuts

    R l Σᵢ∈S Dᵢ ≤ Σ crossing [ tᵢ−tⱼ + (l/u) Δᵢ(S) − Δⱼ(S∪{j}) − Bⱼ ].

If r ≤ 0.60, then 4W alone exceeds 0.150 l. Otherwise the selected singleton needs more than 4·0.60 of current and each of its two crossing voltage terms is at most 0.150 by the singleton bound and the outside reference floor. Hence R < 0.125 kΩ.

The exact dual in [stop.py](src/stop.py) reconstructs nonnegative multipliers from 20 specified rows. It checks cancellation of all 15 K variables and four t variables and unit coefficient on h. The sum gives

    h ≥ a + b W + g R + d R r,       b,d > 0,    g + d r* = 0.

Only right-hand sides depend on R,r,W, so the same multipliers work throughout. The checker proves (0.150 l−a)/b < 0.578 and 0.125 d/b < 2.39. Thus passing would require W < 0.578 + 2.39 δ, contradicting the path inequality. With the original 0.1501 floor the limiting allowance at r* is below 0.577508. No curve fit or assertion about optimal break lines is involved.

Zero resistance merges nodes. The result says nothing about three taps, dynamic references, other residual decompositions, correlated device records, additional states or different local drivers. In particular a gate-dependent potential needs separate control of arbitrarily fast continuous gate motion. The failure is already forced by clustered selection. A test that covers only one row per tap would not justify arbitrary placement.

## 8. Proof boundary and replay

Lean proves the graph cut theorem for normalized paths, its two-tap form (`taps`), one finished numerical application to paths (the lower guard, `drop`), the scalar inequalities for the upper guard, both readouts and the return, the integrated cut converse and the numerical contradictions. The Lean theorem `twoTap` is the list of scalar inequalities, not the two-tap theorem of §1. The upper guard, both readouts and the return are applied to paths on paper. The [closed witness](lean/Witness.lean) uses the four-remote drop parameters, c = 70, R = 20 Ω and 80 ps. The reference and normalized physical charge move, the two voltages differ and the remote law applies even at equality with its reference. Two shorter positive-time balances exercise the five-row head supply and the four-row remote wire inflow with the same respective rate and reserve inputs as the exclusions. Together they show consistency of the mathematical interfaces. They are separate examples, with no claim that a transistor realizes all the favorable endpoint choices. The long guarded balances are precisely what the exclusion proves impossible.

The device expressions, interval implementation, storage audit, solution existence and continuation, history and potential reduction, correspondence of the physical current laws to the normalized paths, cycle induction, and the segment and dual arguments of §7 are outside the Lean kernel. The device replay uses the capacity project's binary64 assumptions, including round-to-nearest, gradual underflow, no contraction or reassociation, and the stated elementary-function enclosures. Program checks cannot establish the validity of those modeling or implementation assumptions. See [README](README.md) for the two replay modes, [prior work](prior.md) for scope, and [manifest](manifest.json) for the code, text and input digests.
