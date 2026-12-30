# A fixed delay in the two-tap evaluation clamp

The result concerns the positive one-to-four-row guarantee in the base package, `resistive/PROOF.md` §§1–5. Replace the instantaneous evaluation drive by the clipped law below. Keep the cell, line, controls and precharge unchanged. An AI wrote this proof and the accompanying software. No human has reviewed them. The [designer summary](README.md) gives the voltage limits. The most demanding lower-guard case is four remote rows. At the proposed boundary the line would have to lose at least 0.823680 fC beyond a reference charge. The delayed supply permits less than 0.757486 fC.

Units are V, mA, fC, fF, mS, ps and **kΩ** in formulas. Thus 20 Ω gives R = 0.020, and 1 mA for 1 ps moves 1 fC. Decimal bounds in the argument are exact rationals.

## 1. Circuit, timing and history

Use the base 1 V, 27 °C comparison cell. Its six transistors are each 1 µm wide and 45 nm long. The body connections, storage shunts, predictive device expressions, quasi-static charges, joint convex terminal-current sets and storage observation tolerance of at most 10⁻¹² V are those of the base. Each gate shift is fixed in [−0.030, 0.030] V and affects both current and charge. Supplies are ideal. Observation adds no load.

Each line has two equipotential taps, head 0 and remote 1, joined by one resistor with 0 < R ≤ 0.020. The row groups agree on both lines. There are 1–36 attached rows per tap. There is no coupling capacitance between taps or lines. For each line choose one common c ≥ 70. With n attached rows and external shunt C, each tap must satisfy

    c ≤ C + 0.7977 n ≤ C + 0.8623 n ≤ min(γ c, 82.6),   γ = 1.035.

Initially all word lines are off, storage is within 0.00025 V of the intended rails and both taps are within 0.003 V of 1. Each evaluation selects one to four distinct available rows of arbitrary data and placement. Their word lines start at zero, are continuous in [0,1], lie in [0.98,1] from 10 to D ≥ 80 and return to zero at E with D < E ≤ D+4. Other word lines stay at zero. Keep the selection labels through E. There is no upper limit on D and no slew bound. After E, with all word lines off, precharge each head with g(t)(1−b₀) for at least 40 ps, with g bounded, measurable and at least 40.

For head voltage b₀, the current law in evaluation is

    k(v) = clip(5(1−v), −0.05, 0.05)
    j(v) = clip(81.25(0.89−v), 0, 3.25)
    p(t) = k(b₀(t−τ)) + j(b₀(t−τ)),       0 ≤ τ ≤ 1.

The delay is **constant during one evaluation**. It may differ between lines and between evaluations. Only this evaluation clamp is delayed. Launch and the switch to precharge at E are immediate, and precharge uses the present voltage. Use constant initial voltage history before the first launch and the actual continuous history thereafter. For any old voltage, −0.05 ≤ p ≤ 3.300. A present tap voltage below 0.85 still puts its cells in the low-voltage device interval. It need not give full clamp current at that instant.

On every sliding 10 ps interval, the integral of the magnitude of each signed disturbance is at most b = 0.10 at a head or b = 0.05 at a storage node. The remote tap has none. Disturbances may be correlated and locally integrable with unbounded peaks. Exclude impulses. With zero disturbance before the first launch, keep one persistent history for each input u,

    A(t) = max over 0 ≤ s ≤ t of ∫ₛᵗ (|u|−b/10).

Complete windows cost at most zero and the remainder costs at most b. Subtracting the running minimum from the primitive gives an absolutely continuous A with 0 ≤ A ≤ b and A′ ≥ |u|−b/10 almost everywhere. In particular the magnitude of the signed integral on [s,t] is at most A(t)−A(s)+(b/10)(t−s). No crossing, read or phase switch resets A.

## 2. The path and its device inputs

Work on any closed prefix before a possible exit from the base chart. Let Pᵢ be physical tap charge and Iᵢ the sum of currents flowing into cells. With head disturbance u, charge balance almost everywhere is

    P₀′ = p − I₀ + u − (b₀−b₁)/R
    P₁′ =   − I₁     + (b₀−b₁)/R.

[Model.lean](Model.lean) states these two equations in integrated form on every subinterval. U in `Path` is the primitive of u. Each `Tap` has k selected terminals, m of them L. The rest current sums the idle and selected H terminals. [Cell.lean](Cell.lean) models each selected L separately. For either signed storage coordinate z, its balance is

    |z(t) − z(s) − ∫ₛᵗ F| ≤ A(t) − A(s) + 0.005(t−s).

Here z = (−ΔQ_H, ΔQ_L) in the base charge convention and F is the corresponding intrinsic flow. These bounds follow by integrating the differential model and applying the history estimate. The formal statements use integrable current representatives satisfying the device intervals. Point values on null sets can be chosen from the admissible records. Extend functions beyond the prefix as needed, for instance by constant continuation for continuous states. Use the available plateau endpoint, truncated to the prefix when necessary. The proof imposes no derivative on actual line voltage or word-line voltage.

### Which numbers come from devices

The following are hypotheses. The delayed proof does not regenerate the device enclosures.

| Input | Evidence in the base package |
|---|---|
| Idle current in [0, 0.000402], H in [−0.000507, 0.000001], L in [0, 1.335178], plateau L ≥ 0.201355 | `capacity/evidence/ports.csv`, including the plateau lower endpoint 0.201355887 |
| Idle charge slopes, source error, signed storage spans, joint load and signal inequalities below | Port and storage receipts, including `ports.csv` and `levels.csv` |
| The selected residual intervals below, the joint lower endpoint −0.590570 and the high-current restriction on the potential | Additional base device run in `resistive/src/probe.cpp`, including its residual and experiment tests. The port table alone does not supply these. |
| Inverse and storage-face conditions, recovery current and charge intervals | Base storage audit and the return inputs of `resistive/PROOF.md` §§3–5 |

Let Hᵢ(b) collect the shunt charge, idle drains evaluated at their source rails and 0.820 b per selected drain. Its secant slopes are in [c, min(γ c, 82.6)] by the device slopes and load match. Extend linearly outside the chart with slopes in that interval for comparisons. For the residual q = Q_drain − 0.820 b use

| Selected type | Full evaluation | Plateau upper endpoint | Plateau width at most |
|---|---:|---:|---:|
| L | [−0.372494, 0.079314] | −0.206625 | 0.166 |
| H | [−0.300, 0.080] | −0.197 | 0.103 |

The total idle residual width per tap is at most 0.00016. The `Residual` hypothesis adds these widths about a fixed lower endpoint e⁻ for P−H(b), with upper endpoints e⁺ and e⁺ᵖ. Let A₀ be the head history and A₁ = 0. Define auxiliary voltages by

    Hᵢ(ℓᵢ) = Pᵢ − eᵢ⁺ − Aᵢ,      Hᵢ(Uᵢ) = Pᵢ − eᵢ⁻ + Aᵢ.
    Bᵢ = 0.00016 + 0.452 kᵢ + 0.10 [i=0].

Positive lower slope gives a continuous inverse on the extended line. Lean takes the defining equalities and continuity of these auxiliary paths and proves ℓᵢ ≤ bᵢ ≤ Uᵢ. Each distance from bᵢ costs at most Bᵢ/c. The full distance from ℓ₀ to U₀ can contain **two** copies of the history. Write ℓᵖ for the choice using the plateau upper endpoint.

### The two directions of the tap gap

Put r = 0.000507, I* = 1.335178 and J = 0.000402. Define

    i(k) = k I* + (36−k) J
    F(a,b) = max(γ a+b, a+γ b)/(1+γ)
    d₁ = max(0.009, R F(3.31+r k₀, i(k₁)))
    d₀ = max(0.009, R F(r k₁, i(k₀)+0.06)).

Then throughout evaluation

    ℓ₀ − U₁ ≤ d₁,              ℓ₁ − U₀ ≤ d₀.                     (1)

For the first direction, take an excursion above d₁ starting at equality. Entry error is at most 0.0045 per tap, so such a starting point exists for any violation. Over the excursion the average resistor current w from 0 to 1 is at least d₁/R. The average rates of H₀(ℓ₀) and H₁(U₁) are at most a−w and at least w−b respectively, with a,b the arguments of F. The head budget includes 3.300 supply and 0.010 noise rate. Divide by the respective secant slopes. The gap increment per unit time is at most α(a−w)+β(b−w), with α,β in [1/(γ c),1/c]. Its weighted average of a,b cannot exceed F(a,b). Thus the gap cannot grow. The other direction pays 0.05 for sinking and 0.01 for noise. This proof also covers zero voltage increments by choosing either admissible secant slope.

[Gap.lean](Gap.lean) uses 0.020 in place of R in (1) for uniform constants. For the more precise second direction, with m head lows, retain R and bound the other head currents by J. Since the remote reverse current is at most (4−m)r, the same comparison gives

    ℓ₁ − U₀ ≤ d* = max(0.009, R G),    G = 0.509(1.335178 m + 0.077).   (2)

In particular d₁ ≤ 0.087, d₀ ≤ 0.0551 and (B₀+B₁)/c ≤ 0.0273.

## 3. Lower guard and the last supply shortfall

Use drops xᵢ = 1−bᵢ, curves hᵢ(x) = −Hᵢ(1−x) and raw signed charges Yᵢʳ = −Hᵢ(Uᵢ). On each selected L form

    P = 0.514 z_L + 0.166 z_H,      ψ = min(P, 0.6604)
    cost = ψ + 0.514 A_L + 0.166 A_H + 0.218076.

Here P is a cell potential, distinct from physical tap charge Pᵢ. The offset 0.218076 = 0.590570−0.372494 is suggested by the joint lower endpoint. Lean uses only this number and does not assume that endpoint. Two storage faces give z_L+A_L ≥ −0.320557001 and z_H+A_H ≥ −0.186395987. Hence cost is nonnegative, including on the flat branch. The extra width is at most 0.6604+0.034+0.218076. Subtract the sum of costs at each tap from Yᵢʳ to obtain Yᵢ. Lean proves

    hᵢ(xᵢ) − (0.00016 + 1.365 kᵢ + 0.10 [i=0]) ≤ Yᵢ ≤ Yᵢʳ ≤ hᵢ(xᵢ).

At a **present** tap voltage at most 0.85 the joint device bound is

    I − 0.514 F_L − 0.166 F_H ≤ 0.769066387.

Where the present voltage is at most 0.85 and I exceeds 0.769066387, the input records give P ≤ 0.660347221. For an interval ending below the clip, the linear potential comparison applies over the entire interval since clipping the starting value can only help. For an interval ending above the clip, split at the last upward contact, if needed. Use I alone on the final flat part. Thus the cost-adjusted rate per L is at most 0.769066387 + 0.005(0.680) ≤ 0.772467. This interval proof includes any number of contacts.

Write S = Y₀+Y₁ and Sᵣ = Y₀ʳ+Y₁ʳ. The resistor currents cancel. When both drops are at least 0.15, integration gives

    S′ ≤ L − p,      L = 4(0.772467) + 68 J + 0.01 = 3.127204.      (3)

With four remote rows the remote condition alone suffices. Everywhere Sᵣ′ ≤ 4 I* + 68 J + 0.06 < 5.43. Rate inequalities here and below denote integrated inequalities over every interval satisfying their conditions.

The following outward bounds are proved in [Lower.lean](Lower.lean). The columns a,b cover d₁+B₀/c and d₀+B₁/c. The columns Δ₁,Δ₀ cover d₁+(B₀+B₁)/c and d₀+(B₀+B₁)/c. They bound x₁−x₀ and x₀−x₁ respectively.

| Selected at head, remote | a | b | Δ₁ | Δ₀ | M, mA |
|---|---:|---:|---:|---:|---:|
| 0, 4 | 0.0885 | 0.0350 | 0.1143 | 0.0363 | 3.178 |
| Other splits | 0.0815 | 0.0552 | 0.1009 | 0.0825 | 5.430 |

Set f = 0.15 and K = h₀(f)+h₁(f+a). From (1),

    S ≤ Sᵣ ≤ h₀(x₀)+h₁(x₀+a),       Sᵣ ≤ h₁(x₁)+h₀(x₁+b).

The map `Path.line` supplies these inequalities and every other field of `Line` in [Delay.lean](Delay.lean). At S ≥ K the head drop is at least f. A remote drop at most f would leave at least c(a−γ b) > 0 fC to go. At launch the raw charge is short by at least 2c(f−0.0045) > 20 fC. The first ps cannot reach K.

At any t with S(t) > K, start at the last s with S(s) = K. For 0 ≤ u ≤ 1 we have K ≤ Sᵣ(s−u)+Mu. The general case uses the raw rate. With four remote rows, a last remote drop of f during that ps would leave a deficit at least 70(0.0885−γ·0.0350) = 3.65925 fC. By (3) and the sink limit at most 3.178 fC could then be recovered. Hence (3) holds on the whole look-back in that case.

If x₀(s−u) is v below f, each term in the first raw upper bound loses at least cv. Thus b₀(s−u) ≤ 0.85+Mu/(2c). For 0 ≤ z ≤ 1 after s, the supply is at least 3.300−λ(1−z), with λ = 81.25 M/140. This uses M/140 < 0.04. Once z ≥ τ the supply is full while the excursion lasts. With μ = 3.300−L = 0.172796 and q = min(1,t−s),

    S(t)−K ≤ (λ−μ) q − λ q²/2 ≤ (λ−μ)²/(2λ).                     (4)

The crossing is in compensated charge. Earlier shortfalls already enter S(s), regardless of how many times the voltage crossed 0.85.

At either drop reaching 0.297, the secants and gap bounds instead require, with y = 0.147 and l(v) = min(v,γ v),

    S−K ≥ 70 min(l(y−Δ₁)+l(y−a), y+l(y−Δ₀−a)) − 5.56032.

The last term covers the two compensated widths. The signed slope choice matters when y−Δ₀−a is negative.

| Split | Upper bound from (4), fC | Minimum needed, fC |
|---|---:|---:|
| Four remote | < 0.757486 | 0.823680 |
| Other | < 1.407612 | 2.251680 |

This proves bᵢ > 0.703 on the whole evaluation, including both edges.

## 4. Upper guard and all-high read

### A two-tap charge comparison

For a signed voltage xᵢ and increasing signed curve hᵢ, put yᵢ = Yᵢ−hᵢ(Tᵢ) with −Bᵢ ≤ Yᵢ−hᵢ(xᵢ) ≤ 0. In this section Bᵢ includes the extra shift allowance. Suppose yᵢ′ ≤ Dᵢ−(xᵢ−x₁₋ᵢ)/R in a left neighborhood of relevant contacts, D₀+D₁ < 0, and xᵢ starts at or below Tᵢ. Choose

    d = γ(B₀+B₁)/2,       w = [R(D₁−D₀)+(B₀−B₁)/c]/2
    T₁ = T₀+w,             eᵢ = (d+Bᵢ)/c.

The three quantities y₀, y₁, y₀+y₁ stay below d. At first contact of the sum both terms are nonnegative and the sum rate is strictly negative. At contact of a single term the other is nonpositive. The secants give an excess outward wire current over Dᵢ of at least −(D₀+D₁)/2. Continuity supplies a common left interval and integration contradicts first contact, including ties. Thus xᵢ < Tᵢ+eᵢ. [Pair.lean](Pair.lean) uses a head law active already at y₀ ≥ −0.001 fC and a remote law valid everywhere. The sum is used in the first-contact argument. The conclusions of `cuts` and `pair` give the two individual bounds at the chosen endpoint. Vary the endpoint for pointwise bounds.

### Only the small current is shifted in the accounting

Add the following to the head comparison charge, with σ = +1 for a rise and −1 for a drop,

    σ ∫ from t−τ to t of k(b₀(r)) dr − 0.05 τ.

It lies in [−0.10,0] fC. Taking differences between endpoints converts the delayed k exactly to its present value because τ is constant. The boost j remains delayed. The integral evaluates k on the actual voltage history even if part of the interval precedes launch. It draws no extra physical current. This identity would need a new proof for varying delay.

For a rise use xᵢ = bᵢ, hᵢ = Hᵢ, Yᵢ initially Hᵢ(ℓᵢ) before adding the shift. For all-high use the drops, curves and raw charges of §3. The test data are

    Bᵢ = 0.00016 + W kᵢ + 0.20 [i=0]
    Dᵢ = kᵢ rₛ + (36−kᵢ) rₐ + (0.01−mₛ)[i=0].

| Test | W | rₛ | rₐ | mₛ | T₀ |
|---|---:|---:|---:|---:|---|
| Rise | 0.452 | 0.000507 | 0 | 0.040 | 1.0101 + max(0,−w) |
| All-high drop | 0.380 | 0.000001 | 0.000402 | 0.0395 | max(0.008,0.0045−w) |

**Rise.** At an active head, the nonpositive shift and lower slope imply ℓ₀ ≥ 1.01. This gives sufficient sink current from the present k. To exclude old boost within evaluation, suppose the old head was at most 0.89. At that earlier time ℓ₁ ≤ 0.89+B₀ʳ/c+d₀, using the original widths Bᵢʳ of §2. Now ℓ₁ ≥ 1.01−d₁−B₁ʳ/c. The remote history is zero, so its full auxiliary width costs just B₁ʳ. The rise in H₀(ℓ₀)+H₁(ℓ₁) would be at least

    70[0.12−γ(0.087+0.0551+0.0273−0.12)] = 4.82097 fC.

In one ps the most available is 3.300+0.010+4r = 3.312028 fC. An old sample before launch exceeds 0.89 by §6. Thus j is off. [Upper.lean](Upper.lean) proves both voltages below 1.053636.

**All high.** The active head has drop at least 0.0079, hence k ≥ 0.0395. Any old boost helps. At observation the H residual upper endpoint decreases by 0.277, so the head width can decrease by 0.277 k₀ in the final conversion alone. Keep d and w unchanged. [Limits.lean](Limits.lean) and [High.lean](High.lean) give head drop below 0.029507 on [80,D].

## 5. A low on either tap

Fix t in [80,D] with at least one selected L. During the plateau write

    Q = H₀(ℓ₀ᵖ) − H₀(0.89)
    Z = Q + H₁(U₁) − H₁(0.89).

Q is a head charge difference. Real head voltage at most 0.89 implies Q ≤ 0. Search [11,t] for the last Q ≤ 0, so a full ps of earlier plateau is always available.

### No such crossing

Now the old head exceeds 0.89 throughout [12,t], hence p ≤ 0.05. The joint signal input for an L on the plateau is I−0.522 F_L ≥ 0.531360803. Its storage interval is [−0.370557001,1.191350479]. Integration gives at least

    0.52875(t−12) − 0.842 fC

of draw per low. Here 0.531360803−0.005(0.522) > 0.52875 and 0.522 times the storage span plus 0.522(0.05) is below 0.842. Taking credit for just one low, the physical sum P₀+P₁ must decrease by at least

    (0.52875−0.05−0.01−4r)(t−12) − 0.842 − 0.10 ≥ 30.795096 fC.

If the final head were at least 0.9293, the rise bound at 12 and gap Δ₁ ≤ 0.1143 would limit the two voltage decreases to 0.124336 and 0.238636. The maximum loss including the plateau residuals would be

    82.6(0.124336+0.238636) + 0.00032 + 4(0.166) = 30.6458072 fC.

[Signal.lean](Signal.lean) and [Read.lean](Read.lean) use this contradiction. For comparison, the alternative moving-reference calculation in [check.py](check.py) uses **0.070 mA rounded up** at the head. Supply plus noise rate only requires 0.05+0.01 = 0.060 mA. Its separate no-crossing bound is 0.927688 V.

In fact the no-crossing branch is empty at these sample times. Subtract the two lower residual origins and the two charges at 0.89 V from total physical charge. At observation the head is above 0.89 V, so the remote upper auxiliary is at least 0.89−0.0885 by the location bounds. This gives a normalized total of at least −82.6·0.0885. Through 12 ps the increase apart from boost is at most 0.10+12(0.05+0.01+4·0.000507). If the head never reached 0.89 V before 12, boost was off and the initial normalized total was at most 82.6·0.229+1.80832. Otherwise start at the last such contact. There the normalized total is at most 82.6·0.163636+1.80832 by the upper guard, and at most 3.25 fC of delayed boost remains. The loss from 12 to observation is at most 28.878156 or 26.7290896 fC respectively, contradicting the required loss. This strengthening is on paper.

### A crossing and the old supply

Let m count the head L terminals. In the remainder of §5 use

    B  = 0.10016 + 0.166 m + 0.103(4−m)
    B′ = 0.00016 + 0.452(4−m)
    ρ = cR,        u* = 2/γ = 400/207
    H = 0.062028 − 0.201355 m
    F = 0.062028 − 0.201355 max(1,m),      M = 3.25+F.

B covers the head plateau width. B′ covers the remote full-evaluation width. The 0.062028 includes small supply 0.05, noise rate 0.01 and four reverse currents r. It is the current budget before credit for low-cell draw. If Q(t) ≤ 0 the desired voltage follows immediately from B/c. Otherwise the last contact s has Q(s) = 0 and Q ≥ 0 on [s,t]. Write J(r) = j(b₀(r−τ)) here.

In the plateau, Z′ ≤ F+J and Q′ ≤ H+J+(b₁−b₀)/R. For Q ≥ 0, the head excess over 0.89 lies between Q/(γ c) and (Q+B)/c. On the remote side use H₁(U₁)−H₁(0.89) = Z−Q. Taking its sign into account gives

    ρ Q′ ≤ ρ(H+J) + max(0,Z) − u* Q.                               (5)

For example when the remote difference is positive, c(b₁−0.89) ≤ Z−Q. When negative, the upper bound is (Z−Q)/γ. Both imply (5).

The head comparison across ℓ₀ᵖ and U₀ costs e₀⁺ᵖ−e₀⁻+**2A₀** ≤ B+0.10. Use (2) and H₁(U₁)−H₁(ℓ₁) ≤ B′. Whenever ℓ₀ᵖ ≤ 0.89−v for v ≥ 0,

    Q ≤ −cv,        Z ≤ K−2cv
    K = γ [max(0.009 c, ρ G)+B+0.10] + B′.                         (6)

Indeed ℓ₁ ≤ 0.89−v + (B+0.10)/c+d*. Pay the positive displacement at slope γ c, then use the lower slope c for the decrease v at both taps. In particular Q(s) = 0 implies d = K−Z(s) ≥ 0.

For z ≥ τ and s+z ≤ t, J(s+z) = 0. Earlier, an old voltage 0.89−v with v > 0 has age u = τ−z relative to s. The charge gains to s satisfy 2cv ≤ d+Mu by (6), and cv ≤ Nu by the head rate, with

    N = 3.25 + H + max(0.009 c/ρ,G) + (B+B′)/ρ.

For N the actual remote-to-head gap costs d*+(B+B′)/c, using just one side of each residual interval. If the old voltage is higher the boost vanishes. Thus on 0 ≤ z ≤ 1, as far as the excursion lasts,

    J(s+z) ≤ min(3.25, (81.25/140)[d+M(1−z)], (81.25/c)N(1−z)).     (7)

[Low.lean](Low.lean) and [Window.lean](Window.lean) prove (5)–(7) from the path, including the double history term.

### The first ps, including the interior of every step

Split ρ at 0, 0.25, 0.65, 1, 1.2, 1.3, 1.35, 1.4, 1.41, 1.425, 1.45, 1.5, 1.56 and 1.652. On [l,h] use c₋ = max(70,50l). Bound K above with c = 82.6 and ρ = h. Bound the coefficient 81.25 N/c above with c₋ in the denominator, c = 82.6 in N and ρ = l. Drop this third bound when l = 0. Zero is only an arithmetic endpoint.

Use 56 deficit bins with lower edges d₋ = 0,0.1,…,5.5. Use d₋+0.1 in the second bound of (7). The final bin extends to infinity, since at 5.6 the second bound already reaches the cap 3.25. Start with total bound S = K⁺−d₋ and head bound X = 0. Here S denotes a numerical bound on Z, separate from §3. At each of 24 equal steps take j* from the upper bounds in (7) at the left endpoint. Put

    S′ = S + (F+j*)/24,      W = max(0,S,S′).
    L(r) = W − u* X + r(H+j*)
    δ = max over r in [l,h] of max(0,L(r))/max(u*,24r+u*/2).

Update X to X+δ and S to S′. The linear upper bound for Z gives max(0,Z) ≤ W on the whole step. To check δ it suffices to use l, h and u*/48 clipped to [l,h]. On either side of the breakpoint the comparison after multiplying by the denominator is affine in r.

Here is the continuous-time justification used by Lean. If L(ρ) ≤ u*δ, the constant X+δ is a barrier by (5). Otherwise L(ρ) ≤ (24ρ+u*/2)δ. Fix **any** positive elapsed time a ≤ 1/24 in the step. Draw the straight line from X at the start to X+δ at a. If Q at a were higher, there would be a last contact on the way there. From contact to a the average of Q is at least the average of the line on that final interval, hence at least X+δ/2. By (5) its average rate is at most 24δ, no greater than the line slope δ/a. It cannot finish above the line. This also covers δ = 0.

[Enclosure.lean](Enclosure.lean) proves the integral and chord comparisons. [Steps.lean](Steps.lean) proves the endpoint reduction and induction through a possibly truncated last step. [Grid.lean](Grid.lean) and [Kernel.lean](Kernel.lean) check 5 × 13 × 56 boxes of 24 steps using integer upper rounding, with 10⁶ units per mA and 24·10⁶ per fC. The integer total carries an 8 fC offset so it may represent negative charge bounds. The proof in [Round.lean](Round.lean), [Induct.lean](Induct.lean), [Inputs.lean](Inputs.lean) and [Cover.lean](Cover.lean) checks the rounding direction, all real parameter values and the strict result X+B < 0.0393 c. The discrete computation uses kernel reduction. It neither samples waveforms nor quantizes the physical delay.

### After the first ps

Integrating the second term of (7) over one ps gives

    Z(s+1) ≤ K+F+81.25 M/280 − (1−81.25/140)d.

After that the boost is zero and F < 0. Equation (5) prevents Q from exceeding the larger of its bound at s+1 and

    Q_tail = [max(0,K+F+81.25 M/280) + ρ H]/u*.

[Tail.lean](Tail.lean) proves Q_tail+B < 0.0393 c on the full real box. The separate exact-fraction check gives the following tighter intermediate figures, rounded up. These figures describe charge bounds converted to mV above 0.89. After the first ps retain the larger of the two columns.

| Head L count | First ps | Tail equilibrium |
|---:|---:|---:|
| 0 | 39.177 | 36.474 |
| 1 | 36.423 | 35.310 |
| 2 | 36.269 | 36.626 |
| 3 | 37.691 | 37.942 |
| 4 | 39.117 | 39.258 |

The first row has a low at the remote tap. For every split we obtain b₀(t) < 0.89+0.0393 = 0.9293. The proof works at every observation time through D.

## 6. Return, storage and repeated use on paper

### The history available at launch

Close evaluation at E and then switch to the off-state charge decomposition of the base proof. Physical voltage and charge stay continuous. For a rise and a drop separately, use the comparison in §4 with signed voltage ±(bᵢ−1), widths (0.10058, 0.00058) and rates (−0.028, 0.022). Absolute cell current per tap is at most

    32(0.000402) + 4(0.0022121) = 0.0217124 mA.

At a head error of 0.0015 the undelayed precharge restores at least 0.060 mA. With the 0.010 noise rate, the allowance still works 5 µV inside that threshold because 40(0.000005) = 0.0002. The comparison gives w > 0 and max(e₀,w+e₁) < 0.002185. Fixed head references of 0.297 for drop and 0.055 for rise cover the entry values. The errors stay below 0.299185 for drop and 0.057185 for rise throughout return.

For elapsed time a in precharge use

    v = 0.297 exp(−0.16 a)
    T₀ = 0.0015+v
    T₁ = 0.0015+w+(1+18R)v.

Adding 18Rv to the offset allows D₀ to decrease by 18v and D₁ to increase by 18v, with the same singleton margins and sum. The head supplies at least 40v extra. Motion of the two references costs at most 82.6(0.16)v and 82.6(0.16)(1+18R)v, below 22v and 18v respectively. Only extended comparison curves are used outside the chart.

At a ≥ 40, v < 0.000493483. Substituting in the two separate errors gives

    0.0015 + max(v+e₀, w+(1+18R)v+e₁) < 0.004179.

At a ≥ 39, v < 0.000579108. Even 0.0015+0.002185+1.36v is below 0.0045. The last ps before another release therefore supplies the history needed in §4. The fraction check uses reciprocals of positive exponential sums through degree 24 and evaluates the affine error bounds at the four endpoints of (1/c,R).

### Storage and continuation

All device intervals apply on the original closed line chart [0.70,1.10] on both lines. The base 32 storage faces and 17 levels are unchanged. For signed charge vector z and each direction pₛ keep

    pₛ·z < K(pₛ) + |pₛ,H| A_H + |pₛ,L| A_L.

A selected cell uses the outer level and a ready cell uses level 16. After deselection contract one level per ps. On a transition from k to h, the audited upper drift at contact is the supremum of pₛ·F plus 0.005 times its one-norm plus Kₖ(pₛ)−Kₕ(pₛ), strictly negative. The line clamp never enters that local check. The inherited result bounds storage error by 0.320000001 V and gives readiness after 16 ps.

Apply the argument to a common first exit of both lines, the storage faces and the device chart. The base charge Jacobian has positive strict diagonal-dominance slack. Summing the appropriate drain rows at each tap and adding its shunt preserves this property. The resistor and the delayed source change only currents. The base segment estimate gives a Lipschitz inverse in charge at fixed controls, with a continuous local inverse as controls vary.

For τ > 0 advance by intervals of length at most τ during evaluation. On each, the delayed voltage is already known and continuous. For τ = 0 the clamp is a continuous state function. Thus the base local existence argument for the current inclusion still applies, with its nonempty compact convex values, upper semicontinuity in state, measurability in time and integrable local bound. Split at phase changes. The precharge conductance is bounded and measurable, and the resistor current is bounded on the chart for each fixed positive R.

At a proposed finite end, integrable current bounds give charge limits, and the inverse and continuous controls give voltage limits. History continues there. The strict comparisons exclude a first exit, so every solution can continue without a uniqueness assumption. Start with the specified initial rectangle. Use the proved ready condition and near-rail history for later launches. Induction applies to every finite prefix and cycles cannot accumulate in finite time. This gives the paper guarantee for arbitrary sequences.

## 7. Formal boundary and replay

The main result is `Delay.Path.certificate` in [Certificate.lean](Certificate.lean). The formal model takes the charge equations in primitive form, continuous paths and auxiliary inverse identities, matched secant bounds, entry and history bounds, noise primitives, and named cell, storage-face and residual intervals. Within these assumptions Lean proves the gap, widths, compensated rates, all fields required by the lower-guard theorem, both evaluation guards and both readouts. It also discharges the first-ps arithmetic premise of the intermediate theorem `someLow`. No first-ps table, gap or charge-rate conclusion needs to be supplied by the circuit designer.

The translation from transistor equations and sliding input budgets into those assumptions is on paper and depends on the base interval evidence. Lean does not reconstruct the device run, prove the storage atlas, build the inverse, establish existence, verify precharge or perform cycle induction. The Python program repeats scalar checks, including return and the alternative no-crossing argument. Its exact-fraction values are independent of the integer grid proof. See [the replay instructions](README.md#scope-and-checks).

The selected target of 1 ps gives a sufficient pure delay in this model. Nothing here establishes maximum delay, RC bandwidth, jitter tolerance, extracted-wire accuracy, sensing load, process yield or silicon operation.
