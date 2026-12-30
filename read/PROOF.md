# A certificate for repeated reads on two shared lines

**Statement.** Under all of §1, for every solution and every choice of rows, every bit is preserved and the oriented signal is at least **50.322 mV on [29,40] ps** and **69.205 mV on [35,40] ps** of each read. A particular allowed case stays below 49.990 mV through 22 ps. The conditions include fixed 90–110 fF loads, a continuous 0.98–1 V plateau on [10,40] ps, all sliding budgets and continuous precharge for at least 40 ps between reads.

An AI wrote this proof and the accompanying software. No human has reviewed them. Unless labelled otherwise use V, mA, ps, fC, fF and mS. In these units mA times ps is fC. [Contract](contract.def) · [Interval replay](evidence/coverage.txt) · [Rational comparisons](evidence/timing.txt)

## 1. Circuit, controls and quantifiers

* There are N=64 identical-topology cells. Each stores either value. Label the initially high node of each cell H and the low one L. Each cell independently connects its H and L access drains in either order to the **same two electrical nodes**. Relabel the lines for each read. The line attached to the selected H is bH and the other is bL.
* Ground and supply are ideal 0 and 1 V. For each side the n pull-down and p pull-up have drains at the storage node, sources and bodies at their respective ideal 0 and 1 V rails, and gates driven from the other node. Each n access device has source at the storage node, drain on its line, gate driven by its row WL and body at ground. Every gate has its own series offset. All 6N offsets are independent constants in [−30,30] mV. Charge and current both see them.
* All devices are 1 µm wide, 45 nm drawn length at 27 °C, with drain/source areas 1.0/1.1 × 10⁻¹³ m² and perimeters 1.3/1.2 µm. Each storage node has an additional 0.2 fF to ground. Use the scalar law specified below with the pinned PTM 45 nm HP input. Use continuous quasi-static charges and per-device closed convex hull of terminal current limits, including its 10⁻¹² V storage-voltage allowance for currents. A device's drain and source currents use a **joint** selection. No extra allowance on bit-line or WL voltages.
* Each line has its own fixed external shunt C in [Cmin,Cmax]=[90,110] fF **in addition to** every access drain's nonlinear charge. All line segments on one side are equipotential. No other circuitry connects except the described precharge and currents. The observer draws no current. Supply, substrate and control drivers are ideal. There is no wire resistance, inter-line capacitance, explicit sense amplifier, write, unmodelled switching kick, supply movement, temperature change, aging or process variation beyond the given box. Any additional disturbance must fit the injection model.
* At the very first release, each storage voltage is within 0.25 mV of its rail and each line within 3 mV of 1 V. All WLs are zero. This is an initial condition. No assumption of DC or of a previous write is required. For each offset choice the storage rectangle also contains a DC state when the lines are clamped at 1 V and injections vanish. The checker verifies inward current on all four faces. Apply the compact convex fixed-point theorem to the product of the rectangle and a large current box with the map `(x,f) ↦ {clip(x+f)} × F(x)`. The strict face signs force zero current. The floating column need not start at equilibrium.
* Every one of the 2N storage nodes and each of the two lines may receive a separate locally integrable signed current. The integral of its **absolute value** in every sliding 10 ps window is at most 0.05 fC per storage node and 0.10 fC per line. Extend by zero before the initial time. No resets at edges or cap on peak amplitude. Ideal impulses are excluded. Arbitrary timing and correlation are allowed.
* Pick any row at each release. During evaluation the lines float except for their connected cells, shunts and injections. All other WLs stay zero. In local ps the selected WL is continuous in [0,1] V, starts at zero, belongs to [0.98,1] V throughout [10,D] with D=40, and returns to zero at E with 40 < E ≤ T=44. Edges may ring within [0,1]. No specified slew or monotonicity is required.
* At E start precharge. All WLs stay at zero. For at least P=40 ps each line receives an additional restoring current `g(t)(1−b)` from the ideal rail, with g bounded measurable and at least G=25 mS. A finite resistor is one implementation of this model. At the next release disconnect these conductances. The switch changes only current, adds no charge and consumes no time. The precharge may continue indefinitely. Assume a sequence of these controls with no overlapping evaluations. Each cycle takes at least 80 ps, so finite accumulation is impossible.

**Quantifiers.** All solutions admit forward continuation. Every storage deviation is strictly below 0.32 V in magnitude at all times. K16 is restored after 16 ps of precharge, and both line errors are at most 2.619 mV from 40 ps until the next release. This restores the conditions for another read of any row. Only the first read needs the initial storage rectangle. The lower signal bounds hold at every time in the stated windows, with arbitrary correlated disturbances. The early upper comparison in §7 fixes the inputs and applies to all solutions for those inputs.

### Scalar device specification

This is a fixed BSIM4-inspired comparison law. Use the expressions in [device.h](src/device.h) and [law.hpp](src/law.hpp) as real scalar formulas with the decimal input values selected by [card.cpp](src/card.cpp). All remaining settings are fixed by the formulas. The following conventions distinguish the scalar functions from the interval implementation.

* Normalize terminal potentials relative to the body, multiplying differences by +1 for n and −1 for p. Apply the physical series gate offset **before** normalization. Evaluate in order drain, gate, source, body. Multiply output charges and currents by the same polarity sign. The factor 10¹⁵ converts C to fC and 10³ converts A to mA. Currents are positive into the device. Add the signed core current to the drain remainder and subtract it from the source remainder. The other two currents are the gate and body remainders.
* Use real exp, log, powers, square roots, π and atan. Use the mathematical values of all written decimal constants. A card parameter inside `dec` means the original card decimal. Read `v` and `c` fields of a jet as the scalar value. Ignore derivative fields, interval widening, `tight`, and any intersection used only to improve a range. The scalar value of `un` is its second argument. Positive part is max with zero. The ordinary exponential is used wherever its clipped branch is excluded by a guard. The guarded model need only apply on the certified domain.
* Use reversed mode when normalized D < S, forward when D > S. At equality the charges coincide since the partition fractions agree at zero drain difference. Take limiting currents as described below. Use the quadratic junction expression at nonpositive voltage, the power expression above zero. The two CV drive forms, two overlap forms and two expressions for `diff` are algebraically equivalent on their guarded branches. In particular `diff = d−ds`.
* For `clipExp(x)` use exp(x) on [−34,34], tiny below and large above, with tiny=1.713908431×10⁻¹⁵ and large=5.834617425×10¹⁴. For `soft(y,n)` return y if y/(thermal n)>34, otherwise n thermal log(1+clipExp(y/(thermal n))). In the channel multiplier use `log(1+large/va)/large` when diff≤10⁻¹⁰ and `log(1+clm diff/va)/clm` otherwise. Thus `main+fix` is base times one plus this chosen factor. For `tail(arg,floor)` use floor for diff < arg/34 and exp(−arg/diff) otherwise. The substrate and channel corrections use their own floors. GIDL and GISL vanish for nonpositive field or junction, otherwise their field factor is 3.720075976×10⁻⁴⁴ below bgidl/100 and exp(−bgidl/field) above.
* For gate tunnelling let x=ds. In forward mode the drain and source numerators before adding 0.0001 are respectively `1−(1+x)exp(−x)` and `exp(−x)−1+x`. Exchange them in reverse mode. Divide each adjusted numerator by x²+0.0002 and multiply by ig. Their sum is igsum. The interval intersections follow by integrating the kernels t exp(−t) and (x−t)exp(−t) from 0 to x, each between exp(−x)x²/2 and x²/2 in integral.
* At a current switch include both limiting branches. For each device take the closed convex hull of joint four-current limits for allowed storage observation errors up to 10⁻¹² V, including storage-driven gates. Use the actual voltages for charge. There is no separate choice of channel sign or of source versus drain current. Polarity, terminal exchange, clip choices and the pinned constants are part of the law. No simulator equivalence is used.

## 2. State and coverage

Take the charge on a node to be the sum of the corresponding terminal charges and its shunt charge. Its derivative is minus the sum of conductive currents into the devices plus external injections and any precharge. Keep displacement charge inside this derivative, including the WL edge. For a cell use `x=(1−H,L)` and signed charge `z=(−ΔQ_H,ΔQ_L)`. The inverter and shunt references are at x=0 with actual offsets. The access source reference is at x=0, b=1 and **zero effective gate**. This fixed reference may differ from the initial charge. Thus `z' = F + u`, F the signed intrinsic flow and u the signed storage injection. The high component of each is reversed from physical flow. Use physical charge and current signs on both lines.

[column.cpp](src/column.cpp) uses [the interval cell evaluator](src/enclose.hpp) for inverter pairs and the shunt with an empty access contribution. `Core` integrates the two rows of the interval Jacobian from zero in each order of coordinates and intersects the results. For a partial tile the hull of zero and the full interval increment covers every partial increment. This preserves the same inverter offsets in the reference subtraction. The two 5 mV grids form 11,448 closed storage tiles with shared binary64 endpoints.

`accessBox` encloses both terminals on both source/drain orderings with automatic subdivision. Argument intervals cover storage voltages with 2 × 10⁻¹² V padding. For idle rows use WL=0 and each b in [0.70,1.02]. For the selected row assume bH in [0.92,1.02], bL in [0.70,1.02]. Sections 5 and 6 discharge these assumptions. Effective gates range from −30 to 1030 mV in read, −30 to 30 mV at idle. Bins more than 60 mV apart cannot share a WL and are dropped. Both gates have a covering bin in [950,1030] during the plateau, including its endpoints. This gives 1,625,616 selected tile and gate pairs. The line voltages range continuously over the indicated rectangles in this calculation.

**Inversion.** Over the whole voltage rectangle every storage charge row has positive diagonal dominance after including cross-storage and access-to-line slopes. For each access drain the lower bound on its diagonal slope exceeds the magnitude of its slope in source voltage. Thus each line row is also strictly diagonally dominant after summation and addition of C. The smallest printed storage and selected drain slacks are about 2.392 and 0.423 fF. These comparisons cover even the tiles later discarded. For fixed controls and offsets integrate along the segment between two voltage vectors, using the component of largest absolute difference. The corresponding charge difference has magnitude at least the uniform slack times that distance. The charge map is injective with Lipschitz inverse on its image. The sign changes of both the high coordinate and its charge preserve the diagonal.

The charge law is continuous and piecewise smooth with matching values at exchange. The local inverse on interiors is continuous also in continuous controls, by invariance of domain applied with controls as parameters, or by the uniform boundary separation above. For example the image of an interior voltage ball contains a charge ball of radius at least its radius times the slack, by openness and the boundary bound. Nearby controls preserve a smaller such ball. In charge coordinates the intrinsic right side is locally bounded, upper semicontinuous with nonempty compact convex values under the stipulated current convention. The explicit inputs are measurable with locally integrable bounds. The local existence theorem for differential inclusions measurable in time and upper semicontinuous in state applies. No uniqueness or differentiated WL is needed. On bounded time intervals inside the checked domain, absolutely continuous charge has a limit at a finite endpoint by the integrable derivative bound, and voltage follows continuously. Exclusion of every domain boundary below permits continuation, including across changes of precharge status.

## 3. Storage and recovery

For one storage input let r = 0.05/10 mA. Keep its excess absolute charge

    A(t) = max over 0 ≤ s ≤ t of ∫ from s to t (|u(v)| − r) dv.

Subtract the running minimum of the primitive to get this formula. The running minimum of an absolutely continuous function is absolutely continuous (its variation on each interval is bounded by that of the function). Hence A is absolutely continuous, nonnegative and `A' ≥ |u| − r` almost everywhere. Full 10 ps windows contribute at most zero and the remainder at most 0.05 fC. Therefore A ≤ 0.05, even after many cycles.

For each of the 32 directions p in [levels.csv](evidence/levels.csv), maintain

    W_p = p·z − K_p(t) − |p_H| A_H − |p_L| A_L < 0.

The levels in that file are binary64 witnesses printed with round-trip precision. Use column K0 while selected, then linear interpolation from Kj to K(j+1) in each of the first 16 one-ps slices of precharge, then K16. Use K16 continuously for all the other rows. K0 ≥ ... ≥ K16 componentwise. At selection increasing the level is safe, and **the histories never reset**. At the initial release the interval check gives |z_H| < 0.010 and |z_L| < 0.015 fC and checks every inequality with K16.

For each slice including a constant one let k be the starting levels and h the ending levels. `Atlas::kept` removes a tile only if for some p its lower p·z exceeds `k_p + 0.05 ‖p‖₁`. For every remaining tile `audit` excludes the grid border. Wherever the upper p·z reaches h_p it verifies

    sup p·F + r ‖p‖₁ + (k_p − h_p)/(1 ps) < 0.

At a first contact all tiles visited arbitrarily close from the left are kept and, by closedness, satisfy the contact test for that p. Their finite number gives a uniform strictly negative bound on W'_p almost everywhere just before contact, a contradiction. The replay requires at least 0.000048 mA of residual margin. Every direction has unit 1-norm, so the upper flow plus level cost is at most −5048 nA against a history rate of 5000 nA. Ties cause no difficulty. At a phase boundary use the left phase first. The kept tiles also give the voltage excursions used below. A first exit of a line cannot bypass the argument because all comparisons include the closed line rectangle.

## 4. Local facts exported to the lines

These deliberately rounded inequalities are checked by `contracts`. Write I for conductive drain current drawn **from** a line, Q for the access drain charge, and s for the access source voltage. An idle cell is called ready once it satisfies K16. A recovering cell is the just-read row while WL=0.

| quantity | ready | recovering |
|---|---:|---:|
| absolute source excursion from its stored rail (V) | ≤ 0.06 | ≤ 0.25 |
| I (mA) | [0,0.00031], at H ≤ 0.000001 | [0,0.002] |
| ∂Q/∂b (fF) | [0.80,0.87] | [0.80,0.87] |
| magnitude of ∂Q/∂s (fF) | ≤ 0.00003 | ≤ 0.0003 |

The idle slopes cover the full hull of the actual kept source intervals, including the rail, for the entire line range. The rounded excursion limits in the table are used for lengths of segments only. At release Q is in [0.880,0.902] fC for the cell to be selected. Signed z_L is in [−0.20,0.20] fC ready, [−0.38,1.18] fC selected.

| selected quantity | whole evaluation | WL ≥ 0.98 |
|---|---:|---:|
| I_H (mA) | [−0.000001,0.000001] | same |
| I_L (mA) | [0,1.32] | same |
| Q_H (fC) | [0.50,0.92] | [0.50,0.64] |
| Q_L (fC) | [0.20,0.92] | same |
| I_L − F_L/2 (mA) | ≤ 0.84 | [0.52,0.84] |

The last row is the key to timing. Let J be the selected low access transistor's source current **into** the device and f the low inverter contribution. Then F_L = f − J. The interval law carries the channel term with opposite signs at the two terminals. Cancel it in I_L + J before enclosing

    I_L − F_L/2 = (I_L + (I_L + J) − f)/2.

This remains true through convexification. On any subinterval [a,b],

    ∫ I_L = ∫(I_L − F_L/2) + (z_L(b) − z_L(a) − ∫u_L)/2.

A transiently weak discharge with strong restoring flow spends stored charge. The endpoint correction pays for that once over an entire plateau.

## 5. Evaluation and sensing

For n=N−1 other rows let d=b(0)−b(t). Each unselected access drain contributes a charge change `−c d + ε` by integrating first in line voltage, then in source voltage. Here c ∈ [0.80,0.87] and |ε| ≤ 0.00003 × 0.12. Only during this calculation is the other terminal fixed. In actual operation the nodes interact. Integrating the entire line equation gives

    (C + Σ c) d = ∫(I_selected + Σ I_idle) − ∫u_line + ΔQ_selected + Σ ε.

This sign of ΔQ matters. For example WL feedthrough can raise both lines. For any L ps define `w(L)=ceil(L/10)`. The window constraint bounds the absolute injected charge by 0.10 w(L) on a line or 0.05 w(L) on a storage node. Set

    c− = Cmin + 0.80 n          c+ = Cmax + 0.87 n
    l = 0.00031 n               a = 0.000001
    e = 0.00003 × 0.12 n        J = 0.10 w(T) + e
    R = 0.003.

Until the end of evaluation use the following upper bounds, relative to 1 V, for the two downward excursions and either upward excursion.

    Hdown = R + ((a+l)T + 0.06 + J) / c−
    Ldown = R + ((0.84+l)T + (1.38 + 0.05 w(T))/2 + 0.06 + J) / c−
    up    = R + (0.72 + aT + J) / c−

Here 1.38 is the largest increase from a ready low charge to a selected one. The charge change of the selected drain is enclosed in [−0.72,0.06], using the looser release range [0.86,0.92] and evaluation range [0.20,0.92]. The low current is nonnegative. The test requires Hdown < 0.08, Ldown < 0.30, up < 0.02. Thus neither line can be first to leave the assumed rectangle. This proves the storage result throughout evaluation as well.

### A 34 ps test using only the general bounds

On [10,t] integrate the compensated lower bound of §4. The L drain draws nonnegative current even before 10. Subtract half the 1.56 fC selected charge span and half the injection bound. On H the plateau drain charge has fallen by at least 0.22 fC. To cover every t in [S,D] use the minimum plateau duration S−10 but pay for leakage and noise only to **D**. Put J_D=0.10 w(D)+e.

    U = 0.52 (S−10) − (1.56 + 0.05 w(D−10))/2 − 0.72 − J_D
    V = (a+l) D − 0.22 + J_D
    bH(t) − bL(t) ≥ U/c+ − V/c− − 2 R.

Both numerators are positive at the tested endpoints, so these denominator choices are conservative even for unequal loads. At D=40 the four line windows and three plateau storage windows give **50.890634 mV from 34 ps** and **54.045782 mV from 35 ps**, rounded down. Substituting 44 in the costs gives 52.018643 mV at 35 ps. Flight and recovery still use 44.

### Tighter windows with a backward comparison

Fix any t in [29,40]. If the differential exceeds 70 mV the desired bounds hold. Otherwise bL(t) ≥ 1−Hdown−0.070. Every L-line drain draws nonnegative current. Applying the unrestricted line identity on [s,t], a rise can cost at most the full 0.72 fC drain-charge span, four line windows and idle coupling. Thus for every s in [0,t],

    bL(s) ≥ 1 − Hdown − 0.070 − (0.72 + 0.4 + e)/140.4
          ≥ 0.908910131 V > 0.900 V.

Only now restrict bL. The interval replay intersects a second L port enclosure for bL≥0.900 with the original one, retains the same reference, recomputes the possible charge tiles and checks the following on a copy. There are 333,477 retained records including 36,395 plateau records. Use z=z_L, F=F_L, I=I_L on the selected row.

| Domain | Bound |
|---|---|
| Any WL with z≥0.481 | I−0.52F ≥ 0 |
| Plateau | I−0.52F ≥ 0.569, Q_L ≥ 0.406 and Q_H ≤ 0.632 |
| Plateau with z≤0 | F ≥ 0.041 |
| Every ready idle L, unrestricted lines | I−0.0007F ≤ 0.000147 |

The general compensation identity is I−αF=(1−α)I+α((I+J)−f) with J the device source current as in §4. The ready idle slope check also tightens ∂Q/∂b to [0.806,0.863] fF on the full idle hull. No tightened selected-line test enters §3 or the flight bounds.

**The endpoint costs at most 0.05 fC below zero.** For z(t)<0, if z stays negative from 10 onward, then z(t) ≥ −0.38+19×0.041−0.15 > 0, impossible. Otherwise take the last zero in [10,t]. The remaining negative interval costs at most 0.05 fC if it lasts at most 10 ps. If longer it gains at least 10×0.041−0.15 > 0. Here 0.15 pays for the entire 30 ps plateau. Hence z(t)≥−0.05, including for arbitrarily sharp admissible currents.

**Integrate from a controlled starting charge.** If z(10)≤0.481 start at 10. Otherwise take the last crossing of 0.481 before 10, which exists by continuity since z(0)≤0.20. The compensated current is nonnegative thereafter up to 10, and earlier uncompensated current is nonnegative. With w any sufficient window count through t, restoring the endpoint term costs at most 0.52(0.481+0.05+0.05w) fC.

**Sum the other rows.** The ready charge span is 0.4 fC. Each idle L drain on the high line therefore draws at most 0.000147t+0.0007(0.4+0.05w) fC. A ready H meets that bound directly. The selected drain terms are 0.406−0.902=−0.496 and 0.632−0.880=−0.248. Write J_w=0.10w+e.

    L(t,w) = 0.569(t−10) − 0.52(0.481+0.05+0.05w) − 0.496 − J_w
    H(t,w) = 0.000001t + 63[0.000147t + 0.0007(0.4+0.05w)] − 0.248 + J_w
    bH−bL ≥ L(t,w)/164.369 − H(t,w)/140.778 − 0.006.

The denominators are 110+63×0.863 and 90+63×0.806 fF. Both numerators start positive and increase. Their quotient difference has positive slope for fixed w. Cap the resulting lower bound at 70 mV because of the initial split. These are independent endpoint checks in [timing.py](src/timing.py) and [Numbers.lean](lean/Numbers.lean).

| Window in ps | Evaluate at | w | Certified floor in mV |
|---|---:|---:|---:|
| [29,30] | 29 | 3 | 50.322946 |
| (30,40] | 30 | 4 | 52.226308 |
| [35,40] | 35 | 4 | 69.205967 |

The first two rows together prove 50.322 mV throughout [29,40] ps, including immediately after the budget count changes. The last proves 69.205 mV on the later window. Neither proof assumes the actual signal is increasing.

## 6. Closing the next release

Measure time anew from E. On a line put x=1−b. Define the deficit Y as total charge at b=1 and all attached sources at their stored rails, minus current total line charge, using the same offsets and WL=0. The slope bounds for the recovering cell and the other n ready cells imply

    Y = Ceff x + ε,    C + 0.80 N ≤ Ceff ≤ C + 0.87 N,
    |ε| ≤ A = n × 0.00003 × 0.06 + 0.0003 × 0.25.
    Y' = Σ I − u_line − g x.

No derivative of Ceff is taken. Put `λ=G/(Cmax+0.87 N)`. Consider Z=Y for the downward excursion with M=l+0.002, or Z=−Y for the upward one with M=0. When Z ≥ A, the same signed voltage error is at least (Z−A)/(Cmax+0.87 N), hence

    Z' ≤ M + |u_line| − λ (Z−A).

Apply the scalar integrating factor to the positive part of Z−A−M/λ. Bound the convolution of the input by summing the nearest-end exponential over successive 10 ps windows. With W=0.10/(1−exp(−10λ)), the signed voltage excursion at precharge time t is bounded above by

    ρ X exp(−λt) + (2A + M/λ + W)/(Cmin + 0.80 N),
    ρ = (Cmin + 0.87 N)/(Cmin + 0.80 N).

Use X=max(Hdown,Ldown) for the downward case and X=up for the upward case. Indeed the initial positive part is at most (C+0.87 N)X, and the ratio for this **same** external C is largest at Cmin. The two terms A pay for the conversion between charge and voltage at either end. The right side is decreasing. At t=0 require less than 0.30 down and 0.02 up. This closes the idle line box by first exit during recovery and all subsequent idle time. At P require both below R. By then the recovering cell has reached K16. The conditions at the next release follow for any choice of row. No node or line has been assigned a fresh voltage or noise budget between cycles.

## 7. An allowed miss through 22 ps

Use both external loads 110 fF, first release bH=0.997 and bL=1.003, every other row opposite, storage at rails. Draw 10 µA from bH and inject 10 µA into bL. Inject +5 µA at selected L, zero at all other storage nodes. The constant currents meet the sliding budgets even if continued. In order NH, PH, AH, NL, PL, AL (pull-down, pull-up, access on each side), take selected offsets (+30,+30,−30,−30,−30,−30) mV and all others zero. Hold WL at zero through 9.99 ps, rise linearly to 0.98 at 10, hold through 40, fall linearly to zero at 44, then precharge at 25 mS. The 10 fs rise is deliberately extreme. The existence and continuation argument above applies.

Until 9.99 the selected cell also satisfies K16 because WL remains zero. Its L drain draws at most 0.00031 mA then and at most 1.32 mA during the rise. Put B=0.00031×9.99+1.32×0.01. Every other row connects H to bL and draws at most a there. For the rise of bH, ignore nonnegative idle drain currents. Through 10 ps drop the helpful line biases and use the full upper charges 0.92−0.880 and 0.902−0.50. Thus

    bH−bL ≤ −0.006 + (B + 64 a × 10 + 2e + 0.040 + 0.402)/160.4 < 0.

On the plateau both effective access gates equal 0.950. The `slowCorner` test uses the closed bins starting at 950 mV to filter possible storage states, then specializes both access ports to that gate and the inverter flows to the exact offsets. Across 2,281 records it checks I−0.47F ≤ 0.7158, Q_H ≥ 0.536 and Q_L ≤ 0.622. On [10,t] restore the 0.47 endpoint term with span 1.56 and the known positive L injection. The drain terms are 0.622−0.880 and 0.902−0.536. For 10≤t≤22 the numerators for the drop of bL and rise of bH are bounded by

    L = B + 0.7158(t−10) + 0.47[1.56−0.005(t−10)]
        + 63 a t + e − 0.01t − 0.258
    H = 0.366 + a t + e − 0.01t.

Both affine upper bounds are positive at 10 and 22. Their sum increases. Thus for all these t the signal in mV is at most

    1000(L+H)/160.4 − 6 ≤ 16036717/320800 < 49.990.

The fixed inputs give a counterexample to a universal 50 mV requirement through 22 ps. All bits still survive. No failure of an actual receiver follows.

## 8. What to trust

### Replaying the finite obligations

The fixed [contract](contract.def) contains unit-labelled decimal rows. C++ includes it to construct both the constants and their spelling, compares the spelling byte for byte to the runtime input and writes a receipt only after the interval tests. Python requires an identical receipt, parses the contract as fractions and generates an exact rational Lean module from it. The [manifest](manifest.json) binds the input card by SHA-256, its consumed values by the card reader digest, the law and checker sources, compiler flags, grid code, witness and expected coverage log. Replay also compares the actual coverage, rational results, axiom reports and rejection diagnostics to the committed files. The manifest detects accidental mismatches. It provides no authentication against a party who can replace the whole package.

The floating-point assumptions are correctly rounded binary64 arithmetic and square root, round-to-nearest, gradual underflow, accurate decimal translation, no excess precision, no reassociation and no contraction. The build uses C++17 with `-O2 -fno-fast-math -ffp-contract=off`. [interval.h](src/interval.h) checks rounding and subnormals before device construction, steps endpoints outward and encloses exp and log by series. Inward tests on nonzero decimal limits step one representable neighbor toward the interior. Zero endpoints may be exact. The card decimal conversions, ln 2 enclosure and series tails have extra rational checks in [run.py](src/run.py). For x≥0 the recovery calculation uses the upper bound on exp(−x) given by the reciprocal of the positive Taylor sum through degree 24. Python and Lean both evaluate that rational polynomial. The exponential comparison theorem remains analytic.

### What Lean checks

The runner translates the checked decimals into `Inputs.lean` with exact rationals (`Std.Internal.Rat` restricted to nonzero denominators in [Rational.lean](lean/Rational.lean), because the laws assumed in `Scale` fail on 0/0). [Numbers.lean](lean/Numbers.lean) defines the inequalities in `Arithmetic` and proves them by kernel reduction with `decide`. In particular it checks the 35 ps comparison with 44 ps accounting, the 34 and 35 ps comparisons with 40 ps accounting, prefix, endpoint and positive-slope tests, three strobe evaluations, the early example, full flight and recovery including the fixed-load ratio. The two timing implementations share inputs and use their own expressions. The runner also generates `Agreement.lean`. Its theorem checks exact equality of all 15 Python fractions with the corresponding Lean expressions, including the two very large recovery denominators. The next-release maximum is the downward term, as verified by the exact equality and Python's maximum.

* [History.lean](lean/History.lean) treats time as an abstract ordered axis, intended to be the real line. Normalize each integrated absolute charge by its own B/10 rate, giving q in equivalent ps. The running minimum m of q(t)−t is specified by attainment and minimality. The proof derives window partition, the history cap, monotonicity of m and an edge result for all 130 channels. If a 10 ps budget is exhausted by an edge, no more can be spent in the remainder. In §3 units A=(B/10)(q−t−m).
* [Signal.lean](lean/Signal.lean) uses order and translation laws for the same axis and exact rational comparisons. It derives the backward restriction, the endpoint bound from the three last-zero alternatives and the signed strobe inequalities from integrated per-line comparisons. In particular the common elapsed time contributes a larger term on L than on H. It splits the 29 ps window at 30 and separately checks the later and coarser bounds. The upper-bound theorem is conditional on the corner comparisons. The `Sample` fields supply the local voltages. Their difference is the reported signal, but identifying them with the lines used for the separate `Trace` error bounds is part of the reduction.
* [Recovery.lean](lean/Recovery.lean) assumes the one-window estimate on the exponentially weighted line injections. For their maximum U, a final 10 ps step satisfies U(t) ≤ 0.10+atten U(t−10) with atten the rational upper bound for exp(−10λ). A shorter initial interval costs at most 0.10. Induction and the checked identity pulse=0.10+atten pulse give U≤pulse for arbitrary lengths. The proof applies the transient decay comparisons to obtain both voltage envelopes.
* [Cycles.lean](lean/Cycles.lean) excludes first faults from the contact and line alternatives. The contact test uses arbitrary common rational denominators in nA. It transfers K16 to K0 on selection and K0 to the moving levels at deselection. It proves safety, return of every row by 16 ps, restoration of both lines by 40 ps and arbitrary reselection. `repeated` takes the numerical obligations explicitly. `certificate` supplies their proofs, for every finite length including zero. `forever` covers every time in an unbounded schedule. The choice function is unrestricted. The [axiom report](evidence/lean.txt) is checked on every run. A finite prefix still uses a total `Schedule`. The abstract stop can equal 40 ps. The continuous word line in §1 must return to zero later than 40 ps. An indefinite final idle is covered by applying the comparisons on arbitrarily long finite idle prefixes.

### Outside Lean

This is a conditional theorem. The abstract axis and scalar operations, trajectory predicates and local hypotheses must have their indicated real-circuit interpretation. That the real line satisfies `Axis` and `Scale` is argued, not proved in Lean. No Lean program constructs those objects from transistors or proves the C++ tests correct. The following steps remain part of the paper and numerical argument.

* Scalar-law transcription, branch limits, arithmetic enclosures, coverage, tile membership, signed derivative and port tests, witness comparisons and the mapping from devices to the contract.
* Continuous analysis of charge inversion, local existence and continuation, the clamped equilibrium, running-minimum regularity, and the first-exit reduction from closed tiles and absolutely continuous paths to `Segment.first`. The bound on possible touch tiles is `Segment.audit`. Excluding storage-grid exits and reading out the voltage limits are local enclosure hypotheses. The meanings of K levels, interpolation, initial membership and the change of phase are external.
* The integrated line identities and their bounds on closed prefixes, charge compensation and last-crossing argument, last-zero alternatives, precharge differential inequality, integrating factor, one-window recurrence, same-capacitance comparison and the realization of the early example. These supply `Local`, `Recovery`, `Sample` and `Corner`. Existence for the comparison law is a paper argument. Uniqueness is unnecessary.
* Correct execution of the compiler, hardware, Python runner and Lean kernel. A replay is a recomputation with shared device code. It cannot catch every transcription error. The optional simulator has a different law and supplies no proof premise.
