# Proof for the second card

AI systems wrote and reviewed this work. No human has reviewed it. Units are V, mA, ps, fC, fF, mS. One mA for one ps carries one fC.

This extends the [hold](../PROOF.md) and [four-row](../capacity/PROOF.md) proofs in this repository. Section references to the parent below refer to the four-row proof unless marked otherwise. Sections 1 and 2 state the claim and the changes. Section 4 bounds leakage by tracking stored charge. Section 5 uses that estimate to prove recovery.

## 1. Statement

**Law.** Use [law.hpp](../capacity/src/law.hpp) and [device.h](../capacity/src/device.h) as real expressions with the PTM 32 nm HP bulk card and 32 nm drawn length. [derive.py](src/derive.py) gives the SHA-256 and source edits. Widths (1 µm), junction areas and perimeters, the 0.2 fF storage shunt and 27 °C are those of the parent proofs. As in the parent proofs, use continuous terminal charges at the actual voltages. For currents take the closed convex hull of joint terminal limits for each device, with the same allowance of 10⁻¹² V on observed storage voltages. Offsets apply to charge and current. Disturbances are locally integrable signed currents, zero before the start. Budgets count the integral of the magnitude and exclude ideal impulses.

**Supply.** 0.9 V, the nominal value named in the card. Write b* = b + 0.1 V for a line voltage b. The identity 1 − b* = 0.9 − b lets the read proof reuse the parent's thresholds. Only b* denotes a shifted voltage. All other voltages are physical model voltages.

**Hold.** Word line at zero, bit lines in [0, 0.9] V and continuous except for finitely many jumps per bounded interval, six fixed gate offsets anywhere in ±30 mV, start within 0.25 mV of the rails. If each storage node receives at most **1.029 fC** of absolute charge in every sliding 10 ps, then both nodes stay strictly on their own side of 0.45 V for all time.

**Read.** 64 cells on two equipotential lines with fixed external capacitances of 90–110 fF each, plus the drain charges. All 384 offsets are fixed in ±30 mV. At first release, start storage within 0.25 mV of the intended rails and both lines within 3 mV of 0.9 V. Observation draws no current. In each sliding 10 ps, allow absolute disturbance up to 0.10 fC on each line and 0.05 fC on each storage node, across all phases.

1. Measure time from each release. Choose any one to four distinct rows. Unselected word lines stay at zero. Selected word lines move continuously in [0, 0.9] V, start at zero, stay in [0.88, 0.9] V from 10 ps to D ≥ 50 ps, and are back at zero at E with D < E ≤ D + 4 ps. D has no upper limit.
2. During evaluation up to E each line gets a current p with no added charge state, bounded, measurable in time and continuous in b. It obeys p ≤ M everywhere, p = M at b* ≤ 0.85, p ≥ 0.04 at b* ≤ 0.99, p ≤ 0.06 at b* ≥ 0.89 and p ≤ −0.04 at b* ≥ 1.01.
3. At E switch to precharge current g(t)(0.9 − b) with bounded measurable g ≥ 40 mS. Keep all word lines at zero and maintain precharge for at least 24 ps until the next release. Switching changes current only.

Take M = 3.300 mA (the parent design) or M = 3.104 mA. The following bounds hold throughout any sequence of permitted operations.

* Storage voltages deviate from their intended rails by less than 0.35 V (the exported upper bound is 0.305000001 V).
* Both lines stay in 0.70 < b* < 1.10 (0.60–1.00 V), and in 0.71 < b* < 1.09 throughout [0, E].
* Throughout [50, D] a line with only selected highs has b* > 0.97 (0.87 V) and a line with any selected low has b* < 0.93 (0.83 V).
* 24 ps after E both lines are within 3 mV of 0.9 V and stay there until the next release.

**Failure.** Select five equal bits at M = 3.104 mA with D ≥ 745 ps, or six equal bits at M = 3.300 mA with D ≥ 151 ps. Use the loads, full drive, offsets and disturbances of §6. No current p ≤ M can keep both lines in the closed guard through D. The exclusion applies to every policy delivering locally integrable currents with a continuing solution and the same charge stores, even if it knows the data and future inputs. It requires only the upper cap on source current. It says nothing about a wrong answer or a lost bit.

## 2. What was kept and what was found anew

| | |
|---|---|
| **Kept, and still sufficient** | Transistor formulas, the interval and derivative arithmetic, the 32 read directions, 16 recovery steps of 1 ps, the 5 mV storage grid, the 192 hold faces with their rates, the disturbance budgets, ±30 mV, 3.300 mA. The final settings recover 50 ps, 24 ps, 40 µA and 40 mS after the changes below |
| **Shifted with the supply** | Rail, line limits, launch and plateau voltages, and the voltages at which charge origins are taken ([derive.py](src/derive.py) lists all edits) |
| **Found anew** | The 17 read levels, the hold levels, all port coefficients and bounds, the hold budget, the cap 3.104 mA, both deadlines |
| **Changed because the old one failed** | Finer access boxes and word-line bins near full drive. A tighter bound on leakage (§4). A new recovery argument (§5) |

The original 1 V comparison failed before this point and its timing were selected. See [how the numbers were chosen](README.md#how-the-numbers-were-chosen).

**Read charge origins.** Inverter and shunt charges are measured from the stored rails with the actual offsets. The access source is measured with its storage node at its rail, the line at 0.9 V and effective gate zero. The parent has 1 V there, so these references move with the supply. Hold retains its separate reference at the stored rails with both bit lines at zero and actual offsets.

**The law's silent assumptions.** The card reader pins 88 named parameters for each polarity. The law also uses one oxide thickness where the card has three names, and one value for several source and drain pairs. [derive.py](src/derive.py) checks the equalities for both polarities, including `toxm = toxe`, `toxref = toxe` and `cgso = cgdo`. The law uses `rdsw` and does not read `rdw` or `rsw`. Other fixed choices are part of this law.

**Rounding.** The port export rounds upper bounds up and lower bounds down in steps of 10⁻⁹ of the named unit. The ready-row rate and width use ceilings. Decimal parameters and the hold budget are widened on both sides. Saved read levels are binary64 witnesses. Displayed need and reserve are rounded up, force and slacks down. The decay factor uses 1/Σ xⁱ/i! up to i = 24, which is above exp(−x).

## 3. Storage and lines

[ports.cpp](../capacity/src/ports.cpp) with the edits checks the levels in [levels.csv](evidence/levels.csv) as in the parent §2. A retained record that could reach a face must pass the strict inward drift test for that face. The phases hand over as follows.

* **Release.** The ready levels K16 lie below K0, so a ready cell also satisfies the selected invariant.
* **Deselection.** At E every selected cell still satisfies K0, whatever its word line did between D and E. From E on the levels fall linearly from K0 to K16, one step per ps.
* **Next release.** 24 ps exceed the 16 ps of the fall, so every cell is ready.
* **Disturbance.** The stored history A(t) = max over s ≤ t of ∫ₛᵗ(|u| − 0.005) is never reset. It stays in [0, 0.05] fC.

Apply the parent §§3–6 with the leakage and recovery changes below. [slacks.txt](evidence/slacks.txt) lists what is left of each for one to six rows. At four rows the margins are about 0.264 fC for the low signal at 50 ps and 0.040 mV for the return at 24 ps. The smallest quiet-line rate margin is about 0.0013 mA at one row.

## 4. Leakage of ready rows

The raw upper bound on current drawn by a ready low node is 1.051096 µA here and 0.401890 µA with the 45 nm card. For 63 idle rows, one selected high and line disturbance, the parent rate test would require more than 63 × 1.051096 + 0.002868 + 10 = 76.221916 µA. A charge potential limits how long high leakage can persist.

For a ready low terminal let z be its signed storage charge, A its history and K the level of the face z ≥ −K − A. With a = 0.0028 and c = 0 put

    P = a (min(z, c) + A + K),        0 ≤ P ≤ w = 0.000476713 fC.

The lower bound is the face, since c ≥ −K. Let F be the restoring storage current. Below c, P′ ≥ a(F − 0.005), because A′ ≥ |u| − 0.005 and z′ = F + u. Above c, P′ ≥ −0.005 a. At equality both current tests apply and the derivative of min(z, c) is zero almost everywhere on that level set. In both cases the drain current I satisfies

    I − P′ ≤ J = 0.0004552 mA.

[idle.cpp](src/idle.cpp) checks both branches on every retained ready record. It uses I + I_source to cancel the channel term in part of I − aF. Below the clip it already includes 0.005 a. A further 0.005 a added to the maximum covers the above-clip branch and is conservative below the clip. A high terminal uses P = 0. Over any interval a ready row therefore takes at most J times the duration plus w. In the quiet-line test this replaces 64 − k raw currents by (64 − k) J and adds (64 − k) w to the end cost.

## 5. Recovery, counted from deselection

The parent proof charges every row its raw current during the whole precharge. That fails here at 24 ps. Rows that were not selected are ready all along. The selected rows, at most four, need the raw bound for just 16 ps.

Take t = 0 at full deselection. By the parent's 10 mV comparison no line leaves the guard during precharge (this uses raw currents). Let Y be the total charge of a line at the supply, with storage at its rails, minus its present charge. Then

    Y = C (0.9 − b) + ε,    C₀ ≤ C ≤ C₁,    |ε| ≤ A₀,
    Y′ = Σ I − u − g (0.9 − b),    g ≥ G = 40.

C₀, C₁ and A₀ take 64 − k ready and k recovering rows. They remain valid later because the levels are nested. Four rows is the worst count for each (checked in Lean).

**Line below the supply.** For each row that was not selected use its P from t = 0. For each selected row use P = 0 until t = 16 and its ready P afterwards. Put X = Y − A₀ − ΣP. At t = 16 the sum can only jump up, so X can only jump down. Where X > 0 we have 0.9 − b ≥ X/C₁. With λ = G/C₁ and R the raw upper bound on recovery current,

    X′ ≤ −λX + |u| + 64 J + 4 (R − J) · 1[t < 16].

This uses R ≥ J, so that (64 − k)J + kR ≤ 64J + 4(R − J).

**Line above the supply.** Use X = −Y − A₀. All idle and recovering currents are drawn from the line, so −ΣI ≤ 0 and the same inequality holds.

At t = 0, X ≤ 0.29 C₁ for either sign, since 0.71 < b* < 1.09 at E. Integrate the positive part. The early excess costs at most 4(R − J) e^(−λ(t−16))/λ for t ≥ 16. The disturbance costs at most 0.10/(1 − e^(−10λ)), one window at a time counted backwards from t. Going back to volts pays A₀ twice and 64 w once. So it suffices that

    0.29 C₁ e^(−λt) + 2A₀ + 64w + 64J/λ + 4(R−J) e^(−λ(t−16))/λ + 0.10/(1 − e^(−10λ)) < 0.003 C₀.

The left side falls with t. At 24 ps it passes with about 0.0056 fC to spare. At 23 ps it fails.

## 6. The two failures

Both loads are 90 fF. All selected cells hold the same bit, so their low nodes share one line. In each selected cell set −30 mV on both inverter gates driving the high node and +30 mV on the other four gates. Selected word lines rise linearly to 0.9 V in 10 ps and stay there through D. Inject 0.005 mA into each selected high node and withdraw 0.005 mA from each selected low node. Withdraw 0.01 mA from the loaded line. All other disturbances may be zero.

Suppose both lines stay in the guard. Then the storage argument applies. The 16 further contraction steps under full drive finish at 26 ps. The parent §7 compares charge over [26, D]. The lower rate Lₖ includes selected draw, idle leakage and the line withdrawal. The reserve Bₖ covers the storage and drain endpoint terms and a full 0.40 V line swing. A source capped at M therefore needs (D − 26)(Lₖ − M) ≤ Bₖ. For five rows L = 3.194210005 mA and B ≤ 64.7955 fC. For six rows L = 3.831050982 mA and B ≤ 66.1657 fC. Both inequalities fail at the stated D.

Five rows at 3.300 mA are not excluded by this comparison, since L₅ is smaller. They are not covered by the positive result either.

## 7. Hold

The parent's [section 7](../PROOF.md#7-first-contact) was corrected on 31 December 2026 at the step where a bit line jumps. This bound relies on that section since its first version. The finite test and the 1.029 fC are unchanged.

[hold.cpp](src/hold.cpp) runs the published checker with the new card, 32 nm drawn length and 0.9 V supply. The grid, faces and rates are the published ones. A bisection on 0.001 fC finds 1.029. The checker and the [separate audit](../audit/audit.cpp) both accept it. The audit reuses the checker's interval enclosures and repeats the decision with ordinary floating point and a chosen 10⁻¹² allowance. At 1.030 and at 1 % more, the old levels and a new search are refused. A refusal does not show that the cell can fail there.

**A crossing at a larger budget.** [pulse.cpp](src/pulse.cpp) holds the bit lines at their respective stored rails and selects six offsets of ±30 mV. In 0.001 ps the low node rises linearly from 0 to 0.451 V while the high node rises from 0.9 V to 0.422 V above the supply. Along this path set the injected current to the signed charge derivative minus the model flow. The program encloses the integral of its magnitude over 512 subintervals, giving at most **1.425275 fC** per node. This crosses half supply with an extreme overshoot. The threshold above 1.029 fC and subsequent bit retention remain open.

## 8. What Lean proves

| File | Content |
|---|---|
| [Numbers](lean/Numbers.lean), [Agreement](lean/Agreement.lean) | The rate and reserve comparisons for each count from the port table, both deadlines and the ps before them |
| [Auxiliary](lean/Auxiliary.lean) | The logic, overshoot and quiet-line comparisons, and the inequality at the end of §5 at 24 and 23 ps |
| [Cycles](lean/Cycles.lean), [Pulse](lean/Pulse.lean), [Decision](lean/Decision.lean) | Under the initial, disturbance, crossing, charge and recovery hypotheses, `transfer` proves that both lines stay **above** b* = 0.71 while word lines are on and above 0.70 at all times, for any number of cycles. If the pattern of §6 obeys its hypotheses, the guard is lost by 745 ps. `sameCap` and `oldCapExclusion` are the same for 3.300 mA and 151 ps |
| [Hold32](lean/Hold32.lean) | Given a full row certificate, the stated model and input hypotheses and a solution with continuous storage voltages starting near the rails, the nodes stay on their own sides of 0.45 V |

The column cycle and exclusion proofs use b* in mV. [Auxiliary](lean/Auxiliary.lean) uses volts. The Lean files adapt the [parent proofs](../capacity/lean) under the [repository license](../LICENSE).

**What Lean does not prove.** The transistor law, interval bounds and step from them to the hypotheses are outside Lean. For the upper guard, logic levels and recovery Lean checks scalar inequalities. The arguments over time are in §5 here and the parent §§4–6. `Local.recover` assumes the lower side of the return bound after 24 ps. The hold argument for existence and bit-line jumps is also on paper. **`Hold32` does not test the number 1.029.** The certificate is a hypothesis there. Changing the budget throughout the statement changes the assumed certificate too. The number rests on the interval program and its audit. Lean neither constructs a row certificate from the interval output nor checks the crossing input.

## 9. Trust

The interval computation assumes IEEE binary64 with gradual underflow. Basic operations and square root must round correctly to nearest, with contraction disabled. The proof also relies on the interval library, transcription of the law and arguments on paper. The separate programs in [independent/](independent) use ordinary floating point and prove nothing. They share the reading of the BSIM4 equations with the law, so a common misreading would not show.
