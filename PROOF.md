# Why a row of the table is true

This is the whole argument. It needs the code only for two things: the exact
formulas of the transistor law (`src/law.hpp`, `src/device.h`) and the finite
list of interval numbers the checker computes. It was written by an AI and no
human has reviewed it.

## 0. Statement

Fix a supply `V`, an offset bound `w` and a budget `B` from the table. Take the
circuit and the law of section 1. Let

* `δ` be six constant gate offsets, each in `[−w, w]`,
* `bL(t), bR(t)` the two bit-line voltages, any functions with values in `[0, V]`
  that are continuous except for finitely many jumps on each bounded interval,
* `uQ(t), uQB(t)` currents injected into the storage nodes, zero for `t < 0`,
  locally integrable, of any sign and shape, with
  `∫[t−10 ps, t] |u_i| ≤ B` for every `t` and both `i`,
* the state at `t = 0` in the **start set** `I` (section 4), a rectangle that
  contains the square of half-width 0.25 mV around `VQ = V`, `VQB = 0`.

Then for every solution and every `t ≥ 0`

    V − VQ(t) < V/2     and     VQB(t) < V/2 .

Neither node ever gets to half supply. For every `δ` and every fixed pair of bit
line voltages, `I` contains a rest state, so the statement is not empty. The
other stored value follows by exchanging the names `Q`/`QB`, the two halves of
the cell, the bit lines and the currents: the circuit and the offset box are
symmetric.

## 1. Circuit and law

Six transistors, all 1 µm wide, drawn length 45 nm, 27 °C (300.15 K):

| device | type | drain | gate | source | body |
|---|---|---|---|---|---|
| two pull-downs | n | a storage node | the other node | 0 | 0 |
| two pull-ups | p | a storage node | the other node | V | V |
| two access | n | a bit line | WL = 0 | a storage node | 0 |

Each storage node also has 0.2 fF to ground. Supply, ground and bodies are ideal.
Offset `δ_k` is a voltage source in series with gate `k`, so it moves current and
charge together. WL is exactly 0 apart from that offset. Source and drain areas
and perimeters are `AD = 1e−13 m²`, `AS = 1.1e−13 m²`, `PD = 1.3 µm`,
`PS = 1.2 µm`.

The **law** is the function in `src/law.hpp` with the constants of `src/device.h`
and the parameter values that `src/card.cpp` reads from the model card. It is a
quasi-static four-terminal law following the BSIM4 4.8 equations: channel charge
with partition, gate and bulk charge, overlap and junction charge, channel
current, impact ionisation, gate tunnelling, edge leakage and junction diodes.
Source and drain exchange roles when their voltages cross. Where the formulas
switch branches the current is taken to be the **closed convex hull of the branch
limits**, also allowing the storage-node voltages seen by each device to be off by `1e−12 V`. So
the law is

* a charge function `H(v, δ, bL, bR)` for the two storage nodes (the sum of all
  terminal charges on the node, 0.2 fF included), continuous, also where source
  and drain exchange, and
* a set of currents `𝔉(v, δ, bL, bR) ⊂ R²` into the two nodes, non-empty,
  compact, convex, with closed graph and locally bounded.

Kirchhoff's law reads `dH/dt ∈ 𝔉 + injected current`. Terminal currents of one
device are kept together. Nothing is claimed about how close this law is to any
simulator or to silicon.

A **solution** has locally absolutely continuous total charges that satisfy this
inclusion almost everywhere, and node voltages that are continuous between bit-line
jumps. A jump means that both one-sided limits exist. There the total charges stay
fixed and the bit lines are taken along the straight path from the left limit to the
value at that instant and on to the right limit. The node voltages follow
continuously, with the charge held fixed. At `t = 0` only the second part is used. This
picks the branch connected to the state before the jump. That the charge determines
the voltage is proved only inside the grid rectangle of section 3, not everywhere.

## 2. Coordinates

    x = (V − VQ, VQB)                    how far each node is from its stored level
    z = (−(HQ − HQ,ref), HQB − HQB,ref)  charge, with the same signs
    F = (−𝔉Q, 𝔉QB),   u = (−uQ, uQB)

so that `dz/dt = f + u` with `f ∈ F` almost everywhere. The reference is constant
in time: `Href = H` at `x = 0`, `bL = bR = 0`, for the actual offsets `δ` (when
`w = 0`, any fixed number). Charge is continuous in time even when a bit line
moves; then `x` changes instead.

## 3. Tiles

Arithmetic is interval arithmetic on IEEE binary64 with every result widened by
one unit in the last place (`src/interval.h`); `exp` and `log` are enclosed by
series with a remainder. It assumes round-to-nearest, gradual underflow,
correctly rounded `+ − × ÷ √`, and no contraction or reassociation.

The checker covers a rectangle of `x` with a square grid of closed tiles. For
each tile `T` it computes boxes `Z_T ∋ z` and `F_T ⊇ F`, valid for **all** `x`
in `T`, all offsets and all bit-line voltages, and enclosures of the slopes of
`z` with respect to `x`. Device arguments are covered by sub-boxes, split at
source/drain exchange; a region the law's guards do not accept makes the tile
invalid, and one invalid tile refuses the grid.

**Voltages follow from charges.** On every tile
`∂z_i/∂x_i − |∂z_i/∂x_j| > 0`. Take two points of the grid rectangle and let `i`
be the coordinate where they differ most. Integrating the slopes along the segment
between them shows that `z_i` differs by at least a fixed positive multiple of
that distance. Hence for given `δ` and bit lines the map `x → z` is injective with
a Lipschitz inverse.

**Charge boxes.** With offsets, `H(x,δ,b) − H(0,δ,0)` is split into the part due
to the bit lines at `x = 0` (only an access transistor's source charge, bounded
by its slope times `[0, V]`) and the change from `0` to `x` at fixed bit lines,
obtained by adding up slope enclosures along the two axis-parallel paths from the
origin and intersecting the results. Both parts are valid for every `δ`.

## 4. Start set

`I` starts as the ±0.25 mV square in `x`. A side on which the inward condition
below fails is moved outward until it holds (`src/start.hpp`). The final
rectangle is printed in the log. The condition: on each face of `I`, for all
offsets, bit lines and values of the other coordinate, every `f ∈ F_i` points
strictly into `I`.

**A rest state exists.** Fix `δ` and the bit lines. The map
`(x, f) → {clip_I(x + f)} × F(x)` on `I` times a large box has closed graph and
convex values, so it has a fixed point (Kakutani). At a fixed point, a non-zero
component `f_i` would require `x` to sit on the face that `f_i` points out of,
which the inward condition forbids. So `0 ∈ F(x)`.

The checker also encloses `z` over all of `I`, all offsets and bit lines, and
requires every face inequality `p·z < K_p` (next section) to hold strictly there.

## 5. Faces and disturbance history

A **face** is a direction `p ∈ R²`, a decay rate `λ_p > 0` (1/ps) and a level
`K_p`. Define the remembered disturbance

    A_p(t) = Σ_i |p_i| ∫[0,t] exp(−λ_p s) |u_i(t−s)| ds .

It is absolutely continuous and `dA_p/dt = Σ_i |p_i||u_i| − λ_p A_p` almost
everywhere. The claim to be proved is `p·z(t) < K_p + A_p(t)` for all faces and
all times.

**Window sum.** Cut the past into windows `[10j, 10j+10]` ps, `j = 0, 1, …`. Each
carries at most `B` of each `|u_i|` (the oldest, partial one too), and the kernel
is largest at the window's near end. Hence

    A_p(t) ≤ B (|p_1| + |p_2|) / (1 − exp(−10 λ_p))  =:  B · cap_p .

**Common history.** Two faces remember the *same* current. For `c ≥ 0`,

    A_q(t) − c A_p(t) = Σ_i ∫[0,t] ( |q_i| e^(−λ_q s) − c |p_i| e^(−λ_p s) ) |u_i(t−s)| ds
                      ≤ B · Σ_i Σ_{j≥0} max(0, sup over [10j, 10j+10] of the bracket)
                      =:  B · C_qp(c) .

`C_qp(c)` is computed with outward rounding (`linkCap` in `src/proof.hpp`; the
difference of two exponentials has at most one maximum, and its tail is a
difference of geometric series). Any upper bound is good enough.

## 6. The finite test

A tile is **kept** unless some face already excludes it: the smallest `p·z` on
`Z_T` exceeds `K_p + B · cap_p`. The checker requires:

1. No kept tile lies on the border of the grid or reaches `x_i ≥ V/2`.
2. For every kept tile `T` and face `p` with `p·z ≥ K_p` somewhere on `Z_T`,
   one of
   * **(drift)** `p·f + λ_p (p·z − K_p) < 0` for all `z ∈ Z_T`, `f ∈ F_T`; or
   * **(impossible)** for some face `q` and some `c ≥ 0`,
     `q·z − K_q > c (p·z − K_p) + B · C_qp(c)` for all `z ∈ Z_T`.
3. The start condition of section 4.

The levels `K_p` come from a search (`propose`) that needs no trust: whatever it
returns, the conditions are then checked: 1, 2 and `p·z < K_p` on `I` by `audit` in
`src/proof.hpp` and again, separately, by `audit/audit.cpp`; the inward condition
on `I` only by `src/start.hpp`.

## 7. First contact

Fix the offsets. The **chart** is the grid rectangle of section 3.

**The inverse is continuous in the controls too.** Extend the bit-line voltages to
an open neighbourhood of `[0, V]²` by clipping them to that box. On the interior of
the chart times this neighbourhood, the map (state, controls) → (charge, controls)
is continuous, and by section 3 it is injective. Invariance of domain makes its
image open and its inverse continuous.

**Local existence between jumps.** Start from a state in the interior of the chart.
Put `U(t) = ∫ u` from the start of the piece and solve for `w = z − U`. The right
side `G(w,t) = F(x(w + U(t), t), t)`, with the bit lines at time `t`, has non-empty
compact convex values. By section 1 and the continuity of the inverse, of `U` and of
the bit lines it is upper semicontinuous jointly in `(w,t)`. Work in a small closed
cylinder on which the inverse is defined and `G` is bounded. Take Euler polygons that
use any allowed slope at each left end, for a time so short that they stay inside. As
the mesh tends to zero a subsequence converges uniformly to a Lipschitz path. At an
interior time where that path is differentiable, all slopes of fine enough polygons
nearby lie in any given closed enlargement of `G` there, and so do their averages,
because the enlargement is convex. Pass to the limit in the difference quotients, then
shrink the enlargement: the path satisfies the inclusion almost everywhere. Adding `U`
back gives a solution.

Take any solution in the sense of section 1. Write `W_p = p·z − K_p − A_p`. Both `z`
and the histories are continuous in time, also at a jump, so every `W_p` is. At
`t = 0`, `W_p < 0` for every face. Suppose some `W_p` reaches 0, and let `t*` be the
first time.

**The state stays in kept tiles up to `t*`.** While all `W_p ≤ 0`, the charge
satisfies `p·z ≤ K_p + A_p ≤ K_p + B·cap_p`, so whatever tile contains `x` is a
kept one. By condition 1 the kept tiles form a compact subset of the interior of the
chart, in which `x_i < V/2`.

* *Between jumps* `x` is continuous, so it cannot leave that subset. At a finite end
  of a piece the currents are bounded there and `u` is integrable, so `z` has a limit.
  By compactness, the one-sided limits of the bit lines and injectivity, `x` has a
  limit too, in the same subset.
* *At a jump* `z` and all `W_p` keep their values while the bit lines run along the
  path of section 1. Every tile met on the way contains a voltage with this charge,
  so it is kept. The local inverse continues the voltage along the path, and
  compactness carries it to the end of the path, inside the same subset.

The inclusion then starts again from the new voltage. There are finitely many jumps
in any bounded time, so nothing stops the solution before `t*`, and `x_i < V/2` until
then.

**The contact cannot happen.** Let `W_p(t*) = 0` and let `T` be any tile that the
state visits at times approaching `t*` **from the left**. At those times `z ∈ Z_T`.
The box `Z_T` is closed and `z` is continuous, so `z(t*) ∈ Z_T`. This holds even if a
bit line jumps at `t*` and `x(t*)` itself lies in another tile, because `Z_T` is valid
for all bit-line voltages. At that charge `p·z − K_p = A_p ≥ 0`, so condition 2
applies to `(T, p)`.
If `T` passed by **(impossible)**, then at `t*`

    q·z − K_q > c (p·z − K_p) + B·C_qp(c) = c A_p + B·C_qp(c) ≥ A_q ,

that is `W_q(t*) > 0`, although `t*` was the first contact of any face. So `T`
passes by **(drift)**, with a margin `η > 0` (finitely many tiles). Shortly before
`t*` the state is only in such tiles, and almost everywhere

    dW_p/dt = p·f + p·u − Σ|p_i||u_i| + λ_p A_p
            ≤ p·f + λ_p (p·z − K_p − W_p)
            ≤ −η − λ_p W_p .

As `W_p → 0` the right side becomes negative. So `W_p`, which is negative before
`t*` and absolutely continuous, is decreasing just before `t*` and cannot reach 0.
Contradiction.

Therefore `W_p < 0` for all faces and all times, the state stays in kept tiles,
also along the path inserted at each jump, and both `x_i < V/2` forever. ∎

**Correction, 31 December 2026.** From the first version of 28 December 2026 this
section said "Tiles are closed, so `x(t*) ∈ T`". That is false when a bit line jumps
exactly at `t*`: the voltage before the jump lies in `T`, the voltage at `t*` need
not. The closing remark on jumps spoke only about what happens afterwards. The step
needs only `z(t*) ∈ Z_T`, which is what is now proved. The same revision states what a
solution is (section 1) and writes out local existence and continuation, which were
only asserted. The finite test of section 6 is unchanged, and so is every number that
rests on it.

## 8. What has to be trusted

The compiler and the arithmetic assumptions of section 3; the interval library;
the transcription of the law; the computation of `Z_T`, `F_T` and the slopes; and
the argument above. **Not** the search for the levels `K_p`, nor the choice of
grid, directions or rates: a bad choice only makes the checker refuse.

`audit/audit.cpp` repeats the decision of section 6 with its own sums in ordinary
floating point, with an allowance of `1e−12` for rounding. The allowance was chosen,
not derived from an error analysis. The worst drift it prints (`−1.5e−11` at 0.56 V)
is the smallest decay rate times the `1e−9` by which the search raises each level;
it measures that step, not a distance to failure. The audit takes `Z_T`, `F_T`
and the faces from the checker, so it does not test the enclosures themselves.

`lean/` proves the logical step of sections 5 to 7 as a conditional theorem. The row
theorems assume continuous node voltages and start in the 0.25 mV square. To use
the larger rectangle I, supply chart membership and strict initial faces from
section 4 to the general tile theorem. `first_contact_jumps` allows the voltage to
jump. It assumes that at any exit from the chart some point of the chart boundary
carries the charge of that instant, within the charge box of every tile containing
it. The path of section 1 gives this, as argued in section 7. That argument, the
inverse and existence are only on paper. No run of the checker is turned into a Lean
certificate. The interval evaluation of the device law is **not** in Lean; its
results enter as hypotheses.

The refusal of `1.01 B` shows that the certificate has little slack: with the
same faces, and with a new search, the checker does not accept it. It does **not**
show that `1.01 B` can flip the cell.
