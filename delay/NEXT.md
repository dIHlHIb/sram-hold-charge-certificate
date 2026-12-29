# A first-order loop

Take a pole on **delivered current** during evaluation, with time in ps and current in mA. Let the command be the instantaneous clipped law C of the proof. Assume a specified initial current in [−0.05, 3.30] and

    T p′ + p = C(b₀),       T > 0.

A pole on the sensed voltage before the nonlinear clamp would give a different problem.

The last crossing of the lower-guard charge K is still useful. Call it s. While the charge stays above K, the present command is 3.30. If e = 3.30 − p(s), the missing current decays as e exp(−z/T). The available steady margin is μ = 0.172796 mA. The comparison needs

    max over z ≥ 0 of [T e (1 − exp(−z/T)) − μ z] < charge needed.

The left side is zero for e ≤ μ. Otherwise it is T[e − μ − μ log(e/μ)]. With four remote rows the right side is 0.823680 fC. At T = 1, e ≤ 1.35 mA would suffice. An e of 1.36 mA would already defeat this test.

**The direct estimate falls short at 1 ps.** The last ps of command history has deficit at most 1.844375 u at age u, by the same remote look-back. Older history can still contribute the full 3.35 mA at the start of that ps. Exponential weighting gives e ≤ 1.844375(1 − 2/exp(1)) + 3.35/exp(1) ≈ 1.720 mA. That allows 1.150 fC. A tighter estimate could track p together with charge during approach to K, using the actual integrated supply in the look-back. The present estimate gives no circuit failure and no 1 ps lag guarantee. The readout test would also have to pay for boost current persisting past a crossing and specify the loop state at each launch.
