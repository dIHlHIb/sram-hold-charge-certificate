import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Lower guard of the two-tap line with a delayed clamp, as a statement about paths.
The clamp law, the delay, the look-back, repeated threshold crossings and the
comparison of debt and bank are proved here. The hypotheses in `Line` are the
charge and current inequalities that the paper derives from the cell intervals.
-/
open Set MeasureTheory

namespace Delay

/-- The evaluation clamp, mA as a function of the (old) head voltage. -/
noncomputable def clamp (v : ℝ) : ℝ :=
  max (-0.05) (min 0.05 (5*(1-v))) + max 0 (min 3.25 (81.25*(0.89-v)))

theorem clamp_cont : Continuous clamp := by unfold clamp; fun_prop

theorem clamp_low (v : ℝ) : -0.05 ≤ clamp v := by
  unfold clamp
  linarith [le_max_left (-0.05 : ℝ) (min 0.05 (5*(1-v))),
    le_max_left (0:ℝ) (min 3.25 (81.25*(0.89-v)))]

/-- A head drop x ≥ 0.15 - e with 0 ≤ e ≤ 0.04 leaves at most 81.25 e missing. -/
theorem clamp_high {x e : ℝ} (he : 0 ≤ e) (h4 : e ≤ 0.04) (hx : 0.15 - e ≤ x) :
    3.3 - 81.25*e ≤ clamp (1-x) := by
  unfold clamp
  have a : (0.05:ℝ) ≤ min 0.05 (5*(1-(1-x))) := le_min le_rfl (by linarith)
  have b : 3.25 - 81.25*e ≤ min 3.25 (81.25*(0.89-(1-x))) :=
    le_min (by linarith) (by linarith)
  linarith [le_max_right (-0.05 : ℝ) (min 0.05 (5*(1-(1-x)))),
    le_max_right (0:ℝ) (min 3.25 (81.25*(0.89-(1-x))))]

/-- Charge as a function of the drop, with two-sided secant slopes. -/
def Slope (c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ u v, u ≤ v → c*(v-u) ≤ h v - h u ∧ h v - h u ≤ 1.035*c*(v-u)

/-- One evaluation. `x₀,x₁` are the drops at head and remote tap on the whole
    time axis, so negative times are the history before release. -/
structure Line (c E τ a b Δ₁ Δ₀ : ℝ) where
  (x₀ x₁ S Sr h₀ h₁ : ℝ → ℝ)
  hc : 70 ≤ c
  hτ : 0 ≤ τ ∧ τ ≤ 1
  cont : Continuous x₀
  contS : Continuous S
  slope₀ : Slope c h₀
  slope₁ : Slope c h₁
  start : x₀ 0 ≤ 0.0045
  /-- compensated and raw signed charge -/
  below : ∀ t ∈ Icc 0 E, S t ≤ Sr t
  width : ∀ t ∈ Icc 0 E, h₀ (x₀ t) + h₁ (x₁ t) - 5.56032 ≤ S t
  /-- the two directions of the difference of the taps -/
  far : ∀ t ∈ Icc 0 E, Sr t ≤ h₀ (x₀ t) + h₁ (x₀ t + a)
  near : ∀ t ∈ Icc 0 E, Sr t ≤ h₁ (x₁ t) + h₀ (x₁ t + b)
  gap₁ : ∀ t ∈ Icc 0 E, x₁ t - x₀ t ≤ Δ₁
  gap₀ : ∀ t ∈ Icc 0 E, x₀ t - x₁ t ≤ Δ₀
  /-- raw rate, anywhere -/
  raw : ∀ s ∈ Icc 0 E, ∀ t ∈ Icc 0 E, s ≤ t → Sr t - Sr s ≤ 5.43*(t-s)
  /-- compensated rate with the DELAYED clamp, while both drops exceed 0.15 -/
  rate : ∀ s ∈ Icc 0 E, ∀ t ∈ Icc 0 E, s ≤ t →
    (∀ r ∈ Icc s t, 0.15 ≤ x₀ r ∧ 0.15 ≤ x₁ r) →
    S t - S s ≤ ∫ r in s..t, (3.127204 - clamp (1 - x₀ (r-τ)))

namespace Line
variable {c E τ a b Δ₁ Δ₀ : ℝ} (L : Line c E τ a b Δ₁ Δ₀)

/-- Reference charge. -/
def K : ℝ := L.h₀ 0.15 + L.h₁ (0.15+a)

theorem head_of_K {t v : ℝ} (ht : t ∈ Icc 0 E) (hv : 0 ≤ v) (hx : L.x₀ t ≤ 0.15 - v) :
    L.Sr t ≤ L.K - 2*c*v := by
  have h := L.far t ht
  have p := (L.slope₀ (L.x₀ t) 0.15 (by linarith)).1
  have q := (L.slope₁ (L.x₀ t + a) (0.15+a) (by linarith)).1
  have hc := L.hc
  unfold K
  nlinarith

theorem head {t : ℝ} (ht : t ∈ Icc 0 E) (h : L.K ≤ L.Sr t) : 0.15 ≤ L.x₀ t := by
  by_contra n
  push_neg at n
  have := L.head_of_K ht (v := 0.15 - L.x₀ t) (by linarith) (by linarith)
  have hc := L.hc
  nlinarith

theorem remote_of {t : ℝ} (ht : t ∈ Icc 0 E) (hx : L.x₁ t ≤ 0.15) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    L.Sr t ≤ L.K - c*(a - 1.035*b) := by
  have h := L.near t ht
  have p := (L.slope₁ (L.x₁ t) (0.15+a) (by linarith)).1
  have hc := L.hc
  unfold K
  rcases le_total (L.x₁ t + b) 0.15 with q | q
  · have r := (L.slope₀ _ _ q).1
    nlinarith
  · have r := (L.slope₀ _ _ q).2
    nlinarith

theorem remote {t : ℝ} (ht : t ∈ Icc 0 E) (h : L.K ≤ L.Sr t)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : 1.035*b < a) : 0.15 ≤ L.x₁ t := by
  by_contra n
  push_neg at n
  have := L.remote_of ht n.le hb ha
  have hc := L.hc
  nlinarith

/-- The reference charge cannot be reached within the first ps. -/
theorem late {s : ℝ} (hs : s ∈ Icc 0 E) (h : L.K ≤ L.Sr s) : 1 < s := by
  have z : (0:ℝ) ∈ Icc 0 E := ⟨le_rfl, hs.1.trans hs.2⟩
  have p := L.head_of_K z (v := 0.1455) (by norm_num) (by linarith [L.start])
  have q := L.raw 0 z s hs hs.1
  have hc := L.hc
  nlinarith

/-- Last visit to the level K before a time above it. -/
theorem last {t : ℝ} (ht : t ∈ Icc 0 E) (h : L.K < L.S t) :
    ∃ s ∈ Icc 0 t, L.S s = L.K ∧ ∀ r ∈ Icc s t, L.K ≤ L.S r := by
  have z : (0:ℝ) ∈ Icc 0 E := ⟨le_rfl, ht.1.trans ht.2⟩
  have z0 : L.S 0 ≤ L.K := by
    by_contra n
    push_neg at n
    have := L.late z (n.le.trans (L.below 0 z))
    linarith
  let A : Set ℝ := Icc 0 t ∩ {r | L.S r ≤ L.K}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le L.contS continuous_const)
  obtain ⟨s, ⟨hs, hsK⟩, hm⟩ := hA.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, z0⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hs.2 L.contS.continuousOn
    (show L.K ∈ Icc (L.S s) (L.S t) from ⟨hsK, h.le⟩)
  have : r ≤ s := hm ⟨⟨hs.1.trans hr.1, hr.2⟩, le_of_eq e⟩
  have rs : r = s := le_antisymm this hr.1
  refine ⟨s, hs, rs ▸ e, fun q hq => ?_⟩
  by_contra n
  push_neg at n
  have qs : q ≤ s := hm ⟨⟨hs.1.trans hq.1, hq.2⟩, n.le⟩
  have : q = s := le_antisymm qs hq.1
  rw [this, ← rs, e] at n
  exact lt_irrefl _ n

/-- Everything lost after the last visit, for any fixed delay in [0,1], however often
    the old voltage crossed the clamp threshold. `look` bounds charge gained backwards. -/
theorem debt {M t : ℝ} (hM : 0 ≤ M) (hM' : M ≤ 5.6) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hab : 1.035*b < a) (hl : 0.172796 ≤ 81.25*M/140)
    (look : ∀ s ∈ Icc 0 E, L.K ≤ L.S s → ∀ u, 0 ≤ u → u ≤ 1 → u ≤ s →
      L.K ≤ L.Sr (s-u) + M*u)
    (ht : t ∈ Icc 0 E) (h : L.K < L.S t) :
    (L.S t - L.K)*(2*(81.25*M/140)) ≤ (81.25*M/140 - 0.172796)^2 := by
  obtain ⟨s, hs, e, up⟩ := L.last ht h
  have sE : s ∈ Icc 0 E := ⟨hs.1, hs.2.trans ht.2⟩
  have s1 : 1 < s := L.late sE (e.symm.le.trans (L.below s sE))
  have inE : ∀ r ∈ Icc s t, r ∈ Icc 0 E := fun r hr => ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hc := L.hc
  obtain ⟨τ0, τ1⟩ := L.hτ
  -- the supply is short by at most a linearly decreasing amount
  have supply : ∀ r ∈ Icc s t,
      3.3 - 81.25*(M*max 0 (1-(r-s))/140) ≤ clamp (1 - L.x₀ (r-τ)) := by
    intro r hr
    have m0 := le_max_left (0:ℝ) (1-(r-s))
    have m1 : max 0 (1-(r-s)) ≤ 1 := max_le (by norm_num) (by linarith [hr.1])
    apply clamp_high (by positivity)
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
    · rcases le_total s (r-τ) with q | q
      · have k : r-τ ∈ Icc s t := ⟨q, by linarith [hr.2]⟩
        have := L.head (inE _ k) ((up _ k).trans (L.below _ (inE _ k)))
        have : 0 ≤ M*max 0 (1-(r-s))/140 := by positivity
        linarith
      · by_contra n
        push_neg at n
        have u0 : 0 ≤ s-(r-τ) := by linarith
        have u1 : s-(r-τ) ≤ 1-(r-s) := by linarith
        have hu := look s sE e.symm.le (s-(r-τ)) u0 (by linarith [hr.1]) (by linarith [hr.1])
        rw [sub_sub_cancel] at hu
        have w : r-τ ∈ Icc 0 E := ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
        set v := M*max 0 (1-(r-s))/140 with hv
        have v0 : 0 ≤ v := by positivity
        have big : M*(s-(r-τ)) ≤ 140*v := by
          rw [hv, mul_div_cancel₀ _ (by norm_num : (140:ℝ) ≠ 0)]
          exact mul_le_mul_of_nonneg_left (u1.trans (le_max_right _ _)) hM
        have k := L.head_of_K w (v := 0.15 - L.x₀ (r-τ)) (by linarith) (by linarith)
        nlinarith
  have loss := L.rate s sE t ht hs.2 (fun r hr =>
    ⟨L.head (inE r hr) ((up r hr).trans (L.below r (inE r hr))),
     L.remote (inE r hr) ((up r hr).trans (L.below r (inE r hr))) hb ha hab⟩)
  -- integrate over the part inside one ps and the part after it
  set l := 81.25*M/140 with hlam
  have cf : Continuous fun r => 3.127204 - clamp (1 - L.x₀ (r-τ)) :=
    continuous_const.sub (clamp_cont.comp (continuous_const.sub
      (L.cont.comp (continuous_id.sub continuous_const))))
  let m := min t (s+1)
  have sm : s ≤ m := le_min hs.2 (by linarith)
  have mt : m ≤ t := min_le_left _ _
  have m1 : m ≤ s+1 := min_le_right _ _
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable s m) (cf.intervalIntegrable m t) (μ := volume)
  have g : Continuous fun r : ℝ => (l - 0.172796) - l*(r-s) := by fun_prop
  have i1 : (∫ r in s..m, (3.127204 - clamp (1 - L.x₀ (r-τ)))) ≤
      ∫ r in s..m, ((l - 0.172796) - l*(r-s)) := by
    apply intervalIntegral.integral_mono_on sm (cf.intervalIntegrable _ _)
      (g.intervalIntegrable _ _)
    intro r hr
    have := supply r ⟨hr.1, hr.2.trans mt⟩
    rw [max_eq_right (by linarith [hr.2])] at this
    have : 81.25*(M*(1-(r-s))/140) = l - l*(r-s) := by rw [hlam]; ring
    linarith
  have i2 : (∫ r in m..t, (3.127204 - clamp (1 - L.x₀ (r-τ)))) ≤ 0 := by
    rcases le_total t (s+1) with q | q
    · have hm : m = t := min_eq_left q
      rw [hm, intervalIntegral.integral_same]
    · have hm : m = s+1 := min_eq_right q
      have : (∫ r in m..t, (3.127204 - clamp (1 - L.x₀ (r-τ)))) ≤ ∫ _ in m..t, (0:ℝ) := by
        apply intervalIntegral.integral_mono_on mt (cf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro r hr
        have := supply r ⟨sm.trans hr.1, hr.2⟩
        rw [max_eq_left (by linarith [hr.1])] at this
        norm_num at this ⊢
        linarith
      simpa using this
  have i3 : (∫ r in s..m, ((l - 0.172796) - l*(r-s))) =
      (l - 0.172796)*(m-s) - l*(m-s)^2/2 := by
    have d : ∀ r ∈ uIcc s m, HasDerivAt
        (fun r => (l - 0.172796)*(r-s) - l*(r-s)^2/2) ((l - 0.172796) - l*(r-s)) r := by
      intro r _
      have k := (hasDerivAt_id r).sub_const s
      have e := (k.const_mul (l - 0.172796)).sub ((k.mul k).const_mul (l/2))
      convert e using 1
      · funext y; simp only [id, Pi.sub_apply, Pi.mul_apply]; ring
      · simp only [id]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (g.intervalIntegrable _ _)]
    ring
  have tot : L.S t - L.K ≤ (l - 0.172796)*(m-s) - l*(m-s)^2/2 := by
    rw [← e]; linarith
  have l0 : 0 ≤ l := by linarith
  nlinarith [sq_nonneg (l*(m-s) - (l - 0.172796))]

/-- Charge needed to bring either tap to a drop of 0.297. -/
theorem bank {t : ℝ} (ht : t ∈ Icc 0 E) (h : 0.297 ≤ L.x₀ t ∨ 0.297 ≤ L.x₁ t)
    (h₁ : Δ₁ ≤ 0.147) (ha : a ≤ 0.147) :
    min (c*(0.294-Δ₁-a)) (min (c*(0.294-Δ₀-a)) (c*(0.147-1.035*(Δ₀+a-0.147)))) - 5.56032
      ≤ L.S t - L.K := by
  have w := L.width t ht
  have hc := L.hc
  unfold K
  rcases h with h | h
  · have p := (L.slope₀ 0.15 (L.x₀ t) (by linarith)).1
    have g := L.gap₀ t ht
    rcases le_total (0.15+a) (L.x₁ t) with q | q
    · have r := (L.slope₁ _ _ q).1
      refine (sub_le_sub_right ((min_le_right _ _).trans (min_le_left _ _)) _).trans ?_
      nlinarith
    · have r := (L.slope₁ _ _ q).2
      refine (sub_le_sub_right ((min_le_right _ _).trans (min_le_right _ _)) _).trans ?_
      nlinarith
  · have g := L.gap₁ t ht
    have p := (L.slope₀ 0.15 (L.x₀ t) (by linarith)).1
    have q := (L.slope₁ (0.15+a) (L.x₁ t) (by linarith)).1
    refine (sub_le_sub_right (min_le_left _ _) _).trans ?_
    nlinarith

end Line

/-- Every split except four remote rows. Any fixed delay from 0 to 1 ps,
    any length E, any history with an entry drop of at most 4.5 mV. -/
theorem guard {c E τ : ℝ} (L : Line c E τ 0.0815 0.0552 0.1009 0.0825) :
    ∀ t ∈ Icc 0 E, L.x₀ t < 0.297 ∧ L.x₁ t < 0.297 := by
  intro t ht
  by_contra n
  have n' : 0.297 ≤ L.x₀ t ∨ 0.297 ≤ L.x₁ t := by
    rw [not_and_or] at n; simpa using n
  have hc := L.hc
  have b := L.bank ht n' (by norm_num) (by norm_num)
  have k : (2.25168:ℝ) ≤ L.S t - L.K := by
    refine le_trans ?_ b
    rw [le_sub_iff_add_le]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  have d := L.debt (M := 5.43) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by
      intro s hs h u u0 _ us
      have := L.raw (s-u) ⟨by linarith, by linarith [hs.2]⟩ s hs (by linarith)
      linarith [L.below s hs]) ht (by linarith)
  norm_num at d
  linarith

/-- Four remote rows. Their load bound needs only the remote drop, so the
    compensated rate is also available while the head is still above 0.85 V. -/
theorem guard_remote {c E τ : ℝ} (L : Line c E τ 0.0885 0.0350 0.1143 0.0363)
    (rate : ∀ s ∈ Icc 0 E, ∀ t ∈ Icc 0 E, s ≤ t → (∀ r ∈ Ioc s t, 0.15 ≤ L.x₁ r) →
      L.S t - L.S s ≤ ∫ r in s..t, (3.127204 - clamp (1 - L.x₀ (r-τ))))
    (contR : Continuous L.x₁) :
    ∀ t ∈ Icc 0 E, L.x₀ t < 0.297 ∧ L.x₁ t < 0.297 := by
  -- back to the rate that no longer sees the clamp
  have flat : ∀ s ∈ Icc 0 E, ∀ t ∈ Icc 0 E, s ≤ t → (∀ r ∈ Ioc s t, 0.15 ≤ L.x₁ r) →
      L.S t - L.S s ≤ 3.178*(t-s) := by
    intro s hs t ht st h
    refine (rate s hs t ht st h).trans ?_
    have cf : Continuous fun r => 3.127204 - clamp (1 - L.x₀ (r-τ)) :=
      continuous_const.sub (clamp_cont.comp (continuous_const.sub
        (L.cont.comp (continuous_id.sub continuous_const))))
    have : (∫ r in s..t, (3.127204 - clamp (1 - L.x₀ (r-τ)))) ≤ ∫ _ in s..t, (3.178:ℝ) := by
      apply intervalIntegral.integral_mono_on st (cf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro r _
      linarith [clamp_low (1 - L.x₀ (r-τ))]
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have look : ∀ s ∈ Icc 0 E, L.K ≤ L.S s → ∀ u, 0 ≤ u → u ≤ 1 → u ≤ s →
      L.K ≤ L.Sr (s-u) + 3.178*u := by
    intro s hs h u u0 u1 us
    have w : s-u ∈ Icc 0 E := ⟨by linarith, by linarith [hs.2]⟩
    have hc := L.hc
    have all : ∀ r ∈ Icc (s-u) s, 0.15 ≤ L.x₁ r := by
      by_contra n
      push_neg at n
      obtain ⟨r, hr, hx⟩ := n
      -- last time at or below 0.15 inside the look-back
      let A : Set ℝ := Icc (s-u) s ∩ {r | L.x₁ r ≤ 0.15}
      have hA : IsCompact A :=
        isCompact_Icc.inter_right (isClosed_le contR continuous_const)
      obtain ⟨q, ⟨hq, hqx⟩, hm⟩ := hA.exists_isGreatest ⟨r, hr, hx.le⟩
      have qE : q ∈ Icc 0 E := ⟨w.1.trans hq.1, hq.2.trans hs.2⟩
      have f := flat q qE s hs hq.2 (fun y hy => by
        by_contra ny
        push_neg at ny
        have : y ≤ q := hm ⟨⟨hq.1.trans hy.1.le, hy.2⟩, ny.le⟩
        linarith [hy.1])
      have := L.remote_of qE hqx (by norm_num) (by norm_num)
      have := L.below q qE
      nlinarith [hq.1]
    have f := flat (s-u) w s hs (by linarith) (fun r hr => all r ⟨hr.1.le, hr.2⟩)
    linarith [L.below _ w]
  intro t ht
  by_contra n
  have n' : 0.297 ≤ L.x₀ t ∨ 0.297 ≤ L.x₁ t := by
    rw [not_and_or] at n; simpa using n
  have hc := L.hc
  have b := L.bank ht n' (by norm_num) (by norm_num)
  have k : (0.82368:ℝ) ≤ L.S t - L.K := by
    refine le_trans ?_ b
    rw [le_sub_iff_add_le]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  have d := L.debt (M := 3.178) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) look ht (by linarith)
  norm_num at d
  linarith

/-- Reading a low bit: the old head voltage cannot have been far below 0.89 when the
    head charge Q returns to zero with total Z = K - d. History is paid twice in K. -/
theorem old_low {c K Zs Zo Qo M u v : ℝ} (hc : 0 < c) (hq : Qo ≤ -(c*v))
    (hz : Zo ≤ K - 2*c*v) (gain : Zs ≤ Zo + M*u) :
    v ≤ ((K-Zs) + M*u)/(2*c) ∧ c*v ≤ -Qo := by
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · linarith

/-- The hypotheses are consistent (a line resting at 1 V, every delay and length).
    This shows only that `Line` is inhabited. It is no model of a hard read. -/
noncomputable def rest (E τ : ℝ) (h : 0 ≤ τ ∧ τ ≤ 1) : Line 70 E τ 0.0815 0.0552 0.1009 0.0825 where
  x₀ := fun _ => 0
  x₁ := fun _ => 0
  S := fun _ => 0
  Sr := fun _ => 0
  h₀ := fun x => 70*x
  h₁ := fun x => 70*x
  hc := le_rfl
  hτ := h
  cont := continuous_const
  contS := continuous_const
  slope₀ := fun u v _ => ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  slope₁ := fun u v _ => ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  start := by norm_num
  below := fun _ _ => le_rfl
  width := fun _ _ => by norm_num
  far := fun _ _ => by norm_num
  near := fun _ _ => by norm_num
  gap₁ := fun _ _ => by norm_num
  gap₀ := fun _ _ => by norm_num
  raw := fun s _ t _ st => by linarith
  rate := fun s _ t _ st q => by
    have := (q s ⟨le_rfl, st⟩).1
    norm_num at this

#print axioms guard
#print axioms guard_remote
#print axioms old_low
end Delay
