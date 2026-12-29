import Window
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 900000

theorem affine_area {a b : ℝ} (m k : ℝ) :
    (∫ r in a..b, (m*r+k)) = (m*(a+b)/2+k)*(b-a) := by
  have d : ∀ r ∈ uIcc a b, HasDerivAt (fun r => m*r*r/2+k*r) (m*r+k) r := by
    intro r _
    have f := hasDerivAt_id r
    convert ((((f.const_mul m).mul f).div_const 2).add (f.const_mul k)) using 1
    simp only [id]; ring
  have c : Continuous fun r => m*r+k := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]
  ring

/- On any interval above an affine lower bound on Q, integrate (5).
    The endpoint average of this lower bound is exact. -/
namespace Path
variable {c R E D τ : ℝ} {p : Path c R E D τ} {s t : ℝ}
theorem chord (w : p.Exc s t) {a b W j m k : ℝ}
    (sa : s ≤ a) (ab : a ≤ b) (bt : b ≤ t) (wn : 0 ≤ W)
    (bounds : ∀ r ∈ Icc a b, p.Z r ≤ W ∧ p.J r ≤ j)
    (above : ∀ r ∈ Icc a b, m*r+k ≤ p.Q r) :
    c*R*(p.Q b - p.Q a) ≤ (W+c*R*(p.H+j)-u*(m*(a+b)/2+k))*(b-a) := by
  have cp := p.cp0
  have rp := p.hr
  have law := (p.rates w.low (by linarith [w.start] : 10 ≤ a) ab (bt.trans w.td)
    (bt.trans w.te)).2
  have i := const_bound ab (p.cj.intervalIntegrable _ _) (fun r hr => (bounds r hr).2)
  have cw : Continuous fun r => (p.h.v r-p.f.v r)/R := (p.h.cv.sub p.f.cv).div_const R
  have cf : Continuous fun r => (u*m)*r+(u*k-W) := by fun_prop
  have L : (∫ r in a..b, ((u*m)*r+(u*k-W))) ≤ c*R*wire p.h.v p.f.v R a b := by
    unfold wire
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ab (cf.intervalIntegrable _ _)
      ((continuous_const.mul cw).intervalIntegrable _ _)
    intro r hr
    have sr := sa.trans hr.1
    have rt := hr.2.trans bt
    have y := p.five ⟨by linarith [w.start],rt.trans w.te⟩
      ⟨by linarith [w.start],rt.trans w.td⟩ (w.above r ⟨sr,rt⟩) wn (bounds r hr).1
    rw [mul_assoc c R, mul_div_cancel₀ _ rp.ne']
    linarith [mul_le_mul_of_nonneg_left (above r hr) upos.le]
  rw [affine_area] at L
  have v : p.Q b - p.Q a ≤ (p.H+j)*(b-a) - wire p.h.v p.f.v R a b := by linarith
  linarith [mul_le_mul_of_nonneg_left v (mul_pos cp rp).le]

theorem fixed (w : p.Exc s t) {a b W j X : ℝ}
    (sa : s ≤ a) (ab : a ≤ b) (bt : b ≤ t) (wn : 0 ≤ W)
    (bounds : ∀ r ∈ Icc a b, p.Z r ≤ W ∧ p.J r ≤ j)
    (qa : p.Q a ≤ X) (cap : W+c*R*(p.H+j) ≤ u*X) : p.Q b ≤ X := by
  by_contra! fail
  obtain ⟨q,hq,e,up⟩ := last_le p.cq ab qa fail.le
  have v := chord w (sa.trans hq.1) hq.2 bt wn
    (fun r hr => bounds r ⟨hq.1.trans hr.1,hr.2⟩) (m := 0) (k := X)
    (fun r hr => by simpa using up r hr)
  have l := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr cap) (sub_nonneg.mpr hq.2)
  rw [e] at v
  linarith [mul_pos (mul_pos p.cp0 p.hr) (sub_pos.mpr fail)]

/-- A chord aimed at the actual test time works for a partial step as well.
    After the last contact its average is at least X+δ/2. -/
theorem step (w : p.Exc s t) {a b W j X δ : ℝ}
    (sa : s ≤ a) (ab : a ≤ b) (bt : b ≤ t) (len : b-a ≤ 1/24)
    (wn : 0 ≤ W) (bounds : ∀ r ∈ Icc a b, p.Z r ≤ W ∧ p.J r ≤ j)
    (qa : p.Q a ≤ X) (dn : 0 ≤ δ)
    (cap : W+c*R*(p.H+j)-u*X ≤ max u (24*(c*R)+u/2)*δ) :
    p.Q b ≤ X+δ := by
  rcases le_total (24*(c*R)+u/2) u with h|h
  · rw [max_eq_left h] at cap
    exact fixed w sa ab bt wn bounds (by linarith) (by linarith)
  rw [max_eq_right h] at cap
  rcases ab.eq_or_lt with e|l
  · rw [← e]; linarith
  let m := δ/(b-a)
  let k := X-m*a
  have mn : 0 ≤ m := div_nonneg dn (sub_nonneg.mpr ab)
  have mb : m*b+k = X+δ := by
    have e : m*(b-a) = δ := div_mul_cancel₀ _ (sub_pos.mpr l).ne'
    unfold k; linarith
  have dm : 24*δ ≤ m := by
    unfold m
    rw [le_div_iff₀ (sub_pos.mpr l)]
    linarith [mul_le_mul_of_nonneg_left len dn]
  by_contra! fail
  have cf : Continuous fun r => p.Q r - (m*r+k) :=
    p.cq.sub ((continuous_const.mul continuous_id).add continuous_const)
  obtain ⟨q,hq,e,up⟩ := last_le cf ab (k := 0) (by unfold k; linarith) (by linarith)
  have v := chord w (sa.trans hq.1) hq.2 bt wn (fun r hr => bounds r
    ⟨hq.1.trans hr.1,hr.2⟩) (m := m) (k := k) (fun r hr => sub_nonneg.mp (up r hr))
  have g : X+δ/2 ≤ m*(q+b)/2+k := by
    have f : m*a+k = X := by unfold k; ring
    linarith [mul_le_mul_of_nonneg_left hq.1 mn]
  have rp := mul_pos p.cp0 p.hr
  have v' : W+c*R*(p.H+j)-u*(m*(q+b)/2+k) ≤ c*R*m := by
    linarith [mul_le_mul_of_nonneg_left g upos.le,mul_le_mul_of_nonneg_left dm rp.le]
  have f : m*(b-q) < p.Q b-p.Q q := by linarith
  linarith [mul_lt_mul_of_pos_left f rp,
    mul_le_mul_of_nonneg_right v' (sub_nonneg.mpr hq.2)]
