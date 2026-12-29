import Pair
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 900000
namespace Tap
variable {c E D a : ℝ} (p : Tap c E D a)
def up (t : ℝ) := p.P t - p.residual.top - p.A t
theorem cu : Continuous p.up := (p.cp.sub continuous_const).sub p.ca
theorem cr : Continuous p.raw := ((p.cp.sub continuous_const).add p.ca).neg

theorem riseBand {t : ℝ} (ht : t ∈ Icc 0 E) {T m b : ℝ} (n : m ≤ 0)
    (w : p.B-m ≤ b) : Band c b p.H (p.v t) T (p.up t + m - p.H T) := by
  obtain ⟨l,u⟩ := p.residual.full t ht
  obtain ⟨g,h⟩ := p.hist t ht
  have y := p.residual.et
  unfold B at w
  unfold up
  have e := p.counts
  have f := Nat.cast_nonneg (α := ℝ) p.m
  constructor <;> linarith

theorem highBand {t : ℝ} (ht : t ∈ Icc 0 E) (zero : p.m = 0) {T m b : ℝ}
    (n : m ≤ 0) (w : 0.00016+0.380*p.k+a-m ≤ b) :
    Band c b p.curve (p.drop t) T (p.raw t+m-p.curve T) := by
  obtain ⟨l,u⟩ := p.residual.full t ht
  obtain ⟨g,h⟩ := p.hist t ht
  have y := p.residual.et
  have m0 : (p.m : ℝ) = 0 := by exact_mod_cast zero
  unfold raw curve drop
  constructor <;> simp only [sub_sub_cancel] <;> linarith

theorem highDraw {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E) (zero : p.m = 0) :
    p.draw s t ≤ (0.000001*p.k+(36-(p.k:ℝ))*0.000402)*(t-s) := by
  have w : ∀ r ∈ Icc s t, r ∈ Icc 0 E := fun _ hr => ⟨s0.trans hr.1,hr.2.trans te⟩
  have e := const_bound st (p.intRest s t) (fun r hr => (p.deviceRest r (w r hr)).2)
  rw [zero,Nat.cast_zero] at e
  have z : (∑ i, ∫ r in s..t, (p.low i).I r) = 0 := Finset.sum_eq_zero (by
    intro i _
    have := i.isLt
    omega)
  unfold draw
  linarith
end Tap

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
def k (t : ℝ) := small (p.h.v t)
def historyK (t : ℝ) := ∫ r in t-τ..t, p.k r
theorem ck : Continuous p.k := small_cont.comp p.h.cv
theorem cm : Continuous p.historyK := by
  have c := intervalIntegral.continuous_primitive
    (μ := volume) (fun a b => p.ck.intervalIntegrable a b) 0
  have e : p.historyK = fun t => (∫ r in (0:ℝ)..t, p.k r) - ∫ r in (0:ℝ)..t-τ, p.k r := by
    funext t
    unfold historyK
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (p.ck.intervalIntegrable 0 (t-τ)) (p.ck.intervalIntegrable (t-τ) t) (μ := volume)]
  rw [e]
  exact c.sub (c.comp (continuous_id.sub continuous_const))
theorem hk (t : ℝ) : -0.05*τ ≤ p.historyK t ∧ p.historyK t ≤ 0.05*τ := by
  have r : t-τ ≤ t := by linarith [p.delay.1]
  have f := p.ck.intervalIntegrable (t-τ) t (μ := volume)
  unfold historyK
  constructor
  · linarith [const_floor r f (fun _ _ => (small_range _).1)]
  · linarith [const_bound r f (fun _ _ => (small_range _).2)]

theorem moved (s t : ℝ) :
    drive p.h.v τ s t + p.historyK t - p.historyK s =
    (∫ r in s..t, p.k r) + ∫ r in s..t, p.J r := by
  have c : Continuous fun r => p.k (r-τ) := p.ck.comp (continuous_id.sub continuous_const)
  change (∫ r in s..t, p.k (r-τ) + p.J r) + _ - _ = _
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (p.cj.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right]
  unfold historyK
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (p.ck.intervalIntegrable (s-τ) (t-τ)) (p.ck.intervalIntegrable (t-τ) t) (μ := volume),
    intervalIntegral.integral_add_adjacent_intervals
      (p.ck.intervalIntegrable (s-τ) s) (p.ck.intervalIntegrable s t) (μ := volume)]

theorem climb {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E) :
    p.h.up t+p.f.up t-(p.h.up s+p.f.up s) ≤ 3.312028*(t-s) := by
  have a := mul_le_mul_of_nonneg_right p.count (sub_nonneg.mpr st)
  unfold Tap.up
  rw [p.zero ⟨s0.trans st,te⟩,p.zero ⟨s0,st.trans te⟩]
  linarith [p.head s t s0 st te,p.far s t s0 st te,(p.h.draw_bounds s0 st te).1,
    (p.f.draw_bounds s0 st te).1,(abs_le.mp (p.noise s t s0 st te)).2,(p.range st).2]

theorem noBoost {t : ℝ} (ht : t ∈ Icc 0 E) (hi : 1.01 ≤ p.h.lo t) : p.J t = 0 := by
  apply off
  rcases le_total 0 (t-τ) with r|r
  · by_contra! bad
    let s := t-τ
    have st : s ≤ t := by unfold s; linarith [p.delay.1]
    have hs : s ∈ Icc 0 E := ⟨r,st.trans ht.2⟩
    have h := p.hc
    have b : p.h.lo s ≤ 0.89 := (p.h.sandwich h hs).1.trans bad.le
    have x : 0.12*c ≤ p.h.up t - p.h.up s := by
      have g := (p.h.slope (p.h.lo s) (p.h.lo t) (by linarith)).1
      rw [p.h.el,p.h.el] at g
      unfold Tap.up
      linarith [mul_le_mul_of_nonneg_left (show 0.12 ≤ p.h.lo t-p.h.lo s by linarith) p.cp0.le]
    obtain ⟨g,l,m⟩ := p.coarse
    have y := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (p.h.sandwich h hs).2.1)
    have z : 70*(p.f.hi t - p.f.lo t) ≤ p.f.B := by
      have a := (p.f.sandwich h ht).1.trans (p.f.sandwich h ht).2.1
      have v := (p.f.slope _ _ a).1
      rw [p.f.eh,p.f.el,p.zero ht] at v
      unfold Tap.B
      linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr a),p.f.residual.et,
        p.f.counts,Nat.cast_nonneg (α := ℝ) p.f.m]
    have d : p.f.lo s - p.f.lo t ≤ 0.0494 := by
      change p.h.v s < 0.89 at bad
      linarith [p.forward ht,p.backward hs,(p.h.sandwich h hs).2.2.2,
        (p.f.sandwich h ht).2.2.1]
    have u : p.f.up s - p.f.up t ≤ 1.035*c*0.0494 := by
      unfold Tap.up
      rw [← p.f.el,← p.f.el]
      rcases le_total (p.f.lo t) (p.f.lo s) with a|a
      · linarith [(p.f.slope _ _ a).2,mul_le_mul_of_nonneg_left d p.cp0.le]
      · linarith [(p.f.slope _ _ a).1,mul_nonneg p.cp0.le (sub_nonneg.mpr a)]
    have v := p.climb (s := s) r st ht.2
    have e : t-s ≤ 1 := by unfold s; linarith [p.delay.2]
    have ee : 4.82097 ≤ 0.12*c-1.035*c*0.0494 := by linarith only [h]
    have lb : 4.82097 ≤ p.h.up t + p.f.up t - (p.h.up s + p.f.up s) := by linarith only [ee,x,u]
    have ub : 4.82097 ≤ (3.312028:ℝ)*(t-s) := lb.trans v
    exact (not_le_of_gt (show (3.312028:ℝ)*1 < 4.82097 by norm_num))
      (ub.trans (mul_le_mul_of_nonneg_left e (by norm_num)))
  · rcases r.eq_or_lt with h|h
    · rw [h]; linarith [p.h.entry.1]
    · exact (p.history _ ⟨by linarith [ht.1,p.delay.2],h⟩).le
end Path
end Delay
