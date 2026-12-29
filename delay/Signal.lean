import Window
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 800000

theorem Low.signal_draw {E D t : ℝ} {v : ℝ → ℝ} (p : Low v E D) (tl : 12 ≤ t)
    (te : t ≤ E) (td : t ≤ D) :
    0.52875*(t-12) - 0.842 ≤ ∫ r in (12:ℝ)..t, p.I r := by
  have i := p.integrable 12 t
  have j := (p.L.integrable 12 t).const_mul (0.522:ℝ)
  have e := const_floor tl (i.sub j) (fun r hr =>
    p.signal r ⟨by linarith [hr.1],hr.2.trans td⟩)
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_const_mul] at e
  have b := (abs_le.mp (p.L.balance 12 t (by norm_num) tl te)).2
  linarith [(p.span t ⟨by linarith,td⟩).1,(p.span 12 ⟨by norm_num,tl.trans td⟩).2,
    (p.L.hist t ⟨by linarith,te⟩).2,(p.L.hist 12 ⟨by norm_num,tl.trans te⟩).1]

theorem Tap.signal_draw {c E D a t : ℝ} (p : Tap c E D a) (tl : 12 ≤ t) (te : t ≤ E)
    (td : t ≤ D) : p.m*(0.52875*(t-12)-0.842) - 0.000507*p.k*(t-12) ≤ p.draw 12 t := by
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => (p.low i).signal_draw tl te td
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have n := const_floor tl (p.intRest 12 t) (fun r hr =>
    (p.deviceRest r ⟨by linarith [hr.1],hr.2.trans te⟩).1)
  unfold draw
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.m) (sub_nonneg.mpr tl)]

theorem Tap.discharge {c E D a t : ℝ} (p : Tap c E D a) (hc : 70 ≤ c)
    (tl : 12 ≤ t) (td : t ≤ D) {w : ℝ} (wn : 0 ≤ w) (changeV : p.v 12-p.v t ≤ w) :
    p.P 12-p.P t ≤ 82.6*w+0.00016+0.166*p.k := by
  have e := (p.residual.sample 12 ⟨by norm_num,tl.trans td⟩).2
  have n := (p.residual.sample t ⟨by linarith,td⟩).1
  have m := p.counts
  have h := p.residual.ep
  have f := Nat.cast_nonneg (α := ℝ) p.m
  rcases le_total (p.v t) (p.v 12) with l|l
  · linarith [p.topSlope _ _ l]
  · linarith [(p.slope _ _ l).1,mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr l)]

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
theorem loss (low : p.hasLow) {t : ℝ} (ht : t ∈ Icc 80 D) (te : t ≤ E)
    (on : ∀ r ∈ Icc 11 t, 0 < p.Q r) :
    30.795 < p.h.P 12-p.h.P t+(p.f.P 12-p.f.P t) := by
  have a := ht.1
  have b : 12 ≤ t := by linarith
  have x := p.h.signal_draw b te ht.2
  have y := p.f.signal_draw b te ht.2
  have u := (abs_le.mp (p.noise 12 t (by norm_num) b te)).2
  have k := mul_le_mul_of_nonneg_right p.count (sub_nonneg.mpr b)
  unfold hasLow at low
  have l := mul_le_mul_of_nonneg_right low
    (show 0 ≤ 0.52875*(t-12)-0.842 by linarith)
  have j : drive p.h.v τ 12 t ≤ 0.05*(t-12) := by
    apply const_bound b (p.supply.intervalIntegrable _ _)
    intro r hr
    have f : r-τ ∈ Icc 11 t := ⟨by linarith [p.delay.2,hr.1],by linarith [p.delay.1,hr.2]⟩
    have g := (p.head_floor ⟨by linarith [f.1],f.2.trans te⟩
      ⟨by linarith [f.1],f.2.trans ht.2⟩ (on _ f).le).1
    change small _ + boost _ ≤ _
    rw [off g,add_zero]
    exact (small_range _).2
  linarith [p.head 12 t (by norm_num) b te,p.far 12 t (by norm_num) b te,
    (p.h.hist 12 ⟨by norm_num,b.trans te⟩).1,(p.h.hist t ⟨by linarith,te⟩).2]
end Path
end Delay
