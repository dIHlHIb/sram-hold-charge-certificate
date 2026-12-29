import Steps
noncomputable section
open Set MeasureTheory
namespace Delay.Path
set_option maxHeartbeats 1000000
variable {c R E D τ : ℝ} (p : Path c R E D τ)
def tailZ := max 0 (p.K+p.F+81.25*p.M/280)
def tail := (p.tailZ+c*R*p.H)/u

theorem late_bound : p.tail + p.B < 0.0393*c := by
  have m := p.m4
  have n := Nat.cast_nonneg (α := ℝ) p.h.m
  have a := p.hc
  have b := mul_le_mul_of_nonneg_left p.rm p.cp0.le
  have r := mul_pos p.cp0 p.hr
  have h : c*R*p.H ≤ c*0.020*0.062028 := by
    unfold H; linarith [mul_nonneg r.le n]
  have g : 1.035*p.G + p.H ≤ 2.12 := by unfold G H; linarith
  have e : 1.035*(c*R*p.G)+c*R*p.H ≤
      1.4*(1.035*p.G + p.H) + (c-70)*0.020*2.12 := by
    have f : 0 ≤ 1.035*p.G+p.H := by unfold G H; linarith
    linarith [mul_le_mul_of_nonneg_right b f,
      mul_le_mul_of_nonneg_left g (sub_nonneg.mpr a)]
  have l := le_max_left (1:ℝ) (p.h.m:ℝ)
  have j := le_max_right (1:ℝ) (p.h.m:ℝ)
  unfold tail tailZ K M
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ upos]
  rcases le_total (0.009*c) (c*R*p.G) with y|y
  · rw [max_eq_right y,← lt_sub_iff_add_lt,max_lt_iff]
    unfold H G at e
    unfold u F H G B B'
    unfold H at h
    constructor <;> linarith
  · rw [max_eq_left y,← lt_sub_iff_add_lt,max_lt_iff]
    unfold u F H B B'
    unfold H at h
    constructor <;> linarith

variable {p} {s t : ℝ}
theorem lateZ (w : p.Exc s t) {r : ℝ} (h : s+1 ≤ r) (rt : r ≤ t) : p.Z r ≤ p.tailZ := by
  have sr : s ≤ s+1 := by linarith
  have ts := h.trans rt
  have j := (p.rates w.low (by linarith [w.start] : 10 ≤ s) sr
    (ts.trans w.td) (ts.trans w.te)).1
  let a := -(81.25/140)*p.M
  let b := 81.25/140*(p.K-p.Z s+p.M*(1+s))
  have cf : Continuous fun x => a*x+b := by fun_prop
  have e : (∫ x in s..s+1, p.J x) ≤ ∫ x in s..s+1, (a*x+b) := by
    apply intervalIntegral.integral_mono_on sr (p.cj.intervalIntegrable _ _)
      (cf.intervalIntegrable _ _)
    intro x hx
    have m := (le_min_iff.mp (le_min_iff.mp (p.seven w ⟨hx.1,hx.2.trans ts⟩ hx.2)).2).1
    unfold a b
    linarith
  rw [affine_area] at e
  unfold a b at e
  have g := (p.rates w.low (by linarith [w.start] : 10 ≤ s+1) h
    (rt.trans w.td) (rt.trans w.te)).1
  have z := const_bound (w := 0) h (p.cj.intervalIntegrable _ _)
    (fun x hx => (p.older w ⟨sr.trans hx.1,hx.2.trans rt⟩ (by linarith [hx.1,p.delay.2])).le)
  have f : p.F ≤ 0 := by unfold F; linarith [le_max_left (1:ℝ) (p.h.m:ℝ)]
  refine le_trans ?_ (le_max_right _ _)
  linarith [mul_nonpos_of_nonpos_of_nonneg f (sub_nonneg.mpr h),p.atStart w]

theorem excursion (w : p.Exc s t) {b : Box} (h : p.Covers s b)
    (early : b.X p.M p.F p.H 24 + p.B < 0.0393*c) : p.h.v t < 0.9293 := by
  let X := max (b.X p.M p.F p.H 24) p.tail
  have eq : time s 24 = s+1 := by norm_num [time]
  have x : X + p.B < 0.0393*c := by
    unfold X; rw [← lt_sub_iff_add_lt,max_lt_iff]; constructor <;> linarith [p.late_bound]
  have q := (enclose w h 24 le_rfl).2
  rw [eq] at q
  apply p.voltage ⟨by linarith [w.start,w.st],w.te⟩ ⟨by linarith [w.start,w.st],w.td⟩ _ x
  rcases le_total t (s+1) with ht|ht
  · exact (q t ⟨w.st,le_rfl⟩ ht).trans (le_max_left _ _)
  have sp : s ≤ s+1 := by linarith
  apply fixed w sp ht le_rfl (W := p.tailZ) (j := 0) (le_max_left _ _) _
    ((q (s+1) ⟨sp,ht⟩ le_rfl).trans (le_max_left _ _))
  · have l : p.tail ≤ X := le_max_right _ _
    unfold tail at l
    rw [div_le_iff₀ upos] at l
    linarith
  · exact fun r hr => ⟨lateZ w hr.1 hr.2,(p.older w ⟨sp.trans hr.1,hr.2⟩
      (by linarith [p.delay.2,hr.1])).le⟩
#print axioms excursion
end Delay.Path
