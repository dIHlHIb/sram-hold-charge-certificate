import Upper
noncomputable section
open Set MeasureTheory
namespace Delay.Path
set_option maxHeartbeats 1000000
variable {c R E D τ : ℝ} (p : Path c R E D τ)
theorem swap (s t : ℝ) :
    (∫ r in s..t, diff p.h.drop p.f.drop R r) = -wire p.h.v p.f.v R s t := by
  unfold wire
  rw [← intervalIntegral.integral_neg]
  congr 1; funext r; unfold diff Tap.drop; ring

theorem activate {Y T v : ℝ} (a : 0.008 ≤ T) (x : Y ≤ p.h.curve v - p.h.curve T)
    (y : -0.001 ≤ Y) : 0.0079 ≤ v := by
  by_contra! n
  have e : v ≤ T := by linarith only [a,n]
  have f := (p.h.slopeDrop v T e).1
  linarith only [f,x,y,a,n,mul_le_mul_of_nonneg_right p.hc (sub_nonneg.mpr e)]

theorem allHigh (mh : p.h.m = 0) (mf : p.f.m = 0) {t : ℝ} (ht : t ∈ Icc 0 E)
    (td : t ∈ Icc 80 D) : 0.970493 < p.h.v t := by
  let q := p.hi
  let T := q.T c R
  let U := T+q.w c R
  let y := fun r => p.h.raw r+p.minus r-p.h.curve T
  let z := fun r => p.f.raw r+0-p.f.curve U
  have a : 0.008 ≤ T := le_max_left _ _
  have b : 0.0045 ≤ U := by
    unfold U T Test.T
    linarith [le_max_right (0.008:ℝ) (0.0045-q.w c R)]
  obtain ⟨⟨bn,ln,sum⟩,limit⟩ := p.high_limits
  have one : ∀ r ∈ Icc 0 t, Band c q.B p.h.curve (p.h.drop r) T (y r) := by
    intro r hr
    apply p.h.highBand ⟨hr.1,hr.2.trans ht.2⟩ mh (p.minus_range r).2
    simp only [q,hi,high]
    linarith [(p.minus_range r).1]
  have two : ∀ r ∈ Icc 0 t, Band c q.L p.f.curve (p.f.drop r) U (z r) := by
    intro r hr
    apply p.f.highBand ⟨hr.1,hr.2.trans ht.2⟩ mf le_rfl
    simp only [q,hi,high]
    linarith
  have cy : Continuous y := (p.h.cr.add (p.cm.neg.sub continuous_const)).sub continuous_const
  have cz : Continuous z := (p.f.cr.add continuous_const).sub continuous_const
  have g : y t < q.d ∧ z t < q.d := by
    refine pair (R := R) (T := fun _ => T) p.cp0 p.hr bn ln sum ht.1
      p.h.slopeDrop p.f.slopeDrop p.h.cd p.f.cd cy cz one two
      (by change p.h.drop 0 ≤ T; unfold Tap.drop; linarith [p.h.entry.1])
      (show p.f.drop 0 ≤ U from le_trans (show p.f.drop 0 ≤ 0.0045 by unfold Tap.drop; linarith only [p.f.entry.1]) b) ?_ ?_
    · intro s r s0 sr rt on
      have e := rt.trans ht.2
      have u := const_floor (w := 0) sr (p.cj.intervalIntegrable _ _)
        (fun _ _ => (boost_range _).1)
      have k := const_floor (w := 0.0395) sr (p.ck.intervalIntegrable _ _) (by
        intro v hv
        have x := (one v ⟨s0.trans hv.1,hv.2.trans rt⟩).hi
        have h := p.activate a x (on v hv)
        unfold Tap.drop at h
        exact le_trans (le_min (by norm_num) (by linarith)) (le_max_right _ _))
      rw [p.swap]
      change y r-y s ≤ q.i*(r-s) - -wire p.h.v p.f.v R s r
      simp only [y,minus,Tap.raw,q,hi,high]
      linarith [p.moved s r,p.head s r s0 sr e,p.h.highDraw s0 sr e mh,
        (abs_le.mp (p.noise s r s0 sr e)).1]
    · intro s r s0 sr rt
      have e := rt.trans ht.2
      rw [p.swap]
      change z r-z s ≤ q.j*(r-s) + -wire p.h.v p.f.v R s r
      simp only [z,Tap.raw,q,hi,high]
      rw [p.zero ⟨s0.trans sr,e⟩,p.zero ⟨s0,sr.trans e⟩]
      linarith [p.far s r s0 sr e,p.f.highDraw s0 sr e mf]
  have dp : 0 < q.d := by change 0 < level p.hi.B p.hi.L; unfold level; positivity
  have read : Band c (0.20016+0.103*p.h.k) p.h.curve (p.h.drop t) T (y t) := by
    refine ⟨?_,(one t ⟨ht.1,le_rfl⟩).hi⟩
    have l := (p.h.residual.sample t ⟨by linarith [td.1],td.2⟩).2
    have n : (p.h.m:ℝ) = 0 := by exact_mod_cast mh
    unfold y Tap.raw Tap.curve Tap.drop
    rw [sub_sub_cancel]
    linarith [p.h.residual.ep,(p.minus_range t).1,(p.h.hist t ht).2]
  have e := read.read p.cp0 p.h.slopeDrop g.1 (by positivity) dp
  have f := lt_of_mul_lt_mul_left (e.trans limit) p.cp0.le
  unfold Tap.drop at f
  linarith
#print axioms allHigh
end Delay.Path
