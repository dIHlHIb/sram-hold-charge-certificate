import Shift
import Limits
noncomputable section
open Set MeasureTheory
namespace Delay.Path
set_option maxHeartbeats 1000000
variable {c R E D τ : ℝ} (p : Path c R E D τ)
def plus (t : ℝ) := p.historyK t - 0.05*τ
def minus (t : ℝ) := -p.historyK t - 0.05*τ
theorem plus_range (t : ℝ) : p.plus t ∈ Icc (-0.10) 0 := by
  unfold plus; constructor <;> linarith [(p.hk t).1,(p.hk t).2,p.delay.2]
theorem minus_range (t : ℝ) : p.minus t ∈ Icc (-0.10) 0 := by
  unfold minus; constructor <;> linarith [(p.hk t).1,(p.hk t).2,p.delay.2]

theorem upper {t : ℝ} (ht : t ∈ Icc 0 E) : p.h.v t < 1.053636 ∧ p.f.v t < 1.053636 := by
  let q := p.rise
  let T := q.A c R
  let U := T+q.w c R
  let y := fun r => p.h.up r + p.plus r - p.h.H T
  let z := fun r => p.f.up r + 0 - p.f.H U
  have a : 1.0101 ≤ T := le_add_of_nonneg_right (le_max_left _ _)
  have b : 1.0101 ≤ U := by
    unfold U T Test.A
    linarith [le_max_right (0:ℝ) (-q.w c R)]
  obtain ⟨⟨bn,ln,sum⟩,limit,limit'⟩ := p.rise_limits
  have one : ∀ r ∈ Icc 0 t, Band c q.B p.h.H (p.h.v r) T (y r) := by
    intro r hr
    apply p.h.riseBand ⟨hr.1,hr.2.trans ht.2⟩ (p.plus_range r).2
    simp only [q,rise,over,Tap.B]
    linarith [(p.plus_range r).1]
  have two : ∀ r ∈ Icc 0 t, Band c q.L p.f.H (p.f.v r) U (z r) := by
    intro r hr
    apply p.f.riseBand ⟨hr.1,hr.2.trans ht.2⟩ le_rfl
    simp only [q,rise,over,Tap.B]
    linarith
  have cy : Continuous y := (p.h.cu.add (p.cm.sub continuous_const)).sub continuous_const
  have cz : Continuous z := (p.f.cu.add continuous_const).sub continuous_const
  have g : y t < q.d ∧ z t < q.d := by
    refine pair (R := R) (T := fun _ => T) p.cp0 p.hr bn ln sum ht.1 p.h.slope p.f.slope
      p.h.cv p.f.cv cy cz one two (p.h.entry.2.trans (by linarith))
      (p.f.entry.2.trans (show _ ≤ U by linarith)) ?_ ?_
    · intro s r s0 sr rt on
      have e := rt.trans ht.2
      have hi : ∀ v ∈ Icc s r, 1.01 ≤ p.h.lo v := by
        intro v hv
        by_contra! f
        have x := on v hv
        unfold y Tap.up at x
        rw [← p.h.el] at x
        have k := (p.h.slope (p.h.lo v) T (by linarith)).1
        linarith [mul_le_mul_of_nonneg_right p.hc
          (show 0 ≤ T-p.h.lo v by linarith),(p.plus_range v).2]
      have u := const_bound (w := 0) sr (p.cj.intervalIntegrable _ _) (fun v hv =>
        (p.noBoost ⟨s0.trans hv.1,hv.2.trans e⟩ (hi v hv)).le)
      have k := const_bound (w := -0.040) sr (p.ck.intervalIntegrable _ _) (by
        intro v hv
        have x := (hi v hv).trans (p.h.sandwich p.hc ⟨s0.trans hv.1,hv.2.trans e⟩).1
        exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith)))
      change y r-y s ≤ q.i*(r-s) - wire p.h.v p.f.v R s r
      simp only [y,plus,Tap.up,q,rise,over]
      linarith [p.moved s r,p.head s r s0 sr e,(p.h.draw_bounds s0 sr e).1,
        (abs_le.mp (p.noise s r s0 sr e)).2]
    · intro s r s0 sr rt
      have e := rt.trans ht.2
      change z r-z s ≤ q.j*(r-s) + wire p.h.v p.f.v R s r
      simp only [z,Tap.up,q,rise,over]
      rw [p.zero ⟨s0.trans sr,e⟩,p.zero ⟨s0,sr.trans e⟩]
      linarith [p.far s r s0 sr e,(p.f.draw_bounds s0 sr e).1]
  have dp : 0 < q.d := by change 0 < level p.rise.B p.rise.L; unfold level; positivity
  have v₀ := (one t ⟨ht.1,le_rfl⟩).read p.cp0 p.h.slope g.1 bn.le dp
  have v₁ := (two t ⟨ht.1,le_rfl⟩).read p.cp0 p.f.slope g.2 ln.le dp
  exact ⟨lt_of_mul_lt_mul_left (v₀.trans limit) p.cp0.le,
    lt_of_mul_lt_mul_left (v₁.trans limit') p.cp0.le⟩
#print axioms upper
end Delay.Path
