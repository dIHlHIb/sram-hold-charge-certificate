import Model
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 800000
/-- A secant proof of the inverse-slope comparison over a whole excursion. -/
theorem gap {c E D R a b α β d : ℝ} (p : Tap c E D a) (q : Tap c E D b)
    (hc : 70 ≤ c) (hr : 0 < R) (init : 0.009 ≤ d)
    (one : R*(1.035*α + β) ≤ 2.035*d) (two : R*(α + 1.035*β) ≤ 2.035*d)
    (law : ∀ s t, 0 ≤ s → s ≤ t → t ≤ E →
      p.H (p.lo t) - p.H (p.lo s) ≤ α*(t-s) - wire p.v q.v R s t ∧
      β*(-(t-s)) + wire p.v q.v R s t ≤ q.H (q.hi t) - q.H (q.hi s))
    {t : ℝ} (ht : t ∈ Icc 0 E) : p.lo t - q.hi t ≤ d := by
  by_contra! fail
  have z : (0:ℝ) ∈ Icc 0 E := ⟨le_rfl,ht.1.trans ht.2⟩
  have start : p.lo 0 - q.hi 0 ≤ d := by
    linarith [(p.sandwich hc z).1, (q.sandwich hc z).2.1,p.entry.2,q.entry.1]
  obtain ⟨s,hs,e,up⟩ := last_le (p.cl.sub q.ch) ht.1 start fail.le
  have cw : Continuous fun t => (p.v t - q.v t)/R :=
    (p.cv.sub q.cv).div_const R
  have w : d/R*(t-s) ≤ wire p.v q.v R s t := by
    apply const_floor hs.2 (cw.intervalIntegrable _ _)
    intro r h
    have m : r ∈ Icc 0 E := ⟨hs.1.trans h.1,h.2.trans ht.2⟩
    exact div_le_div_of_nonneg_right
      ((up r h).trans (sub_le_sub (p.sandwich hc m).1 (q.sandwich hc m).2.1)) hr.le
  have g₁ : (1.035*α + β)*(t-s) ≤ 2.035 * wire p.v q.v R s t := by
    have f : 1.035*α + β ≤ 2.035*(d/R) := by
      rw [← mul_div_assoc,le_div_iff₀ hr,mul_comm]; exact one
    linarith [mul_le_mul_of_nonneg_right f (sub_nonneg.mpr hs.2)]
  have g₂ : (α + 1.035*β)*(t-s) ≤ 2.035 * wire p.v q.v R s t := by
    have f : α + 1.035*β ≤ 2.035*(d/R) := by
      rw [← mul_div_assoc,le_div_iff₀ hr,mul_comm]; exact two
    linarith [mul_le_mul_of_nonneg_right f (sub_nonneg.mpr hs.2)]
  obtain ⟨x,y⟩ := law s t hs.1 hs.2 ht.2
  have g : c*(q.hi t - q.hi s) < c*(p.lo t - p.lo s) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  rcases le_total (p.lo s) (p.lo t) with h|h
  · have l := (p.slope _ _ h).1
    rcases le_total (q.hi s) (q.hi t) with k|k
    · linarith only [g,g₁,x,y,l,(q.slope _ _ k).2]
    · linarith only [g,g₂,g₁,x,y,l,(q.slope _ _ k).1]
  · have k : q.hi t ≤ q.hi s := by linarith
    linarith only [g,g₂,x,y,(p.slope _ _ h).2,(q.slope _ _ k).1]

def lim (a b : ℝ) :=
  max 0.009 (max (0.020*(1.035*a+b)/2.035) (0.020*(a+1.035*b)/2.035))
theorem lim_spec {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : R ≤ 0.020) :
    0.009 ≤ lim a b ∧ R*(1.035*a+b) ≤ 2.035*lim a b ∧ R*(a+1.035*b) ≤ 2.035*lim a b := by
  unfold lim
  refine ⟨le_max_left _ _,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    rw [mul_comm (2.035:ℝ),← div_le_iff₀ (by norm_num)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    rw [mul_comm (2.035:ℝ),← div_le_iff₀ (by norm_num)]
    exact (le_max_right _ _).trans (le_max_right _ _)

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
def d₁ := lim (3.31+0.000507*p.h.k) (peak p.f.k)
def d₀ := lim (0.000507*p.f.k) (peak p.h.k+0.06)

theorem forward {t : ℝ} (ht : t ∈ Icc 0 E) : p.h.lo t - p.f.hi t ≤ p.d₁ := by
  have l := lim_spec (a := 3.31+0.000507*p.h.k) (b := peak p.f.k)
    (by positivity) (by unfold peak; have := Nat.cast_nonneg (α := ℝ) p.f.k; linarith) p.rm
  refine gap p.h p.f p.hc p.hr l.1 l.2.1 l.2.2 ?_ ht
  intro s t s0 st te
  rw [p.h.el,p.h.el,p.f.eh,p.f.eh,p.zero ⟨s0.trans st,te⟩,p.zero ⟨s0,st.trans te⟩]
  constructor
  · linarith [(p.h.draw_bounds s0 st te).1,p.head s t s0 st te,(p.range st).2,
      (abs_le.mp (p.noise s t s0 st te)).2]
  · linarith [(p.f.draw_bounds s0 st te).2.1,p.far s t s0 st te]

theorem reverse {t d j : ℝ} (ht : t ∈ Icc 0 E)
    (init : 0.009 ≤ d) (one : R*(1.035*(0.000507*p.f.k)+(j+0.06)) ≤ 2.035*d)
    (two : R*((0.000507*p.f.k)+1.035*(j+0.06)) ≤ 2.035*d)
    (draw : ∀ s t, 0 ≤ s → s ≤ t → t ≤ E → p.h.draw s t ≤ j*(t-s)) :
    p.f.lo t - p.h.hi t ≤ d := by
  refine gap p.f p.h p.hc p.hr init one two ?_ ht
  intro s t s0 st te
  rw [p.f.el,p.f.el,p.h.eh,p.h.eh,p.zero ⟨s0.trans st,te⟩,p.zero ⟨s0,st.trans te⟩]
  have sw : wire p.f.v p.h.v R s t = -wire p.h.v p.f.v R s t := by
    unfold wire
    rw [← intervalIntegral.integral_neg]
    congr 1; funext r; ring
  rw [sw]
  constructor
  · linarith [(p.f.draw_bounds s0 st te).1,p.far s t s0 st te]
  · linarith [draw s t s0 st te,p.head s t s0 st te,(p.range st).1,
      (abs_le.mp (p.noise s t s0 st te)).1]

theorem backward {t : ℝ} (ht : t ∈ Icc 0 E) : p.f.lo t - p.h.hi t ≤ p.d₀ := by
  have l := lim_spec (a := 0.000507*p.f.k) (b := peak p.h.k+0.06)
    (by positivity) (by unfold peak; have := Nat.cast_nonneg (α := ℝ) p.h.k; linarith) p.rm
  exact p.reverse ht l.1 l.2.1 l.2.2 (fun _ _ s0 st te => (p.h.draw_bounds s0 st te).2.1)

def G : ℝ := 0.509*(1.335178*p.h.m + 0.077)
def dStar := max 0.009 (R*p.G)
theorem refined {t : ℝ} (ht : t ∈ Icc 0 E) : p.f.lo t - p.h.hi t ≤ p.dStar := by
  have a := p.count
  have b := p.h.counts
  have n := Nat.cast_nonneg (α := ℝ) p.h.m
  have f := Nat.cast_nonneg (α := ℝ) p.f.k
  have w : R*p.G ≤ p.dStar := le_max_right _ _
  refine p.reverse (j := 1.335178*p.h.m + (36-(p.h.m:ℝ))*0.000402) ht
    (le_max_left _ _) ?_ ?_ (fun _ _ s0 st te => (p.h.draw_bounds s0 st te).2.2)
  all_goals
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2.035))
    rw [mul_left_comm (2.035:ℝ)]
    apply mul_le_mul_of_nonneg_left _ p.hr.le
    unfold G
    linarith
end Path
end Delay
