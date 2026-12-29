import Lower
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 800000

def small (v : ℝ) := max (-0.05) (min 0.05 (5*(1-v)))
def boost (v : ℝ) := max 0 (min 3.25 (81.25*(0.89-v)))
theorem small_cont : Continuous small := by unfold small; fun_prop
theorem boost_cont : Continuous boost := by unfold boost; fun_prop
theorem small_range (v : ℝ) : small v ∈ Icc (-0.05) 0.05 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem boost_range (v : ℝ) : boost v ∈ Icc 0 3.25 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem off {v : ℝ} (h : 0.89 ≤ v) : boost v = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

namespace Tap
variable {c E D a : ℝ} (p : Tap c E D a)
theorem plateau_draw {s t : ℝ} (s0 : 10 ≤ s) (st : s ≤ t) (te : t ≤ E) (td : t ≤ D) :
    (0.201355*p.m - 0.000507*p.k)*(t-s) ≤ p.draw s t := by
  have w : ∀ r ∈ Icc s t, r ∈ Icc 0 E := fun _ hr => ⟨by linarith [hr.1],hr.2.trans te⟩
  have n := const_floor st (p.intRest s t) (fun r hr => (p.deviceRest r (w r hr)).1)
  have l := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    const_floor st ((p.low i).integrable s t) (fun r hr =>
      (p.low i).plateau r ⟨s0.trans hr.1,hr.2.trans td⟩)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  unfold draw
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.m) (sub_nonneg.mpr st)]
end Tap

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
def B : ℝ := 0.10016 + 0.166*p.h.m + 0.103*(4-(p.h.m:ℝ))
def B' : ℝ := 0.00016 + 0.452*(4-(p.h.m:ℝ))
def K := 1.035*(max (0.009*c) (c*R*p.G) + p.B + 0.10) + p.B'
def H : ℝ := 0.062028-0.201355*p.h.m
def F : ℝ := 0.062028-0.201355*max 1 (p.h.m:ℝ)
def M := 3.25+p.F
def N := 3.25+p.H+max (0.009*c/(c*R)) p.G + (p.B+p.B')/(c*R)
def Q (t : ℝ) := p.h.P t - p.h.residual.plat - p.h.A t - p.h.H 0.89
def Z (t : ℝ) := p.Q t + p.f.H (p.f.hi t) - p.f.H 0.89
def J (t : ℝ) := boost (p.h.v (t-τ))
def hasLow := 1 ≤ (p.h.m:ℝ)+p.f.m

theorem cq : Continuous p.Q :=
  ((p.h.cp.sub continuous_const).sub p.h.ca).sub continuous_const
theorem cj : Continuous p.J := boost_cont.comp (p.h.cv.comp (continuous_id.sub continuous_const))
theorem m4 : (p.h.m : ℝ) ≤ 4 := by linarith [p.h.counts,p.count,Nat.cast_nonneg (α := ℝ) p.f.k]
theorem mpos : 0 < p.M := by
  have n : max 1 (p.h.m:ℝ) ≤ 4 := max_le (by norm_num) p.m4
  unfold M F
  linarith
include p in
theorem cp0 : 0 < c := by linarith [p.hc]
theorem bp : 0 ≤ p.B := by
  have n := Nat.cast_nonneg (α := ℝ) p.h.m
  unfold B
  linarith
theorem br : p.f.B ≤ p.B' := by
  unfold B' Tap.B
  linarith [p.count,p.h.counts]
theorem widthQ {t : ℝ} (te : t ∈ Icc 0 E) (td : t ∈ Icc 10 D) :
    p.Q t ≤ p.h.H (p.h.v t) - p.h.H 0.89 ∧
    p.h.H (p.h.v t) - p.h.H 0.89 ≤ p.Q t + p.B ∧
    p.h.H (p.h.hi t) - p.h.H 0.89 ≤ p.Q t + p.B + 0.10 ∧
    c*(p.h.hi t - p.h.v t) ≤ p.B := by
  have m : p.h.residual.plat - p.h.residual.e + 0.10 ≤ p.B := by
    unfold B
    linarith [p.h.residual.ep,p.count,Nat.cast_nonneg (α := ℝ) p.f.k,
      Nat.cast_nonneg (α := ℝ) p.h.m]
  obtain ⟨l,u⟩ := p.h.residual.sample t td
  obtain ⟨n,w⟩ := p.h.hist t te
  have e := p.h.eh t
  have a := (p.h.slope _ _ (p.h.sandwich p.hc te).2.1).1
  unfold Q
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The two occurrences of A enter in opposite directions in Q and H(hi). -/
theorem six {t v : ℝ} (te : t ∈ Icc 0 E) (td : t ∈ Icc 10 D) (nv : 0 ≤ v)
    (old : p.Q t ≤ p.h.H (0.89-v) - p.h.H 0.89) :
    p.Q t ≤ -(c*v) ∧ p.Z t ≤ p.K - 2*c*v := by
  have cp := p.cp0
  have q : p.Q t ≤ -(c*v) := by
    linarith [(p.h.slope (0.89-v) 0.89 (by linarith)).1]
  have a : c*(p.h.hi t-(0.89-v)) ≤ p.B + 0.10 := by
    rcases le_total (p.h.hi t) (0.89-v) with e|e
    · linarith [mul_nonpos_of_nonneg_of_nonpos cp.le (sub_nonpos.mpr e),p.bp]
    · linarith [(p.widthQ te td).2.2.1,(p.h.slope _ _ e).1]
  have d : c*p.dStar = max (0.009*c) (c*R*p.G) := by
    unfold dStar
    rw [mul_max_of_nonneg _ _ cp.le,mul_comm c 0.009,mul_assoc]
  have l : c*(p.f.lo t-(0.89-v)) ≤ c*p.dStar + p.B + 0.10 := by
    linarith [mul_le_mul_of_nonneg_left (p.refined te) cp.le]
  have m : 0 ≤ c*p.dStar := mul_nonneg cp.le ((show (0:ℝ) ≤ 0.009 by norm_num).trans
    (le_max_left _ _))
  have f : p.f.H (p.f.lo t) - p.f.H (0.89-v) ≤ 1.035*(c*p.dStar+p.B+0.10) := by
    rcases le_total (p.f.lo t) (0.89-v) with e|e
    · linarith [(p.f.slope _ _ e).1,mul_nonneg cp.le (sub_nonneg.mpr e),p.bp]
    · linarith [(p.f.slope _ _ e).2]
  have w : p.f.H (p.f.hi t) - p.f.H (p.f.lo t) ≤ p.B' := by
    rw [p.f.eh,p.f.el,p.zero te]
    have b := p.br
    unfold Tap.B at b
    linarith [p.f.residual.et,p.f.counts,Nat.cast_nonneg (α := ℝ) p.f.m]
  refine ⟨q,?_⟩
  unfold Z K
  rw [← d]
  linarith [(p.f.slope (0.89-v) 0.89 (by linarith)).1]

theorem supplyQ {s t : ℝ} (st : s ≤ t) :
    drive p.h.v τ s t ≤ 0.05*(t-s) + ∫ r in s..t, p.J r := by
  have ck : Continuous fun r => small (p.h.v (r-τ)) :=
    small_cont.comp (p.h.cv.comp (continuous_id.sub continuous_const))
  change (∫ r in s..t, small (p.h.v (r-τ)) + p.J r) ≤ _
  rw [intervalIntegral.integral_add (ck.intervalIntegrable _ _) (p.cj.intervalIntegrable _ _)]
  exact add_le_add (const_bound st (ck.intervalIntegrable _ _)
    (fun _ _ => (small_range _).2)) le_rfl

theorem rates (low : p.hasLow) {s t : ℝ} (s0 : 10 ≤ s) (st : s ≤ t)
    (td : t ≤ D) (te : t ≤ E) :
    p.Z t - p.Z s ≤ p.F*(t-s) + (∫ r in s..t, p.J r) ∧
    p.Q t - p.Q s ≤ p.H*(t-s) + (∫ r in s..t, p.J r) - wire p.h.v p.f.v R s t := by
  have sn : 0 ≤ s := by linarith
  have a := p.h.plateau_draw s0 st te td
  have b := p.f.plateau_draw s0 st te td
  have u := (abs_le.mp (p.noise s t sn st te)).2
  have v := p.supplyQ st
  have h := p.head s t sn st te
  have f := p.far s t sn st te
  have k := mul_le_mul_of_nonneg_right p.count (sub_nonneg.mpr st)
  have m := mul_le_mul_of_nonneg_right
    (show max 1 (p.h.m:ℝ) ≤ p.h.m+(p.f.m:ℝ) from max_le low (le_add_of_nonneg_right
      (Nat.cast_nonneg _))) (sub_nonneg.mpr st)
  have j := mul_nonneg (Nat.cast_nonneg (α := ℝ) p.f.k) (sub_nonneg.mpr st)
  unfold Z Q F H
  rw [p.f.eh,p.f.eh,p.zero ⟨sn.trans st,te⟩,p.zero ⟨sn,st.trans te⟩]
  constructor <;> linarith

theorem ceiling (low : p.hasLow) {s t : ℝ} (s0 : 10 ≤ s) (st : s ≤ t) (td : t ≤ D)
    (te : t ≤ E) : p.Z t - p.Z s ≤ p.M*(t-s) ∧ p.Q t - p.Q s ≤ p.N*(t-s) := by
  obtain ⟨a,b⟩ := p.rates low s0 st td te
  have j := const_bound st (p.cj.intervalIntegrable _ _) (fun _ _ => (boost_range _).2)
  have cp := p.cp0
  have rp := p.hr
  have e : max (0.009*c/(c*R)) p.G = p.dStar/R := by
    unfold dStar
    rw [← max_div_div_right rp.le,show 0.009*c/(c*R) = 0.009/R by field_simp; ring,
      mul_div_cancel_left₀ _ rp.ne']
  have cw : Continuous fun r => (p.h.v r-p.f.v r)/R := (p.h.cv.sub p.f.cv).div_const R
  have w : -(p.dStar/R + (p.B+p.B')/(c*R))*(t-s) ≤ wire p.h.v p.f.v R s t := by
    apply const_floor st (cw.intervalIntegrable _ _)
    intro r hr
    have re : r ∈ Icc 0 E := ⟨by linarith [hr.1],hr.2.trans te⟩
    have y := (p.widthQ re ⟨s0.trans hr.1,hr.2.trans td⟩).2.2.2
    have z := (p.f.sandwich p.hc re).2.2.1.trans p.br
    have f := mul_le_mul_of_nonneg_left (p.refined re) cp.le
    rw [div_mul_eq_div_div,← add_div,← neg_div,div_le_div_iff_of_pos_right rp]
    have b : p.f.v r - p.h.v r - p.dStar ≤ (p.B+p.B')/c := by
      rw [le_div_iff₀ cp]; linarith
    linarith
  unfold M N
  rw [e]
  constructor <;> linarith
end Path
end Delay
