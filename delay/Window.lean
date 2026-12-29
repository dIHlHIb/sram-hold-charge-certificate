import Low
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 800000

/-- u = 2/1.035 -/
def u : ℝ := 400/207
theorem upos : 0 < u := by norm_num [u]

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)

theorem head_floor {t : ℝ} (te : t ∈ Icc 0 E) (td : t ∈ Icc 10 D)
    (hq : 0 ≤ p.Q t) :
    0.89 ≤ p.h.v t ∧ p.Q t ≤ 1.035*c*(p.h.v t - 0.89) := by
  have q := (p.widthQ te td).1
  have h : 0.89 ≤ p.h.v t := by
    by_contra! n
    linarith [(p.h.slope _ _ n.le).1,mul_pos p.cp0 (sub_pos.mpr n)]
  exact ⟨h, q.trans (p.h.slope _ _ h).2⟩

theorem voltage {t X : ℝ} (te : t ∈ Icc 0 E) (td : t ∈ Icc 10 D)
    (q : p.Q t ≤ X) (x : X + p.B < 0.0393*c) : p.h.v t < 0.9293 := by
  by_contra! n
  have h := (p.h.slope 0.89 (p.h.v t) (by linarith)).1
  linarith [(p.widthQ te td).2.1,mul_le_mul_of_nonneg_left n p.cp0.le]

/-- The resistor term of (5), including the negative remote branch. -/
theorem five {t W : ℝ} (te : t ∈ Icc 0 E) (td : t ∈ Icc 10 D)
    (hq : 0 ≤ p.Q t) (w : 0 ≤ W) (z : p.Z t ≤ W) :
    c*(p.f.v t - p.h.v t) ≤ W - u*p.Q t := by
  obtain ⟨e,g⟩ := p.head_floor te td hq
  have a := mul_le_mul_of_nonneg_left (p.f.sandwich p.hc te).2.1 p.cp0.le
  unfold Z at z
  unfold u
  rcases le_total 0.89 (p.f.hi t) with l|l
  · linarith [(p.f.slope _ _ l).1]
  · linarith [(p.f.slope _ _ l).2]

/-- A last visit of Q to zero with a full one ps of plateau history. -/
structure Exc (s t : ℝ) : Prop where
  low : p.hasLow
  start : 11 ≤ s
  st : s ≤ t
  td : t ≤ D
  te : t ≤ E
  eq : p.Q s = 0
  above : ∀ r ∈ Icc s t, 0 ≤ p.Q r

variable {s t : ℝ}
theorem atStart (w : p.Exc s t) : p.Z s ≤ p.K := by
  have a := p.six (t := s) (v := 0) ⟨by linarith [w.start],w.st.trans w.te⟩
    ⟨by linarith [w.start],w.st.trans w.td⟩ le_rfl (by rw [w.eq]; simp)
  simpa using a.2

theorem older (w : p.Exc s t) {r : ℝ} (hr : r ∈ Icc s t) (h : s ≤ r-τ) : p.J r = 0 := by
  have a : r-τ ≤ t := by linarith [hr.2,p.delay.1]
  exact off (p.head_floor ⟨by linarith [w.start],a.trans w.te⟩
    ⟨by linarith [w.start],a.trans w.td⟩ (w.above _ ⟨h,a⟩)).1

theorem npos : 0 ≤ p.N := by
  have b : 0 ≤ p.f.B := by unfold Tap.B; positivity
  have r := p.hr
  have a := p.cp0
  have n := div_nonneg (add_nonneg p.bp (b.trans p.br)) (mul_pos a r).le
  have h : 0 ≤ max (0.009*c/(c*R)) p.G := le_trans (by positivity) (le_max_left _ _)
  unfold N H
  linarith [p.m4]

/-- Pointwise and uniform over the first ps. No restriction on earlier crossings. -/
theorem seven (w : p.Exc s t) {r : ℝ} (hr : r ∈ Icc s t) (lim : r ≤ s+1) :
    p.J r ≤ min 3.25 (min (81.25/140*((p.K-p.Z s)+p.M*(1-(r-s))))
      (81.25/c*p.N*(1-(r-s)))) := by
  have cp := p.cp0
  have zn := sub_nonneg.mpr (p.atStart w)
  have mn := p.mpos.le
  have nn := p.npos
  have n : 0 ≤ 1-(r-s) := by linarith
  refine le_min (boost_range _).2 (le_min ?_ ?_) <;>
    by_cases a : s ≤ r-τ
  · rw [p.older w hr a]; positivity
  · by_cases b : 0.89 ≤ p.h.v (r-τ)
    · unfold J; rw [off b]; positivity
    push_neg at a b
    have l : 10 ≤ r-τ := by linarith [hr.1,p.delay.2,w.start]
    have he : r-τ ∈ Icc 0 E := ⟨by linarith,a.le.trans (w.st.trans w.te)⟩
    have hd : r-τ ∈ Icc 10 D := ⟨l,a.le.trans (w.st.trans w.td)⟩
    have f := p.six he hd (sub_nonneg.mpr b.le) (by
      rw [sub_sub_cancel]; exact (p.widthQ he hd).1)
    have g := (p.ceiling w.low l a.le (w.st.trans w.td) (w.st.trans w.te)).1
    have v := mul_le_mul_of_nonneg_right p.hc (sub_nonneg.mpr b.le)
    have y := mul_le_mul_of_nonneg_left (show s-(r-τ) ≤ 1-(r-s) by linarith [p.delay.2]) mn
    unfold J boost
    exact max_le (by positivity) ((min_le_right _ _).trans (by linarith [f.2]))
  · rw [p.older w hr a]; positivity
  · by_cases b : 0.89 ≤ p.h.v (r-τ)
    · unfold J; rw [off b]; positivity
    push_neg at a b
    have l : 10 ≤ r-τ := by linarith [hr.1,p.delay.2,w.start]
    have he : r-τ ∈ Icc 0 E := ⟨by linarith,a.le.trans (w.st.trans w.te)⟩
    have hd : r-τ ∈ Icc 10 D := ⟨l,a.le.trans (w.st.trans w.td)⟩
    have f := p.six he hd (sub_nonneg.mpr b.le) (by
      rw [sub_sub_cancel]; exact (p.widthQ he hd).1)
    have g := (p.ceiling w.low l a.le (w.st.trans w.td) (w.st.trans w.te)).2
    have y := mul_le_mul_of_nonneg_left (show s-(r-τ) ≤ 1-(r-s) by linarith [p.delay.2]) nn
    unfold J boost
    refine max_le (by positivity) ((min_le_right _ _).trans ?_)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ cp]
    linarith [w.eq,f.1]
#print axioms six
#print axioms seven
end Path
end Delay
