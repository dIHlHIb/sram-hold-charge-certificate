import Low
noncomputable section
open Set MeasureTheory Filter Topology
namespace Delay
set_option maxHeartbeats 800000

theorem suffix {a t : ℝ} (at' : a < t) {P : ℝ → Prop}
    (n : ∀ᶠ r in 𝓝 t, P r) : ∃ b ∈ Ico a t, ∀ r ∈ Icc b t, P r := by
  obtain ⟨δ,hδ,u⟩ := Metric.eventually_nhds_iff.mp n
  refine ⟨max a (t-δ/2),⟨le_max_left _ _,max_lt at' (by linarith)⟩,fun r hr => u ?_⟩
  rw [Real.dist_eq,abs_lt]
  have x := (le_max_right _ _).trans hr.1
  constructor <;> linarith [hr.2]

def largest (y z : ℝ → ℝ) (t : ℝ) := max (y t) (max (z t) (y t+z t))

theorem first {y z : ℝ → ℝ} (cy : Continuous y) (cz : Continuous z)
    {a d b : ℝ} (ab : a ≤ b) (init : largest y z a < d) (bad : d ≤ largest y z b) :
    ∃ t ∈ Ioc a b, largest y z t = d ∧ ∀ r ∈ Ico a t, largest y z r < d := by
  have c : Continuous (largest y z) := cy.max (cz.max (cy.add cz))
  let A := Icc a b ∩ {t | d ≤ largest y z t}
  have comp : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const c)
  obtain ⟨t,⟨ht,e⟩,l⟩ := comp.exists_isLeast ⟨b,⟨ab,le_rfl⟩,bad⟩
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht.1 c.continuousOn
    (show d ∈ Icc (largest y z a) (largest y z t) from ⟨init.le,e⟩)
  have st : s = t := le_antisymm hs.2 (l ⟨⟨hs.1,hs.2.trans ht.2⟩,eq.ge⟩)
  subst s
  have at' : a < t := ht.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨t,⟨at',ht.2⟩,eq,fun r hr => ?_⟩
  exact lt_of_not_ge fun n => (not_le_of_gt hr.2) (l ⟨⟨hr.1,hr.2.le.trans ht.2⟩,n⟩)

/-- Cut comparison in physical units. Only the head law needs activation.
    The two singleton conditions allow moving references. -/
theorem cuts {y z V : ℝ → ℝ} {a b d i j : ℝ} (cy : Continuous y) (cz : Continuous z)
    (cv : Continuous V) (ab : a ≤ b) (init : largest y z a < d)
    (dp : 0 < d) (sum : i+j < 0)
    (left : ∀ t ∈ Icc a b, d ≤ y t → z t ≤ 0 → i < V t)
    (right : ∀ t ∈ Icc a b, d ≤ z t → y t ≤ 0 → V t < -j)
    (head : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ r ∈ Icc s t, -0.001 ≤ y r) →
      y t-y s ≤ i*(t-s) - ∫ r in s..t, V r)
    (far : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      z t-z s ≤ j*(t-s) + ∫ r in s..t, V r) :
    y b < d ∧ z b < d := by
  suffices largest y z b < d by
    exact ⟨lt_of_le_of_lt (le_max_left _ _) this,
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) this⟩
  by_contra! n
  obtain ⟨t,ht,e,pre⟩ := first cy cz ab init n
  have w : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
  have f := e.le
  simp only [largest,max_le_iff] at f
  simp only [largest,max_lt_iff] at pre
  have on (h : 0 ≤ y t) : ∀ᶠ r in 𝓝 t, -0.001 < y r :=
    (cy.continuousAt.eventually (Ioi_mem_nhds (by linarith : (-0.001:ℝ) < y t)))
  have l := e.ge
  simp only [largest,le_max_iff] at l
  rcases l with l|l|l
  · have x := left t w l (by linarith [f.2.2])
    have v : ∀ᶠ r in 𝓝 t, i < V r := cv.continuousAt.eventually (Ioi_mem_nhds x)
    obtain ⟨s,hs,u⟩ := suffix ht.1 ((on (by linarith)).and v)
    have g := head s t hs.1 hs.2.le ht.2 (fun r hr => (u r hr).1.le)
    linarith [(pre s hs).1,const_floor hs.2.le (cv.intervalIntegrable _ _)
      (fun r hr => (u r hr).2.le)]
  · have x := right t w l (by linarith [f.2.2])
    have v : ∀ᶠ r in 𝓝 t, V r < -j := cv.continuousAt.eventually (Iio_mem_nhds x)
    obtain ⟨s,hs,u⟩ := suffix ht.1 v
    have g := far s t hs.1 hs.2.le ht.2
    linarith [(pre s hs).2.1,const_bound hs.2.le (cv.intervalIntegrable _ _)
      (fun r hr => (u r hr).le)]
  · obtain ⟨s,hs,u⟩ := suffix ht.1 (on (by linarith [f.2.1]))
    have g := head s t hs.1 hs.2.le ht.2 (fun r hr => (u r hr).le)
    linarith [(pre s hs).2.2,far s t hs.1 hs.2.le ht.2,
      mul_neg_of_neg_of_pos sum (sub_pos.mpr hs.2)]

def level (B L : ℝ) := 1.035*(B+L)/2
def shift (c R B L i j : ℝ) := (R*(j-i)+(B-L)/c)/2
def diff (x y : ℝ → ℝ) (R : ℝ) (t : ℝ) := (x t-y t)/R

structure Band (c B : ℝ) (f : ℝ → ℝ) (x T y : ℝ) : Prop where
  lo : f x - f T - B ≤ y
  hi : y ≤ f x - f T

namespace Band
variable {c B x T y d : ℝ} {f : ℝ → ℝ} (b : Band c B f x T y)
include b
theorem start (hc : 0 < c) (l : Slope c f) (e : x ≤ T) : y ≤ 0 := by
  linarith [b.hi,(l _ _ e).1,mul_nonneg hc.le (sub_nonneg.mpr e)]
theorem up (hc : 0 < c) (l : Slope c f) (e : d ≤ y) (p : 0 < d) :
    d ≤ 1.035*c*(x-T) := by
  rcases le_total x T with h|h
  · linarith [b.start hc l h]
  · linarith [b.hi,(l _ _ h).2]
theorem down (hc : 0 < c) (l : Slope c f) (e : y ≤ 0) (n : 0 ≤ B) :
    c*(x-T) ≤ B := by
  rcases le_total x T with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)]
  · linarith [b.lo,(l _ _ h).1]
theorem read (hc : 0 < c) (l : Slope c f) (e : y < d) (n : 0 ≤ B) (p : 0 < d) :
    c*x < c*T + d+B := by
  rcases le_total x T with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)]
  · linarith [b.lo,(l _ _ h).1]
end Band

theorem pair {c R B L i j a b : ℝ} {x v T f g y z : ℝ → ℝ}
    (hc : 0 < c) (hr : 0 < R) (bn : 0 < B) (ln : 0 < L) (sum : i+j < 0)
    (ab : a ≤ b) (l : Slope c f) (r : Slope c g) (cx : Continuous x) (cv : Continuous v)
    (cy : Continuous y) (cz : Continuous z)
    (one : ∀ t ∈ Icc a b, Band c B f (x t) (T t) (y t))
    (two : ∀ t ∈ Icc a b, Band c L g (v t) (T t + shift c R B L i j) (z t))
    (init : x a ≤ T a) (remote : v a ≤ T a+shift c R B L i j)
    (head : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ q ∈ Icc s t, -0.001 ≤ y q) →
      y t-y s ≤ i*(t-s) - ∫ q in s..t, diff x v R q)
    (far : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      z t-z s ≤ j*(t-s) + ∫ q in s..t, diff x v R q) :
    y b < level B L ∧ z b < level B L := by
  have dp : 0 < level B L := by unfold level; positivity
  have w : 2*c*shift c R B L i j = c*R*(j-i)+B-L := by
    unfold shift; field_simp; ring
  have n := mul_neg_of_pos_of_neg (mul_pos hc hr) sum
  have m := (one a ⟨le_rfl,ab⟩).start hc l init
  have o := (two a ⟨le_rfl,ab⟩).start hc r remote
  refine cuts cy cz ((cx.sub cv).div_const R) ab ?_ dp sum ?_ ?_ head far
  · simp only [largest,max_lt_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro t ht e p
    have u := (one t ht).up hc l e dp
    have d := (two t ht).down hc r p ln.le
    unfold level at u
    rw [lt_div_iff₀ hr]
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith
  · intro t ht e p
    have u := (two t ht).up hc r e dp
    have d := (one t ht).down hc l p bn.le
    unfold level at u
    rw [div_lt_iff₀ hr]
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith
end Delay
