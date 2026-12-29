import Cell
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 600000

/-- Aggregate device residual intervals, with a fixed origin e per tap. -/
structure Residual (E D : ℝ) (k m : ℕ) (r : ℝ → ℝ) where
  e : ℝ
  top : ℝ := e + 0.00016 + (0.079314+0.372494)*m + (0.080+0.300)*(k-(m:ℝ))
  plat : ℝ := e + 0.00016 + (0.372494-0.206625)*m + (0.300-0.197)*(k-(m:ℝ))
  et : top = e + 0.00016 + (0.079314+0.372494)*m + (0.080+0.300)*(k-(m:ℝ))
  ep : plat = e + 0.00016 + (0.372494-0.206625)*m + (0.300-0.197)*(k-(m:ℝ))
  full : ∀ t ∈ Icc 0 E, r t ∈ Icc e top
  sample : ∀ t ∈ Icc 10 D, r t ∈ Icc e plat

/-- a = 0.10 at the head, zero remotely. The auxiliary voltages are
    continuous inverse images, specified only by their defining identities.
    rest is the sum of the idle and selected H currents. -/
structure Tap (c E D a : ℝ) where
  (v P H A lo hi rest : ℝ → ℝ)
  (k m : ℕ)
  m_le_k : m ≤ k
  low : Fin m → Low v E D
  residual : Residual E D k m (fun t => P t - H (v t))
  deviceRest : ∀ t ∈ Icc 0 E, rest t ∈ Icc (-0.000507*(k-(m:ℝ)))
    (0.000001*(k-(m:ℝ)) + (36-(k:ℝ))*0.000402)
  intRest : ∀ s t, IntervalIntegrable rest volume s t
  hist : ∀ t ∈ Icc 0 E, A t ∈ Icc 0 a
  slope : Slope c H
  topSlope : ∀ u v, u ≤ v → H v - H u ≤ 82.6*(v-u)
  cv : Continuous v
  cp : Continuous P
  ca : Continuous A
  cl : Continuous lo
  ch : Continuous hi
  el : ∀ t, H (lo t) = P t - residual.top - A t
  eh : ∀ t, H (hi t) = P t - residual.e + A t
  entry : v 0 ∈ Icc 0.9955 1.0045

def peak (k : ℝ) := 1.335178*k + (36-k)*0.000402
def comp (k : ℝ) := 0.772467*k + (36-k)*0.000402

namespace Tap
variable {c E D a : ℝ} (p : Tap c E D a)
def B := 0.00016 + 0.452*p.k + a
def W := 0.00016 + 1.365*p.k + a
def draw (s t : ℝ) :=
  (∫ r in s..t, p.rest r) + ∑ i, ∫ r in s..t, (p.low i).I r
def cost (t : ℝ) := ∑ i, (p.low i).cost t
def raw (t : ℝ) := -(p.P t - p.residual.e + p.A t)
def Y (t : ℝ) := p.raw t - p.cost t
def drop (t : ℝ) := 1-p.v t
def curve (x : ℝ) := -p.H (1-x)
theorem slopeDrop : Slope c p.curve := by
  intro u v uv
  have w := p.slope (1-v) (1-u) (by linarith)
  unfold curve
  constructor <;> linarith [w.1,w.2]
theorem cd : Continuous p.drop := continuous_const.sub p.cv
theorem cy : Continuous p.Y :=
  (((p.cp.sub continuous_const).add p.ca).neg).sub
    (continuous_finset_sum _ fun i _ => (p.low i).cc)

theorem counts : (p.m : ℝ) ≤ p.k := by exact_mod_cast p.m_le_k
theorem sandwich (hc : 70 ≤ c) {t : ℝ} (ht : t ∈ Icc 0 E) :
    p.lo t ≤ p.v t ∧ p.v t ≤ p.hi t ∧
    c*(p.v t - p.lo t) ≤ p.B ∧ c*(p.hi t - p.v t) ≤ p.B := by
  obtain ⟨l,h⟩ := p.residual.full t ht
  obtain ⟨n,u⟩ := p.hist t ht
  have a₁ := p.el t
  have a₂ := p.eh t
  have x : p.lo t ≤ p.v t := by
    by_contra! w
    have y := (p.slope _ _ w.le).1
    linarith [mul_pos (show 0 < c by linarith) (sub_pos.mpr w)]
  have z : p.v t ≤ p.hi t := by
    by_contra! w
    have y := (p.slope _ _ w.le).1
    linarith [mul_pos (show 0 < c by linarith) (sub_pos.mpr w)]
  refine ⟨x,z,?_⟩
  unfold B
  have b := p.residual.et
  have m := p.counts
  have mp : (0:ℝ) ≤ p.m := by positivity
  constructor <;> linarith [(p.slope _ _ x).1,(p.slope _ _ z).1]

theorem widths {t : ℝ} (ht : t ∈ Icc 0 E) :
    p.curve (p.drop t) - p.W ≤ p.Y t ∧ p.Y t ≤ p.raw t ∧ p.raw t ≤ p.curve (p.drop t) := by
  have n : 0 ≤ p.cost t := Finset.sum_nonneg fun i _ => ((p.low i).width ht).1
  have u : p.cost t ≤ p.m * (1.365-0.452) := by
    simpa [cost,mul_sub] using (Finset.sum_le_sum (s := Finset.univ)
      fun i _ => ((p.low i).width ht).2)
  obtain ⟨l,h⟩ := p.residual.full t ht
  obtain ⟨r,s⟩ := p.hist t ht
  have e := p.residual.et
  have m := p.counts
  have mp : (0:ℝ) ≤ p.m := by positivity
  unfold curve drop W Y raw
  rw [sub_sub_cancel]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem draw_bounds {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E) :
    -0.000507*p.k*(t-s) ≤ p.draw s t ∧ p.draw s t ≤ peak p.k*(t-s) ∧
    p.draw s t ≤ (1.335178*p.m + (36-(p.m:ℝ))*0.000402)*(t-s) := by
  have w : ∀ r ∈ Icc s t, r ∈ Icc 0 E := fun r hr => ⟨s0.trans hr.1,hr.2.trans te⟩
  have n := const_floor st (p.intRest s t) (fun r hr => (p.deviceRest r (w r hr)).1)
  have u := const_bound st (p.intRest s t) (fun r hr => (p.deviceRest r (w r hr)).2)
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    const_floor st ((p.low i).integrable s t) (fun r hr => ((p.low i).current r (w r hr)).1)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    const_bound st ((p.low i).integrable s t) (fun r hr => ((p.low i).current r (w r hr)).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a b
  have e := mul_le_mul_of_nonneg_right p.counts (sub_nonneg.mpr st)
  have f := mul_nonneg (Nat.cast_nonneg (α := ℝ) p.m) (sub_nonneg.mpr st)
  unfold draw peak
  exact ⟨by linarith,by linarith,by linarith⟩

theorem rate {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E)
    (on : p.k = 0 ∨ ∀ r ∈ Ioc s t, p.v r ≤ 0.85) :
    p.draw s t - (p.cost t - p.cost s) ≤ comp p.k*(t-s) := by
  have w : ∀ r ∈ Icc s t, r ∈ Icc 0 E := fun r hr => ⟨s0.trans hr.1,hr.2.trans te⟩
  have u := const_bound st (p.intRest s t) (fun r hr => (p.deviceRest r (w r hr)).2)
  rcases st.eq_or_lt with e|lt
  · subst t; simp [draw]
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (p.low i).rate s0 st te (by
      rcases on with n|n
      · have := i.isLt
        have := p.m_le_k
        omega
      · have sub : Icc s t ⊆ {r | p.v r ≤ 0.85} := by
          rw [← closure_Ioc lt.ne]
          exact closure_minimal (fun r hr => n r hr) (isClosed_le p.cv continuous_const)
        exact fun r hr => sub hr)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at b
  unfold draw cost comp
  linarith [mul_le_mul_of_nonneg_right p.counts (sub_nonneg.mpr st)]
end Tap

def wire (f g : ℝ → ℝ) (R s t : ℝ) := ∫ r in s..t, (f r - g r)/R
def drive (v : ℝ → ℝ) (τ s t : ℝ) := ∫ r in s..t, clamp (v (r-τ))

/-- Physical evaluation on a closed prefix [0,E]. D denotes the end of
    the available plateau. D can exceed the prefix. U integrates signed noise. -/
structure Path (c R E D τ : ℝ) where
  h : Tap c E D 0.10
  f : Tap c E D 0
  U : ℝ → ℝ
  hc : 70 ≤ c
  cap : c ≤ 82.6
  hr : 0 < R
  rm : R ≤ 0.020
  delay : 0 ≤ τ ∧ τ ≤ 1
  rows : h.k + f.k ≤ 4
  history : ∀ r ∈ Ico (-1) 0, 0.89 < h.v r
  noise : ∀ s t, 0 ≤ s → s ≤ t → t ≤ E →
    |U t - U s| ≤ h.A t - h.A s + 0.01*(t-s)
  head : ∀ s t, 0 ≤ s → s ≤ t → t ≤ E →
    h.P t - h.P s = drive h.v τ s t - h.draw s t + (U t - U s) - wire h.v f.v R s t
  far : ∀ s t, 0 ≤ s → s ≤ t → t ≤ E →
    f.P t - f.P s = -f.draw s t + wire h.v f.v R s t

theorem clamp_cap (v : ℝ) : clamp v ≤ 3.3 := by
  unfold clamp
  have l : max (-0.05:ℝ) (min 0.05 (5*(1-v))) ≤ 0.05 :=
    max_le (by norm_num) (min_le_left _ _)
  have h : max (0:ℝ) (min 3.25 (81.25*(0.89-v))) ≤ 3.25 :=
    max_le (by norm_num) (min_le_left _ _)
  linarith

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
theorem count : (p.h.k:ℝ) + p.f.k ≤ 4 := by exact_mod_cast p.rows
theorem zero {t : ℝ} (ht : t ∈ Icc 0 E) : p.f.A t = 0 :=
  le_antisymm (p.f.hist t ht).2 (p.f.hist t ht).1
theorem supply : Continuous fun r => clamp (p.h.v (r-τ)) :=
  clamp_cont.comp (p.h.cv.comp (continuous_id.sub continuous_const))
theorem range {s t : ℝ} (st : s ≤ t) :
    (-0.05)*(t-s) ≤ drive p.h.v τ s t ∧ drive p.h.v τ s t ≤ 3.3*(t-s) :=
  ⟨const_floor st (p.supply.intervalIntegrable _ _) (fun _ _ => clamp_low _),
    const_bound st (p.supply.intervalIntegrable _ _) (fun _ _ => clamp_cap _)⟩
end Path
end Delay
