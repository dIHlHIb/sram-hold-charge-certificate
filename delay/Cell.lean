import Delay
/-! Currents are specified in primitive form. The time-local device inequalities
    may be imposed on representatives (values on a null set are immaterial).
    Nothing differentiates b or a control. -/
noncomputable section
open Set MeasureTheory intervalIntegral
namespace Delay

theorem last_le {f : ℝ → ℝ} (hf : Continuous f) {s t k : ℝ} (st : s ≤ t)
    (a : f s ≤ k) (b : k ≤ f t) :
    ∃ q ∈ Icc s t, f q = k ∧ ∀ r ∈ Icc q t, k ≤ f r := by
  let A := Icc s t ∩ {r | f r ≤ k}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨q, ⟨hq, hqk⟩, hm⟩ := hA.exists_isGreatest ⟨s, ⟨le_rfl,st⟩, a⟩
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc hq.2 hf.continuousOn
    (show k ∈ Icc (f q) (f t) from ⟨hqk,b⟩)
  have uq : u = q := le_antisymm (hm ⟨⟨hq.1.trans hu.1, hu.2⟩, e.le⟩) hu.1
  subst u
  refine ⟨q,hq,e,fun r hr => ?_⟩
  by_contra! n
  have rq : r = q := le_antisymm (hm ⟨⟨hq.1.trans hr.1,hr.2⟩,n.le⟩) hr.1
  rw [rq,e] at n
  exact lt_irrefl _ n

theorem const_bound {f : ℝ → ℝ} {a b w : ℝ} (st : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ r ∈ Icc a b, f r ≤ w) :
    (∫ r in a..b, f r) ≤ w*(b-a) := by
  have g := integral_mono_on st hf (continuous_const.intervalIntegrable _ _) h
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at g

theorem const_floor {f : ℝ → ℝ} {a b w : ℝ} (st : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ r ∈ Icc a b, w ≤ f r) :
    w*(b-a) ≤ ∫ r in a..b, f r := by
  have g := integral_mono_on st (continuous_const.intervalIntegrable _ _) hf h
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at g

/-- Signed storage coordinate. The disturbance is represented by its integral;
    either sign is paid by the same persistent history. -/
structure Store (E : ℝ) where
  (z A F : ℝ → ℝ)
  cz : Continuous z
  ca : Continuous A
  hist : ∀ t ∈ Icc 0 E, A t ∈ Icc 0 0.05
  integrable : ∀ s t, IntervalIntegrable F volume s t
  balance : ∀ s t, 0 ≤ s → s ≤ t → t ≤ E →
    |z t - z s - ∫ r in s..t, F r| ≤ A t - A s + 0.005*(t-s)

/-- Named device input for a low. The load and clip tests use the present tap.
    F is the intrinsic flow into a signed storage coordinate. -/
structure Low (b : ℝ → ℝ) (E D : ℝ) where
  (L H : Store E)
  I : ℝ → ℝ
  integrable : ∀ s t, IntervalIntegrable I volume s t
  current : ∀ t ∈ Icc 0 E, I t ∈ Icc 0 1.335178
  lowerFace : ∀ t ∈ Icc 0 E, -0.320557001 ≤ L.z t + L.A t ∧
    -0.186395987 ≤ H.z t + H.A t
  load : ∀ t ∈ Icc 0 E, b t ≤ 0.85 →
    I t - 0.514*L.F t - 0.166*H.F t ≤ 0.769066387
  clip : ∀ t ∈ Icc 0 E, b t ≤ 0.85 → 0.769066387 < I t →
    0.514*L.z t + 0.166*H.z t ≤ 0.660347221
  plateau : ∀ t ∈ Icc 10 D, I t ≥ 0.201355
  signal : ∀ t ∈ Icc 10 D, I t - 0.522*L.F t ≥ 0.531360803
  span : ∀ t ∈ Icc 10 D, L.z t ∈ Icc (-0.370557001) 1.191350479

namespace Low
variable {b : ℝ → ℝ} {E D : ℝ} (p : Low b E D)
def pot (t : ℝ) := 0.514*p.L.z t + 0.166*p.H.z t
def hist (t : ℝ) := 0.514*p.L.A t + 0.166*p.H.A t
def cost (t : ℝ) := min (p.pot t) 0.6604 + p.hist t + 0.218076

theorem cp : Continuous p.pot :=
  (continuous_const.mul p.L.cz).add (continuous_const.mul p.H.cz)
theorem cc : Continuous p.cost :=
  ((p.cp.min continuous_const).add
    ((continuous_const.mul p.L.ca).add (continuous_const.mul p.H.ca))).add continuous_const

theorem width {t : ℝ} (ht : t ∈ Icc 0 E) : p.cost t ∈ Icc 0 (1.365-0.452) := by
  obtain ⟨a,d⟩ := p.lowerFace t ht
  obtain ⟨e,f⟩ := p.L.hist t ht
  obtain ⟨g,h⟩ := p.H.hist t ht
  unfold cost pot hist
  rcases le_total (0.514*p.L.z t + 0.166*p.H.z t) 0.6604 with w|w
  · rw [min_eq_left w]; constructor <;> linarith
  · rw [min_eq_right w]; constructor <;> linarith

theorem linear {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E)
    (on : ∀ r ∈ Icc s t, b r ≤ 0.85) :
    (∫ r in s..t, p.I r) ≤ (p.pot t - p.pot s) + (p.hist t - p.hist s) + 0.772467*(t-s) := by
  have i := p.integrable s t
  have l := (p.L.integrable s t).const_mul (0.514:ℝ)
  have h := (p.H.integrable s t).const_mul (0.166:ℝ)
  have e := const_bound st ((i.sub l).sub h)
    (fun r hr => p.load r ⟨s0.trans hr.1,hr.2.trans te⟩ (on r hr))
  rw [integral_sub (i.sub l) h,integral_sub i l,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  unfold pot hist
  linarith [(abs_le.mp (p.L.balance s t s0 st te)).1,
    (abs_le.mp (p.H.balance s t s0 st te)).1]

theorem flat {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E)
    (on : ∀ r ∈ Icc s t, b r ≤ 0.85) (hi : ∀ r ∈ Icc s t, 0.6604 ≤ p.pot r) :
    (∫ r in s..t, p.I r) ≤ (p.hist t - p.hist s) + 0.772467*(t-s) := by
  have e := const_bound (w := 0.769066387) st (p.integrable s t) (by
    intro r hr
    by_contra! n
    have f := p.clip r ⟨s0.trans hr.1,hr.2.trans te⟩ (on r hr) n
    have g := hi r hr
    unfold pot at g
    linarith)
  unfold hist
  linarith [(abs_nonneg _).trans (p.L.balance s t s0 st te),
    (abs_nonneg _).trans (p.H.balance s t s0 st te)]

/-- The last crossing of the clip suffices, including a path with infinitely many
    contacts. No differentiation rule at a kink is needed. -/
theorem rate {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E)
    (on : ∀ r ∈ Icc s t, b r ≤ 0.85) :
    (∫ r in s..t, p.I r) ≤ p.cost t - p.cost s + 0.772467*(t-s) := by
  unfold cost
  have lin := p.linear s0 st te on
  rcases le_total (p.pot t) 0.6604 with ht|ht
  · rw [min_eq_left ht]; linarith [min_le_left (p.pot s) 0.6604]
  rw [min_eq_right ht]
  by_cases a : ∀ r ∈ Icc s t, 0.6604 ≤ p.pot r
  · linarith [p.flat s0 st te on a,min_le_right (p.pot s) 0.6604]
  push_neg at a
  obtain ⟨v,hv,ev⟩ := a
  obtain ⟨q,hq,eq,up⟩ := last_le p.cp hv.2 ev.le ht
  have sq := hv.1.trans hq.1
  have l := p.linear s0 sq (hq.2.trans te) (fun r hr => on r ⟨hr.1,hr.2.trans hq.2⟩)
  have f := p.flat (s0.trans sq) hq.2 te (fun r hr => on r ⟨sq.trans hr.1,hr.2⟩) up
  rw [← integral_add_adjacent_intervals (p.integrable s q) (p.integrable q t)]
  linarith [min_le_left (p.pot s) 0.6604]
end Low
end Delay
