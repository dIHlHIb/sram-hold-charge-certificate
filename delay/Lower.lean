import Gap
noncomputable section
open Set MeasureTheory
namespace Delay.Path
set_option maxHeartbeats 1200000
variable {c R E D τ : ℝ} (p : Path c R E D τ)

structure Bounds (a b u v : ℝ) : Prop where
  one : p.d₁ + p.h.B/70 ≤ a
  two : p.d₀ + p.f.B/70 ≤ b
  far : p.d₁ + (p.h.B+p.f.B)/70 ≤ u
  head : p.d₀ + (p.h.B+p.f.B)/70 ≤ v

theorem ordinary (k : p.f.k ≤ 3) : p.Bounds 0.0815 0.0552 0.1009 0.0825 := by
  have n := p.count
  have r : (p.f.k:ℝ) ≤ 3 := by exact_mod_cast k
  have l := Nat.cast_nonneg (α := ℝ) p.h.k
  have q := Nat.cast_nonneg (α := ℝ) p.f.k
  constructor <;> simp only [d₁,d₀,lim,peak,Tap.B,← le_sub_iff_add_le,max_le_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 2.035)] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem remote (k : p.f.k = 4) : p.Bounds 0.0885 0.0350 0.1143 0.0363 := by
  have h : p.h.k = 0 := by have := p.rows; omega
  constructor <;> norm_num [d₁,d₀,lim,peak,Tap.B,k,h,max_def]

theorem coarse : p.d₁ ≤ 0.087 ∧ p.d₀ ≤ 0.0551 ∧ p.h.B + p.f.B ≤ 70*0.0273 := by
  have n := p.count
  have l := Nat.cast_nonneg (α := ℝ) p.h.k
  have q := Nat.cast_nonneg (α := ℝ) p.f.k
  simp only [d₁,d₀,lim,peak,Tap.B,max_le_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 2.035)]
  exact ⟨⟨by linarith,by linarith,by linarith⟩,⟨by linarith,by linarith,by linarith⟩,by linarith⟩

theorem rawRate {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E) :
    p.h.raw t + p.f.raw t - (p.h.raw s + p.f.raw s) ≤ 5.43*(t-s) := by
  have a := (p.h.draw_bounds s0 st te).2.1
  have b := (p.f.draw_bounds s0 st te).2.1
  have n : peak p.h.k + peak p.f.k + 0.06 ≤ 5.43 := by unfold peak; linarith [p.count]
  unfold Tap.raw
  rw [p.zero ⟨s0.trans st,te⟩,p.zero ⟨s0,st.trans te⟩]
  linarith [mul_le_mul_of_nonneg_right n (sub_nonneg.mpr st),p.head s t s0 st te,
    p.far s t s0 st te,(p.range st).1,(abs_le.mp (p.noise s t s0 st te)).1]

theorem rate {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (te : t ≤ E)
    (h : p.h.k = 0 ∨ ∀ r ∈ Ioc s t, 0.15 ≤ p.h.drop r)
    (f : ∀ r ∈ Ioc s t, 0.15 ≤ p.f.drop r) :
    p.h.Y t + p.f.Y t - (p.h.Y s + p.f.Y s) ≤
    ∫ r in s..t, (3.127204 - clamp (1-p.h.drop (r-τ))) := by
  have a := p.h.rate s0 st te (h.imp_right (fun w r hr => by
    have e := w r hr; unfold Tap.drop at e; linarith))
  have b := p.f.rate s0 st te (.inr (fun r hr => by
    have e := f r hr; unfold Tap.drop at e; linarith))
  have n : comp p.h.k + comp p.f.k + 0.01 ≤ 3.127204 := by unfold comp; linarith [p.count]
  simp only [Tap.drop,sub_sub_cancel]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (p.supply.intervalIntegrable _ _), intervalIntegral.integral_const,smul_eq_mul]
  unfold Tap.Y Tap.raw
  rw [p.zero ⟨s0.trans st,te⟩,p.zero ⟨s0,st.trans te⟩]
  have w := p.head s t s0 st te
  unfold drive at w
  linarith [mul_le_mul_of_nonneg_right n (sub_nonneg.mpr st),
    p.far s t s0 st te,(abs_le.mp (p.noise s t s0 st te)).1]

variable {a b u v : ℝ}
theorem location (h : p.Bounds a b u v) {t : ℝ} (ht : t ∈ Icc 0 E) :
    1-p.f.hi t ≤ p.h.drop t + a ∧ 1-p.h.hi t ≤ p.f.drop t + b ∧
    p.f.drop t - p.h.drop t ≤ u ∧ p.h.drop t - p.f.drop t ≤ v := by
  obtain ⟨l,r,x,y⟩ := p.h.sandwich p.hc ht
  obtain ⟨m,n,z,w⟩ := p.f.sandwich p.hc ht
  have x' := (mul_le_mul_of_nonneg_right p.hc (sub_nonneg.mpr l)).trans x
  have y' := (mul_le_mul_of_nonneg_right p.hc (sub_nonneg.mpr r)).trans y
  have z' := (mul_le_mul_of_nonneg_right p.hc (sub_nonneg.mpr m)).trans z
  have w' := (mul_le_mul_of_nonneg_right p.hc (sub_nonneg.mpr n)).trans w
  have e := p.forward ht
  have g := p.backward ht
  unfold Tap.drop
  exact ⟨by linarith [h.one],by linarith [h.two],by linarith [h.far],by linarith [h.head]⟩

theorem upperRaw {z : ℝ} {q : Tap c E D z} (hc : 70 ≤ c) {t X : ℝ}
    (e : 1-q.hi t ≤ X) : q.raw t ≤ q.curve X := by
  have m := (q.slopeDrop _ _ e).1
  have n := mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr e)
  unfold Tap.curve at m ⊢
  rw [sub_sub_cancel,q.eh] at m
  unfold Tap.raw
  linarith

/-- Construct every field of the lower-guard interface from physical balance. -/
def line (h : p.Bounds a b u v) : Line c E τ a b u v where
  x₀ := p.h.drop
  x₁ := p.f.drop
  S := fun r => p.h.Y r + p.f.Y r
  Sr := fun r => p.h.raw r + p.f.raw r
  h₀ := p.h.curve
  h₁ := p.f.curve
  hc := p.hc
  hτ := p.delay
  cont := p.h.cd
  contS := p.h.cy.add p.f.cy
  slope₀ := p.h.slopeDrop
  slope₁ := p.f.slopeDrop
  start := by unfold Tap.drop; linarith [p.h.entry.1]
  below := fun _ ht => add_le_add (p.h.widths ht).2.1 (p.f.widths ht).2.1
  width := by
    intro t ht
    have l := (p.h.widths ht).1
    have r := (p.f.widths ht).1
    unfold Tap.W at l r
    linarith [p.count]
  far := fun _ ht => add_le_add (p.h.widths ht).2.2
    (upperRaw (q := p.f) p.hc (p.location h ht).1)
  near := fun _ ht => by
    rw [add_comm]
    exact add_le_add (p.f.widths ht).2.2 (upperRaw (q := p.h) p.hc (p.location h ht).2.1)
  gap₁ := fun _ ht => (p.location h ht).2.2.1
  gap₀ := fun _ ht => (p.location h ht).2.2.2
  raw := fun _ hs _ ht st => p.rawRate hs.1 st ht.2
  rate := fun _ hs _ ht st on => p.rate hs.1 st ht.2
    (.inr fun r hr => (on r ⟨hr.1.le,hr.2⟩).1) (fun r hr => (on r ⟨hr.1.le,hr.2⟩).2)

theorem lower {t : ℝ} (ht : t ∈ Icc 0 E) : 0.703 < p.h.v t ∧ 0.703 < p.f.v t := by
  have q : p.h.drop t < 0.297 ∧ p.f.drop t < 0.297 := by
    by_cases k : p.f.k ≤ 3
    · exact guard (p.line (p.ordinary k)) t ht
    have n := p.rows
    have e : p.h.k = 0 := by omega
    exact guard_remote (p.line (p.remote (by omega)))
      (fun _ hs _ he st on => p.rate hs.1 st he.2 (.inl e) on) p.f.cd t ht
  unfold Tap.drop at q
  constructor <;> linarith [q.1,q.2]
#print axioms line
#print axioms lower
end Delay.Path
