import Numbers
noncomputable section
namespace Resistive
open Set

/-- A head reference H and an extra difference R*s. Charge costs may be
    relaxed to equality with D₀−s and D₁+s. -/
def build {p : Pair} {c R : ℝ} (ok : p.good) (hc : 70 ≤ c) (hr : 0 < R)
    {H s : ℝ → ℝ} (h : Continuous H) (hs : Continuous s) : Test (Pair.line R hr) where
  K := fun S => if S = ∅ then 0 else p.level
  empty := if_pos rfl
  mono := by
    intro A B sub
    have w : 0 < p.level := by
      simp only [Pair.good,decide_eq_true_eq] at ok
      have a : (0 : ℝ) < p.b₀ := by exact_mod_cast ok.1
      have b : (0 : ℝ) < p.b₁ := by exact_mod_cast ok.2.1
      simp [Pair.level,Pair.B]; positivity
    by_cases e : A = ∅
    · by_cases u : B = ∅ <;> simp [e,u,w.le]
    · have b : B ≠ ∅ := (Finset.nonempty_iff_ne_empty.mpr e).mono sub |>.ne_empty
      simp [e,b]
  B := p.B
  width := by
    simp only [Pair.good,decide_eq_true_eq] at ok
    intro i
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (show (0 : ℤ) ≤ if i then p.b₁ else p.b₀ by split <;> omega)
  l := fun _ => c
  u := fun _ => 1.035*c
  pos := fun _ => by linarith
  order := fun _ => by linarith
  T := fun i t => if i then H t + p.offset c R + R*s t else H t
  D := fun i t => if i then p.D true + s t else p.D false - s t
  moving := by intro i; cases i <;> simp <;> fun_prop
  cont := by intro i; cases i <;> simp <;> fun_prop

theorem builtPass {p : Pair} {c R E : ℝ} (ok : p.good) (hc : 70 ≤ c) (hr : 0 < R)
    {H s : ℝ → ℝ} (h : Continuous H) (hs : Continuous s) :
    (build ok hc hr h hs).Pass E :=
  Pair.passes ok (by linarith : 0 < c) hr _
    (fun _ ne => if_neg ne.ne_empty) (fun _ => rfl) (fun _ => rfl) rfl
    (fun t _ => ⟨s t,rfl,le_rfl,le_rfl⟩)

theorem taps {p : Pair} {c R E : ℝ} {ok : p.good} {hc : 70 ≤ c} {hr : 0 < R}
    {H s : ℝ → ℝ} {h : Continuous H} {hs : Continuous s}
    (z : (build ok hc hr h hs).Path E) {t : ℝ} (ht : t ∈ Icc 0 E) :
    z.x false t < H t + (p.level + p.B false)/c ∧
    z.x true t < H t + p.offset c R + R*s t + (p.level + p.B true)/c := by
  have u (i : Bool) := z.voltage (builtPass ok hc hr h hs) i ht
    ((build ok hc hr h hs).width i) (z.band i t ht).1
  exact ⟨by simpa [build] using u false, by simpa [build] using u true⟩

/-- Direct application to any split, including four remote rows. -/
theorem drop {c R E : ℝ} (hc : 70 ≤ c) (hr : R ∈ Ioc (0 : ℝ) 0.020)
    (k m : ℕ) (cap : k+m ≤ 4) (someRow : 0 < k+m) :
    ∃ ok : (dropTest k m).good, ∀ z : (build ok hc hr.1
      (continuous_const (y := 0.1501 + max (-(dropTest k m).offset c R) 0))
      (continuous_const (y := (0 : ℝ)))).Path E,
      ∀ t ∈ Icc 0 E, ∀ i, z.x i t < 0.294706 := by
  let p := dropTest k m
  have pick : 0 < if decide (k = 0) then m else k := by split <;> simp_all; omega
  obtain ⟨ok,_,_,_,_,w⟩ := twoTap hc hr k m cap _ pick p
    (guardGaps p 150100000 294706000) (by simp [checks,p])
  have v := guardBound w
  norm_num at v
  refine ⟨ok,fun z t ht i => ?_⟩
  obtain ⟨a,b⟩ := taps z ht
  change z.x false t < 0.1501 + max (-p.offset c R) 0 + (p.level+p.B false)/c at a
  change z.x true t < 0.1501 + max (-p.offset c R) 0 + p.offset c R + R*0 +
    (p.level+p.B true)/c at b
  cases i
  · linarith [v.1]
  · rcases le_total (p.offset c R) 0 with e|e
    · have a₁ := max_eq_left (neg_nonneg.mpr e)
      rw [max_eq_right e] at v
      linarith [v.2]
    · have a₁ := max_eq_right (neg_nonpos.mpr e)
      rw [max_eq_left e] at v
      linarith [v.2]
end Resistive
