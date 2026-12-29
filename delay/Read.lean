import Tail
import Upper
import Signal
noncomputable section
open Set
namespace Delay.Path
set_option maxHeartbeats 900000
variable {c R E D τ : ℝ} (p : Path c R E D τ)

/-- One interval signal suffices. Conservatively charge the full residual
    width on *both* taps and the largest evaluation gap at observation. -/
theorem noCross (low : p.hasLow) {t : ℝ} (ht : t ∈ Icc 80 D) (te : t ≤ E)
    (on : ∀ r ∈ Icc 11 t, 0 < p.Q r) : p.h.v t < 0.9293 := by
  have a := ht.1
  have tl : 12 ≤ t := by linarith
  obtain ⟨x,y⟩ := p.upper (t := 12) ⟨by norm_num,tl.trans te⟩
  have h : t ∈ Icc 0 E := ⟨by linarith,te⟩
  have gap : p.f.drop t - p.h.drop t ≤ 0.1143 := by
    by_cases k : p.f.k ≤ 3
    · linarith [(p.location (p.ordinary k) h).2.2.1]
    · have := p.rows
      exact (p.location (p.remote (by omega)) h).2.2.1
  unfold Tap.drop at gap
  by_contra! bad
  have g := p.h.discharge p.hc tl ht.2 (w := 0.124336) (by norm_num) (by linarith)
  have f := p.f.discharge p.hc tl ht.2 (w := 0.238636) (by norm_num) (by linarith)
  linarith [p.loss low ht te on,p.count]

/-- Pure scalar obligation. Z is an arbitrary initial charge, independent
    of all paths. The fraction checker uses the same box update. -/
def FirstPsArithmetic : Prop :=
  ∀ Z : ℝ, Z ≤ p.K → ∃ b : Box, b.l ≤ c*R ∧ c*R ≤ b.h ∧ Z ≤ b.Z0 ∧
    (p.K-Z ≤ b.D1 ∨ 5.6 ≤ b.D1) ∧ (∀ n, b.n = some n → 81.25/c*p.N ≤ n) ∧
    b.X p.M p.F p.H 24 + p.B < 0.0393*c

theorem someLow (arithmetic : p.FirstPsArithmetic) (low : p.hasLow)
    {t : ℝ} (ht : t ∈ Icc 80 D) (te : t ≤ E) : p.h.v t < 0.9293 := by
  have a := ht.1
  by_cases n : p.Q t ≤ 0
  · apply p.voltage ⟨by linarith,te⟩ ⟨by linarith,ht.2⟩ n
    unfold B
    linarith [p.m4,p.hc]
  by_cases f : ∀ r ∈ Icc 11 t, 0 < p.Q r
  · exact p.noCross low ht te f
  push_neg at f
  obtain ⟨r,hr,e⟩ := f
  obtain ⟨s,hs,eq,up⟩ := last_le p.cq hr.2 e (not_le.mp n).le
  have w : p.Exc s t := ⟨low,hr.1.trans hs.1,hs.2,ht.2,te,eq,up⟩
  obtain ⟨b,l,u,z,d,k,fin⟩ := arithmetic (p.Z s) (p.atStart w)
  exact excursion w (b := b) ⟨l,u,z,d,k⟩ fin
#print axioms noCross
#print axioms someLow
end Delay.Path
