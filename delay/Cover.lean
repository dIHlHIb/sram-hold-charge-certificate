import Inputs
import Induct
import Read
noncomputable section
namespace Delay
set_option maxHeartbeats 1200000
open Grid
theorem segments {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1652) :
    ∃ l h : ℕ, (l,h) ∈ edges ∧ (l:ℝ) ≤ x ∧ x ≤ h := by
  by_cases h0 : x ≤ 250
  · exact ⟨0,250,by decide,by norm_num; linarith,by norm_num; exact h0⟩
  by_cases h1 : x ≤ 650
  · exact ⟨250,650,by decide,by norm_num; linarith,by norm_num; exact h1⟩
  by_cases h2 : x ≤ 1000
  · exact ⟨650,1000,by decide,by norm_num; linarith,by norm_num; exact h2⟩
  by_cases h3 : x ≤ 1200
  · exact ⟨1000,1200,by decide,by norm_num; linarith,by norm_num; exact h3⟩
  by_cases h4 : x ≤ 1300
  · exact ⟨1200,1300,by decide,by norm_num; linarith,by norm_num; exact h4⟩
  by_cases h5 : x ≤ 1350
  · exact ⟨1300,1350,by decide,by norm_num; linarith,by norm_num; exact h5⟩
  by_cases h6 : x ≤ 1400
  · exact ⟨1350,1400,by decide,by norm_num; linarith,by norm_num; exact h6⟩
  by_cases h7 : x ≤ 1410
  · exact ⟨1400,1410,by decide,by norm_num; linarith,by norm_num; exact h7⟩
  by_cases h8 : x ≤ 1425
  · exact ⟨1410,1425,by decide,by norm_num; linarith,by norm_num; exact h8⟩
  by_cases h9 : x ≤ 1450
  · exact ⟨1425,1450,by decide,by norm_num; linarith,by norm_num; exact h9⟩
  by_cases h10 : x ≤ 1500
  · exact ⟨1450,1500,by decide,by norm_num; linarith,by norm_num; exact h10⟩
  by_cases h11 : x ≤ 1560
  · exact ⟨1500,1560,by decide,by norm_num; linarith,by norm_num; exact h11⟩
  exact ⟨1560,1652,by decide,by norm_num; linarith,by norm_num; exact b⟩

theorem bins {x : ℝ} (a : 0 ≤ x) :
    ∃ d : ℕ, d < 56 ∧ (d:ℝ)/10 ≤ x ∧ (x ≤ ((d:ℝ)+1)/10 ∨ 5.6 ≤ ((d:ℝ)+1)/10) := by
  by_cases h : x < 5.5
  · have g := Nat.floor_le (show 0 ≤ 10*x by linarith)
    have b := Nat.lt_floor_add_one (10*x)
    have l : (↑⌊10*x⌋₊:ℝ) < 56 := by linarith
    exact ⟨⌊10*x⌋₊,by exact_mod_cast l,by linarith,Or.inl (by linarith)⟩
  exact ⟨55,by decide,by norm_num; linarith,Or.inr (by norm_num)⟩

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
theorem arithmetic (ok : (List.range 5).all batch = true) : p.FirstPsArithmetic := by
  intro Z z
  have r := mul_pos p.cp0 p.hr
  have q := mul_le_mul_of_nonneg_left p.rm p.cp0.le
  obtain ⟨l,h,lh,ll,hh⟩ := segments (x := 1000*(c*R)) (by positivity) (by linarith [p.cap])
  obtain ⟨d,dd,dl,du⟩ := bins (sub_nonneg.mpr z)
  have k := p.mNat
  have t := List.all_eq_true.mp ok p.h.m (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp (show edges.all (fun q => row p.h.m q.1 q.2) = true from t) (l,h) lh
  have good : check p.h.m l h d = true :=
    List.all_eq_true.mp (show (List.range 56).all (check p.h.m l h) = true from e)
      d (List.mem_range.mpr dd)
  refine ⟨box p.h.m l h d,?_,?_,?_,du,?_,?_⟩
  · change rho (621*l) ≤ c*R
    unfold rho; push_cast; linarith
  · change c*R ≤ rho (621*h)
    unfold rho; push_cast; linarith
  · change Z ≤ curr (bank p.h.m h)-(d:ℝ)/10
    linarith [p.bank_bound hh]
  · intro n hn
    by_cases a : l = 0
    · simp [box,a] at hn
    · simp [box,a] at hn
      rw [← hn]
      exact p.coeff_bound ll a
  · have he : p.H = curr (fh p.h.m)-1 := by unfold curr; rw [p.Hcast]; ring
    have n : Grid.loss p.h.m ≤ 3250000 := by unfold Grid.loss; omega
    have y := (Grid.upper (l := l) (h := h) (d := d) (show p.M = 3.25+p.F by rfl)
      p.Fcast he n 24 le_rfl).2
    unfold check at good
    have u : (↑(run p.h.m l h d 24).2:ℝ)+24*width p.h.m < 24*1965*max 1400 (l:ℝ) := by
      exact_mod_cast of_decide_eq_true good
    rw [p.Bcast] at u
    unfold scale at y
    linarith only [y,u,p.cmin ll]
#print axioms arithmetic
end Path
end Delay
