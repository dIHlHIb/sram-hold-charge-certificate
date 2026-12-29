import Round
noncomputable section
namespace Delay.Path
open Grid
set_option maxHeartbeats 1200000
variable {c R E D τ : ℝ} (p : Path c R E D τ)
theorem mNat : p.h.m ≤ 4 := by exact_mod_cast p.m4
theorem Bcast : (width p.h.m:ℝ) = 1000000*p.B := by
  unfold width B
  push_cast
  ring
theorem Brcast : (Grid.remote p.h.m:ℝ) = 1000000*p.B' := by
  have n := p.mNat
  unfold Grid.remote B'
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
theorem Gcast : (gain p.h.m:ℝ) = 1000000000*p.G := by
  unfold gain G
  push_cast
  ring
theorem Hcast : (fh p.h.m:ℝ) = 1000000*(p.H+1) := by
  have n := p.mNat
  unfold fh H
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
theorem Fcast : p.F = -curr (Grid.loss p.h.m) := by
  unfold Grid.loss F curr
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem bank_bound {h : ℕ} (hi : 1000*(c*R) ≤ h) : p.K ≤ curr (Grid.bank p.h.m h) := by
  have a := ceil (1035*(max 743400000000 (h*gain p.h.m) +
    1000000*(width p.h.m+100000))) 1000000000 (by norm_num)
  let x := up (1035*(max 743400000000 (h*gain p.h.m) +
    1000000*(width p.h.m+100000))) 1000000000
  change _ ≤ (x:ℝ)*1000000000 at a
  push_cast at a
  rw [p.Gcast,p.Bcast] at a
  have g : 0 ≤ p.G := by unfold G; positivity
  have f : 1000000000000*max (0.009*c) (c*R*p.G) ≤
      max 743400000000 ((h:ℝ)*(1000000000*p.G)) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000000000000)]
    exact max_le_max (by linarith [p.cap]) (by linarith [mul_le_mul_of_nonneg_right hi g])
  change p.K ≤ curr (Grid.remote p.h.m + x)
  unfold K curr
  rw [Nat.cast_add,p.Brcast]
  linarith only [a,f]

include p in
theorem cmin {l : ℕ} (lo : (l:ℝ) ≤ 1000*(c*R)) :
    max 1400 (l:ℝ) ≤ 20*c := by
  have x := mul_le_mul_of_nonneg_left p.rm p.cp0.le
  exact max_le (by linarith [p.hc]) (by linarith)

theorem coeff_bound {l : ℕ} (lo : (l:ℝ) ≤ 1000*(c*R)) (n : l ≠ 0) :
    81.25/c*p.N ≤ curr (coeff p.h.m l) := by
  have lp : 0 < (l:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n
  have rp := mul_pos p.cp0 p.hr
  have g : 0 ≤ p.G := by unfold G; positivity
  have b : 0 ≤ p.B+p.B' := add_nonneg p.bp ((show 0 ≤ p.f.B by unfold Tap.B; positivity).trans p.br)
  have e (a : ℝ) (ha : 0 ≤ a) : (l:ℝ)*(a/(c*R)) ≤ 1000*a := by
    rw [← mul_div_assoc,div_le_iff₀ rp]
    linarith only [mul_le_mul_of_nonneg_right lo ha]
  have m : 1000000000*((l:ℝ)*max (0.009*c/(c*R)) p.G) ≤
      max 743400000000 ((l:ℝ)*(1000000000*p.G)) := by
    rw [mul_max_of_nonneg _ _ lp.le,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000000000)]
    exact max_le_max (by linarith [e (0.009*c) (mul_nonneg (by norm_num) p.cp0.le),p.cap])
      (by linarith)
  have w : (l:ℝ)*p.N*1000000000 ≤
      (2250000+1000000*(p.H+1))*l*1000 +
      max 743400000000 ((l:ℝ)*(1000000000*p.G)) +
      (1000000*p.B+1000000*p.B')*1000000 := by
    unfold N
    linarith only [m,e _ b,b]
  have v := ceil (1625*((2250000+fh p.h.m)*l*1000 +
    max 743400000000 (l*gain p.h.m) + (width p.h.m+Grid.remote p.h.m)*1000000))
    (max 1400 l*l*1000) (by positivity)
  change _ ≤ (coeff p.h.m l:ℝ)*↑(max 1400 l*l*1000 : ℕ) at v
  push_cast at v
  rw [p.Hcast,p.Gcast,p.Bcast,p.Brcast] at v
  have q := mul_le_mul_of_nonneg_left (p.cmin lo)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (coeff p.h.m l)) lp.le)
  unfold curr
  rw [div_mul_eq_mul_div,div_le_iff₀ p.cp0]
  apply le_of_mul_le_mul_left _ lp
  linarith only [v,w,q]
end Delay.Path
