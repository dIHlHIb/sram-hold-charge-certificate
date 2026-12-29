import Steps
import Grid
noncomputable section
namespace Delay.Grid
set_option maxHeartbeats 1200000

theorem ceil (a b : ℕ) (p : 0 < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  have h : a < up a b * b := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le
theorem sub (a b : ℕ) : (a:ℝ)-(b:ℝ) ≤ ↑(a-b) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a-b+b by omega)

def scale (x : ℕ) : ℝ := (x:ℝ)/24000000
def curr (x : ℕ) : ℝ := (x:ℝ)/1000000
def rho (x : ℕ) : ℝ := (x:ℝ)/621000

theorem den_cast (r : ℕ) :
    (↑(max 1200000 (24*r+600000)) : ℝ) = 621000*den (rho r) := by
  unfold den rho u
  push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 621000)]
  congr 1 <;> ring

theorem delta_bound (W X a r : ℕ) :
    scale W + rho r*(curr a-1) - u*scale X ≤ den (rho r)*scale (delta W X a r) := by
  have h := (sub (621000*W+24*r*a) (1200000*X+24*r*1000000)).trans
    (ceil _ (max 1200000 (24*r+600000)) (by omega))
  rw [den_cast] at h
  change _ ≤ (delta W X a r : ℝ)*(621000*den (rho r)) at h
  push_cast at h
  unfold scale curr u
  rw [show rho r = (r:ℝ)/621000 by rfl] at *
  linarith only [h]

theorem dom {W X a l h : ℕ} {w x j : ℝ} (x0 : x ≤ scale X) (w0 : w ≤ scale W)
    (j0 : j ≤ curr a-1) :
    x+inc (rho (621*l)) (rho (621*h)) (w-u*x) j ≤ scale (X+addX W X a l h) := by
  let d := addX W X a l h
  have dn : 0 ≤ scale d := by unfold scale; positivity
  have eq : scale (X+addX W X a l h) = scale X+scale d := by
    unfold scale d; push_cast; ring
  have f (r : ℕ) (g : delta W X a r ≤ d) :
      (w-u*x+rho r*j)/den (rho r) ≤ scale X+scale d-x := by
    have p : u ≤ den (rho r) := le_max_left _ _
    have q : scale (delta W X a r) ≤ scale d :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr g) (by norm_num)
    rw [div_le_iff₀ (upos.trans_le p)]
    have n : 0 ≤ rho r := by unfold rho; positivity
    linarith only [w0,delta_bound W X a r,
      mul_le_mul_of_nonneg_left q (upos.le.trans p),
      mul_le_mul_of_nonneg_right p (sub_nonneg.mpr x0),
      mul_le_mul_of_nonneg_left j0 n]
  have b : bend (rho (621*l)) (rho (621*h)) = rho (min (621*h) (max (621*l) 25000)) := by
    unfold bend rho u
    push_cast
    rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 621000),
      ← max_div_div_right (by norm_num : (0:ℝ) ≤ 621000)]
    norm_num
  rw [eq,add_comm x,← le_sub_iff_add_le]
  unfold inc
  dsimp only
  rw [b]
  exact max_le (by linarith) (max_le (f _ (le_max_left _ _))
    (max_le (f _ ((le_max_left _ _).trans (le_max_right _ _)))
      (f _ ((le_max_right _ _).trans (le_max_right _ _)))))

def box (m l h d : ℕ) : Box where
  l := rho (621*l)
  h := rho (621*h)
  Z0 := curr (bank m h) - (d:ℝ)/10
  D1 := ((d:ℝ)+1)/10
  n := if l = 0 then none else some (curr (coeff m l))

theorem pulse_bound {m l h d i : ℕ} {M : ℝ} (e : M = 3.25-curr (loss m))
    (hi : i ≤ 24) (lm : loss m ≤ 3250000) :
    (box m l h d).j M i ≤ curr (pulse m l d i) := by
  have a := ceil (65*(2400000*(d+1)+(3250000-loss m)*(24-i))) 2688 (by norm_num)
  have b := ceil (coeff m l*(24-i)) 24 (by norm_num)
  let z := up (65*(2400000*(d+1)+(3250000-loss m)*(24-i))) 2688
  let v := up (coeff m l*(24-i)) 24
  change _ ≤ (z:ℝ)*2688 at a
  change _ ≤ (v:ℝ)*24 at b
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul _ (24-i),Nat.cast_sub lm,Nat.cast_sub hi] at a
  rw [Nat.cast_mul,Nat.cast_sub hi] at b
  push_cast at a b
  rw [e]
  have p : 81.25/140*(((d:ℝ)+1)/10+(3.25-curr (loss m))*(1-(i:ℝ)/24)) ≤ curr z := by
    unfold curr; linarith only [a]
  have q : curr (coeff m l)*(1-(i:ℝ)/24) ≤ curr v := by
    unfold curr; linarith only [b]
  unfold Box.j pulse curr
  dsimp only [box]
  rw [Nat.cast_min,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000),
    ← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
  refine min_le_min (by norm_num) (min_le_min p ?_)
  by_cases n : l = 0
  · norm_num [n]
  · simp only [if_neg n]; exact q
end Delay.Grid
