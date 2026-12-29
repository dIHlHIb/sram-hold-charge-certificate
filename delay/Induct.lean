import Round
noncomputable section
namespace Delay.Grid
set_option maxHeartbeats 1000000

theorem upper {m l h d : ℕ} {M F H : ℝ} (mx : M = 3.25+F)
    (fe : F = -curr (loss m)) (he : H = curr (fh m)-1) (lm : loss m ≤ 3250000)
    (i : ℕ) (hi : i ≤ 24) :
    (box m l h d).S M F i ≤ scale (run m l h d i).1 - 8 ∧
    (box m l h d).X M F H i ≤ scale (run m l h d i).2 := by
  induction i with
  | zero =>
    rw [Box.S, Box.X,run]
    constructor
    · change curr (bank m h)-(d:ℝ)/10 ≤ scale (24*(bank m h+8000000-100000*d))-8
      have e := sub (bank m h+8000000) (100000*d)
      rw [Nat.cast_add,Nat.cast_mul] at e
      unfold scale curr
      rw [Nat.cast_mul]
      push_cast at e ⊢
      linarith
    · simp [scale]
  | succ i ih =>
    obtain ⟨s,x⟩ := ih (by omega)
    let b := box m l h d
    let y := (run m l h d i).1
    let X := (run m l h d i).2
    let j := pulse m l d i
    let t := y+j-loss m
    let W := max y t-192000000
    have z : b.S M F (i+1) ≤ scale t-8 := by
      have v : b.j M i ≤ curr j := pulse_bound (by linarith : M = 3.25-curr (loss m))
        (by omega) lm
      have a := sub (y+j) (loss m)
      rw [Nat.cast_add] at a
      rw [Box.S]
      change b.S M F i ≤ scale y-8 at s
      unfold scale at s ⊢
      unfold curr at v fe
      unfold t
      linarith only [s,a,v,fe]
    have w : b.W M F i ≤ scale W := by
      have a := sub (max y t) 192000000
      rw [Nat.cast_max] at a
      have e : scale y-8 ≤ scale W ∧ scale t-8 ≤ scale W := by
        unfold scale W
        norm_num at a
        constructor <;> linarith [le_max_left (y:ℝ) (t:ℝ),le_max_right (y:ℝ) (t:ℝ)]
      exact max_le (div_nonneg (Nat.cast_nonneg W) (by norm_num)) (max_le (s.trans e.1) (z.trans e.2))
    have f : H+b.j M i ≤ curr (fh m+j)-1 := by
      have v : b.j M i ≤ curr j := pulse_bound (by linarith : M = 3.25-curr (loss m))
        (by omega) lm
      unfold curr at v he ⊢
      rw [Nat.cast_add]
      linarith
    rw [run,Box.X]
    exact ⟨z,dom x w f⟩
end Delay.Grid
