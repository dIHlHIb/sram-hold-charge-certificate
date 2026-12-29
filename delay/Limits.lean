import Pair
noncomputable section
namespace Delay
set_option maxHeartbeats 900000
structure Test where
  (B L i j : ℝ)
namespace Test
def d (q : Test) := level q.B q.L
def w (q : Test) (c R : ℝ) := shift c R q.B q.L q.i q.j
def A (q : Test) (c R : ℝ) := 1.0101+max 0 (-q.w c R)
def T (q : Test) (c R : ℝ) := max 0.008 (0.0045-q.w c R)
def Valid (q : Test) := 0 < q.B ∧ 0 < q.L ∧ q.i+q.j < 0
theorem eq (q : Test) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    2*c*q.w c R = c*R*(q.j-q.i)+q.B-q.L := by
  unfold w shift; field_simp; ring
end Test

def over (k l : ℝ) : Test :=
  ⟨0.20016+0.452*k,0.00016+0.452*l,0.000507*k-0.030,0.000507*l⟩
def high (k l : ℝ) : Test :=
  ⟨0.20016+0.380*k,0.00016+0.380*l,0.000001*k+(36-k)*0.000402-0.0295,
    0.000001*l+(36-l)*0.000402⟩
namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
def rise := over p.h.k p.f.k
def hi := high p.h.k p.f.k
theorem rise_limits : p.rise.Valid ∧
    c*p.rise.A c R + p.rise.d + p.rise.B < c*1.053636 ∧
    c*(p.rise.A c R + p.rise.w c R) + p.rise.d + p.rise.L < c*1.053636 := by
  have n := Nat.cast_nonneg (α := ℝ) p.h.k
  have m := Nat.cast_nonneg (α := ℝ) p.f.k
  have k := p.count
  have cp := p.hc
  have rp := mul_pos p.cp0 p.hr
  have u := mul_le_mul_of_nonneg_left p.rm p.cp0.le
  have j : 0 ≤ p.rise.j-p.rise.i ∧ p.rise.j-p.rise.i ≤ 0.033 := by
    simp only [rise,over]; constructor <;> linarith
  have x := mul_nonneg rp.le j.1
  have y := mul_le_mul_of_nonneg_left j.2 rp.le
  have a := p.rise.eq p.cp0 R
  constructor
  · simp only [Test.Valid,rise,over]; exact ⟨by linarith,by linarith,by linarith⟩
  unfold Test.A Test.d level
  rw [mul_add c 1.0101, mul_max_of_nonneg _ _ p.cp0.le,
    mul_add c (1.0101+_),mul_add c 1.0101,mul_max_of_nonneg _ _ p.cp0.le]
  simp only [rise,over] at a x y ⊢
  rcases le_total 0 (c * -(over p.h.k p.f.k).w c R) with l|l
  · unfold over at l; rw [mul_zero,max_eq_right l]; constructor <;> linarith
  · unfold over at l; rw [mul_zero,max_eq_left l]; constructor <;> linarith
theorem high_limits : p.hi.Valid ∧
    c*p.hi.T c R + p.hi.d + (0.20016+0.103*p.h.k) < c*0.029507 := by
  have n := Nat.cast_nonneg (α := ℝ) p.h.k
  have m := Nat.cast_nonneg (α := ℝ) p.f.k
  have k := p.count
  have cp := p.hc
  have rp := mul_pos p.cp0 p.hr
  have j : 0 ≤ p.hi.j-p.hi.i := by simp only [hi,high]; linarith
  have x := mul_nonneg rp.le j
  have a := p.hi.eq p.cp0 R
  constructor
  · simp only [Test.Valid,hi,high]; exact ⟨by linarith,by linarith,by linarith⟩
  unfold Test.T Test.d level
  rw [mul_max_of_nonneg _ _ p.cp0.le,← lt_sub_iff_add_lt,← lt_sub_iff_add_lt,max_lt_iff]
  simp only [hi,high] at a x ⊢
  constructor <;> linarith
end Path
end Delay
