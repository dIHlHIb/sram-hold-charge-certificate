import Cut

noncomputable section
namespace Resistive
open Set

/-- Multiply the voltage by 7·10^12. The two variable coordinates are
    70/c and 50 R. A larger box including zero is safe for voltage tests. -/
structure Form where
  a : ℤ
  x : ℤ
  z : ℤ

namespace Form
instance : Add Form := ⟨fun f g => ⟨f.a+g.a,f.x+g.x,f.z+g.z⟩⟩
instance : Sub Form := ⟨fun f g => ⟨f.a-g.a,f.x-g.x,f.z-g.z⟩⟩
def nv (n : ℤ) : Form := ⟨7000*n,0,0⟩
def value (c R : ℝ) (f : Form) : ℝ :=
  (f.a + f.x * (70/c) + f.z * (50*R)) / 7000000000000
def positive (f : Form) : Bool := decide (0 < f.a + min 0 f.x + min 0 f.z)

variable {c R : ℝ}
theorem coord (i : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((min 0 i : ℤ) : ℝ) ≤ i * u := by
  rcases le_total 0 i with h|h
  · rw [min_eq_left h,Int.cast_zero]
    exact mul_nonneg (by exact_mod_cast h) hu.1
  · rw [min_eq_right h]
    simpa using mul_le_mul_of_nonpos_left hu.2 (by exact_mod_cast h : (i : ℝ) ≤ 0)

theorem sound (hc : 70 ≤ c) (hr : R ∈ Ioc (0 : ℝ) 0.020) (f : Form)
    (h : f.positive) : 0 < f.value c R := by
  have cp : 0 < c := by linarith
  have a := coord f.x (show 70/c ∈ Icc (0 : ℝ) 1 from
    ⟨by positivity, (div_le_one cp).mpr hc⟩)
  have b := coord f.z (show 50*R ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  have d : 0 < (f.a : ℝ) + ((min 0 f.x : ℤ) : ℝ) + ((min 0 f.z : ℤ) : ℝ) := by
    simp only [positive,decide_eq_true_eq] at h
    exact_mod_cast h
  exact div_pos (by linarith) (by norm_num)

@[simp] theorem diff (f g : Form) : (f-g).value c R = f.value c R - g.value c R := by
  change value _ _ ⟨_,_,_⟩ = _
  simp [value]; ring

@[simp] theorem plus (f g : Form) : (f+g).value c R = f.value c R + g.value c R := by
  change value _ _ ⟨_,_,_⟩ = _
  simp [value]; ring

@[simp] theorem volts (n : ℤ) : (nv n).value c R = (n : ℝ)/1000000000 := by
  simp [nv,value]; ring
end Form

/-- Widths in millionths of a fC, rates in millionths of a mA. -/
structure Pair where
  b₀ : ℤ
  b₁ : ℤ
  d₀ : ℤ
  d₁ : ℤ

namespace Pair
def B (p : Pair) (i : Bool) : ℝ := ((if i then p.b₁ else p.b₀ : ℤ) : ℝ)/1000000
def D (p : Pair) (i : Bool) : ℝ := ((if i then p.d₁ else p.d₀ : ℤ) : ℝ)/1000000
def level (p : Pair) := 1.035 * (p.B false + p.B true) / 2
def offset (p : Pair) (c R : ℝ) :=
  (R * (p.D true - p.D false) + (p.B false - p.B true)/c)/2
def w (p : Pair) : Form := ⟨0,50000*(p.b₀-p.b₁),70000*(p.d₁-p.d₀)⟩
def err (p : Pair) (i : Bool) : Form :=
  ⟨0,50*(1035*(p.b₀+p.b₁) + 2000*(if i then p.b₁ else p.b₀)),0⟩
def good (p : Pair) : Bool := decide (0 < p.b₀ ∧ 0 < p.b₁ ∧ p.d₀+p.d₁ < 0)

theorem w_eq (p : Pair) (c R : ℝ) : p.w.value c R = p.offset c R := by
  simp [w,Form.value,offset,D,B]; ring
theorem err_eq (p : Pair) (c R : ℝ) (i : Bool) :
    (p.err i).value c R = (p.level + p.B i)/c := by
  cases i <;> simp [err,Form.value,level,B] <;> ring

def line (R : ℝ) (hr : 0 < R) : Graph Bool where
  g := fun i j => if i = j then 0 else 1/R
  sym := by intros; simp [eq_comm]
  passive := by intros; split <;> positivity

variable {p : Pair} {c R E : ℝ}
theorem margins (good : p.good) (hc : 0 < c) (hr : 0 < R) :
    p.D false + p.D true < 0 ∧
    p.D false < (1/R)*(-p.offset c R + p.level/(1.035*c) - p.B true/c) ∧
    p.D true < (1/R)*(p.offset c R + p.level/(1.035*c) - p.B false/c) := by
  have n : p.D false + p.D true < 0 := by
    simp only [Pair.good,decide_eq_true_eq] at good
    have e : (p.d₀ : ℝ) + p.d₁ < 0 := by exact_mod_cast good.2.2
    simp [D]; linarith
  have a : p.level/(1.035*c) = (p.B false+p.B true)/(2*c) := by
    unfold level; field_simp; ring
  refine ⟨n,?_,?_⟩ <;> rw [a,offset,one_div,← div_eq_inv_mul,lt_div_iff₀ hr] <;>
    have m := mul_neg_of_pos_of_neg hr n <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> norm_num <;> linarith

theorem cases_two (S : Finset Bool) (h : S.Nonempty) :
    S = {false} ∨ S = {true} ∨ S = {false,true} := by
  have all : ∀ S : Finset Bool, S.Nonempty → S = {false} ∨ S = {true} ∨ S = {false,true} := by
    decide
  exact all S h

/-- The extra wire term s can pay unequal moving-reference costs. -/
theorem passes (good : p.good) (hc : 0 < c) (hr : 0 < R)
    (q : Test (line R hr))
    (k : ∀ S, S.Nonempty → q.K S = p.level)
    (l : ∀ i, q.l i = c) (u : ∀ i, q.u i = 1.035*c) (b : q.B = p.B)
    (motion : ∀ t ∈ Icc 0 E, ∃ s, q.T true t = q.T false t + p.offset c R + R*s ∧
      q.D false t ≤ p.D false - s ∧ q.D true t ≤ p.D true + s) : q.Pass E := by
  intro S ne t ht
  obtain ⟨s,e,d₀,d₁⟩ := motion t ht
  obtain ⟨n,a,h⟩ := margins good hc hr
  have j := k {false,true} (by simp)
  have f := k {false} (by simp)
  have g := k {true} (by simp)
  have fc : ({false} : Finset Bool)ᶜ = {true} := by decide
  have gc : ({true} : Finset Bool)ᶜ = {false} := by decide
  have ac : ({false,true} : Finset Bool)ᶜ = ∅ := by decide
  have v : insert true ({false} : Finset Bool) = {false,true} := by decide
  have rs : 1/R*(R*s) = s := by field_simp
  rcases cases_two S ne with rfl|rfl|rfl
  · simp only [fc,Finset.sum_singleton,Test.inside,Test.outside,Finset.erase_singleton,
      v,f,j,q.empty,l,u,b,line, Bool.false_eq_true, if_false,e,sub_zero,sub_self,zero_add]
    linarith
  · simp only [gc,Finset.sum_singleton,Test.inside,Test.outside,Finset.erase_singleton,
      g,j,q.empty,l,u,b,line, Bool.true_eq_false, if_false,e,sub_zero,sub_self,zero_add]
    linarith
  · simp [ac]; linarith
end Pair
end Resistive
