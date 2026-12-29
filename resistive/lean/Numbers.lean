import Pair

noncomputable section
namespace Resistive
open Set Form
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- k and m count selected terminals here and remotely. -/
def loads (k m : ℕ) (W r j support : ℤ) : Pair :=
  ⟨100160 + k*W, 160 + m*W, k*r + (36-(k : ℤ))*j + 10000 - support,
    m*r + (36-(m : ℤ))*j⟩

def dropTest (k m : ℕ) := loads k m 1365000 772467 402 3300000
def riseTest (k m : ℕ) := loads k m 452000 507 0 40000
def highTest (k m : ℕ) := loads k m 380000 1 402 40000
def lowTest (k m : ℕ) (remote : Bool) : Pair :=
  let p := loads k m 176000 507 0 (-60000)
  let f (b : Bool) : ℤ := if remote = b then 1 else 0
  ⟨p.b₀ + 842000*f false, p.b₁ + 842000*f true,
    p.d₀ + 218890 - 528750*f false, p.d₁ + 218890 - 528750*f true⟩
def restore : Pair := ⟨100580,580,-28000,22000⟩

/-- Each entry is a signed voltage slack. For max(a,b) < L check both. -/
def guardGaps (p : Pair) (floor limit : ℤ) : List Form :=
  let room := nv limit - nv floor
  [room - p.err false, room + p.w - p.err false,
   room - p.err true, room - p.w - p.err true]

def highGaps (p : Pair) (k : ℕ) : List Form :=
  let saved : Form := ⟨0,100000*277000*k,0⟩
  let room := nv 29396000 - p.err false + saved
  [room - nv 10100000, room - nv 4500000 + p.w]

def lowGaps (p : Pair) : List Form :=
  [nv 75100000 + p.w - nv 55000000, nv 100000000 - nv 75100000 - p.w,
   nv (-74212000) - nv (-109900000) - p.err false]

def recoveryGaps : List Form :=
  let staticRoom := nv 300000000 - nv 295000000
  let finalRoom := nv 4175000 - nv 1500000
  let v := nv 490160
  let remote : Form := ⟨v.a,0,7000*490160*18/50⟩
  [staticRoom - restore.err false,staticRoom - restore.w - restore.err true,
   finalRoom - v - restore.err false,finalRoom - remote - restore.w - restore.err true]

def checks (k m : ℕ) (remote : Bool) : List (Pair × List Form) :=
  [(dropTest k m, guardGaps (dropTest k m) 150100000 294706000),
   (riseTest k m, guardGaps (riseTest k m) 10100000 51468000),
   (highTest k m, highGaps (highTest k m) k),
   (lowTest k m remote, lowGaps (lowTest k m remote)), (restore,recoveryGaps)]

def allowed (k m : ℕ) (remote : Bool) :=
  decide (k+m ≤ 4 ∧ 0 < if remote then m else k)
def audit (k m : ℕ) (remote : Bool) :=
  (checks k m remote).all fun entry => entry.1.good && entry.2.all Form.positive

theorem allSplits :
    (List.range 5).all (fun k => (List.range 5).all fun m =>
      [false,true].all (fun r => !allowed k m r || audit k m r)) = true := by
  decide +kernel

theorem twoTap {c R : ℝ} (hc : 70 ≤ c) (hr : R ∈ Ioc (0 : ℝ) 0.020)
    (k m : ℕ) (cap : k+m ≤ 4) (r : Bool) (chosen : 0 < if r then m else k)
    (p : Pair) (gaps : List Form) (mem : (p,gaps) ∈ checks k m r) :
    p.good ∧ 0 < p.level ∧
    p.D false + p.D true < 0 ∧
    p.D false < (1/R)*(-p.offset c R + p.level/(1.035*c) - p.B true/c) ∧
    p.D true < (1/R)*(p.offset c R + p.level/(1.035*c) - p.B false/c) ∧
    ∀ f ∈ gaps, 0 < f.value c R := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp allSplits k (List.mem_range.mpr (by omega))) m
    (List.mem_range.mpr (by omega))) r (by cases r <;> simp)
  have h : audit k m r := by simpa [allowed,cap,chosen] using a
  obtain ⟨good,z⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ mem)
  have pos : 0 < p.level := by
    change p.good = true at good
    simp only [Pair.good,decide_eq_true_eq] at good
    have b : (0 : ℝ) < p.b₀ := by exact_mod_cast good.1
    have d : (0 : ℝ) < p.b₁ := by exact_mod_cast good.2.1
    simp [Pair.level, Pair.B]; positivity
  obtain ⟨l,i,j⟩ := Pair.margins (p := p) good (by linarith : 0 < c) hr.1
  exact ⟨good,pos,l,i,j,fun f hf => Form.sound hc hr f (List.all_eq_true.mp z f hf)⟩

/-- An example of reading the exact slack list as a maximum in volts. -/
theorem guardBound {c R : ℝ} {p : Pair} {floor limit : ℤ}
    (h : ∀ f ∈ guardGaps p floor limit, 0 < f.value c R) :
    max ((floor : ℝ)/10^9 + max (-p.offset c R) 0 + (p.level+p.B false)/c)
        ((floor : ℝ)/10^9 + max (p.offset c R) 0 + (p.level+p.B true)/c) <
      (limit : ℝ)/10^9 := by
  simp [guardGaps,Pair.w_eq,Pair.err_eq] at h
  norm_num
  rcases le_total (p.offset c R) 0 with w|w
  · rw [max_eq_left (neg_nonneg.mpr w),max_eq_right w]
    constructor <;> linarith
  · rw [max_eq_right (neg_nonpos.mpr w),max_eq_left w]
    constructor <;> linarith

theorem restoreOffset {c R : ℝ} (hc : 70 ≤ c) (hr : 0 < R) : 0 < restore.offset c R := by
  have cp : 0 < c := by linarith
  norm_num [Pair.offset,Pair.B,Pair.D,restore]
  positivity

theorem costs {R : ℝ} (hr : R ∈ Ioc (0 : ℝ) 0.020) :
    (0.185 : ℝ)/70 < 0.00265 ∧ 82.6*0.00265 = (0.21889 : ℝ) ∧
    (82.6 : ℝ)*0.16 < 40-18 ∧ 82.6*0.16*(1+18*R) < 18 ∧
    (0.022 : ℝ)+0.010-40*0.0015 = -0.028 ∧
    (0.0015 : ℝ)+0.295 > 0.295 ∧
    (0.055 : ℝ)+ (0.300-0.295) < 0.100 := by
  norm_num
  linarith [hr.2]

theorem decay {t : ℝ} (ht : 40 ≤ t) : 0.295 * Real.exp (-0.16*t) < 0.000490160 := by
  have u := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.8) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at u
  have p := pow_le_pow_left₀ (by norm_num) u 8
  rw [← Real.exp_nat_mul] at p
  have m := p.trans (Real.exp_le_exp.mpr (by norm_num; linarith : (↑(8 : ℕ) : ℝ)*(4/5) ≤ 0.16*t))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith
end Resistive
