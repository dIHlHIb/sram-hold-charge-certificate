import Pair
noncomputable section
namespace Resistive
open Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrated local conservation. phi is the time integral of voltage
    above the bottom of the guard. draw includes endpoint corrections. -/
structure Balance (G : Graph ι) (S : Finset ι) (t V L M C A : ℝ) where
  cap : ι → ℝ
  drop : ι → ℝ
  phi : ι → ℝ
  draw : ι → ℝ
  supply : ι → ℝ
  time : 0 ≤ t
  width : 0 ≤ V
  positive : ∀ i ∈ S, 0 ≤ cap i
  total : ∑ i ∈ S, cap i ≤ C
  guard : ∀ i ∈ S, drop i ≤ V
  range : ∀ i, phi i ∈ Icc 0 (V*t)
  demand : L*t - A ≤ ∑ i ∈ S, draw i
  policy : ∑ i ∈ S, supply i ≤ M*t
  conservation : ∀ i ∈ S, cap i * drop i = draw i - supply i + G.flow phi i

def Graph.cross (G : Graph ι) (S : Finset ι) := ∑ i ∈ S, ∑ j ∈ Sᶜ, G.g i j

theorem necessary {G : Graph ι} {S : Finset ι} {t V L M C A : ℝ}
    (b : Balance G S t V L M C A) :
    t * (L-M-V*G.cross S) ≤ V*C+A := by
  have wire : -(V*t)*G.cross S ≤ ∑ i ∈ S, G.flow b.phi i := by
    rw [G.cancel,Graph.cross,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [(b.range i).1,(b.range j).2]) (G.passive i j)
  have store : ∑ i ∈ S, b.cap i*b.drop i ≤ C*V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b.total b.width)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (b.guard i hi) (b.positive i hi)
  rw [Finset.sum_congr rfl b.conservation,Finset.sum_add_distrib,Finset.sum_sub_distrib] at store
  linarith only [store,wire,b.demand,b.policy]

/-- Endpoint intervals for the fast suffix. k selected lows, n idle drains.
    Quantities below are expressed in mA, fC and fF. -/
def fast (k n bias : ℝ) :=
  k*(0.686815713 + 0.005*(0.516+0.116)) + n*0.000000035 + bias
def cap (n shunt : ℝ) := shunt+n*0.862240186
def cost (k n : ℝ) :=
  k*((0.979945290-0.201506088) + 0.516*(1.191350479+0.370557001) +
      0.116*(1.177531317+0.236395987)) + 2*n*0.055000001*0.000037665

theorem five {G : Graph Bool} {D : ℝ} (ht : 434 ≤ D)
    (b : Balance G Finset.univ (D-26) 0.40 (fast 5 59 0.01) 3.300
      (cap 59 90) (cost 5 59)) : False := by
  have h := necessary b
  rw [show G.cross Finset.univ = 0 by simp only [Graph.cross,Finset.compl_univ,Finset.sum_empty,Finset.sum_const_zero]] at h
  norm_num [fast,cap,cost] at h
  linarith

theorem remoteBound {R D : ℝ} {hr : 0 < R}
    (b : Balance (Pair.line R hr) {true} (D-26) 0.40 (fast 4 28 0) 0
      (cap 28 45) (cost 4 28)) :
    (D-26)*(2.759903832 - 0.40/R) < 34.651 := by
  have h := necessary b
  have e : ({true} : Finset Bool)ᶜ = {false} := by decide
  norm_num [Graph.cross,e,Pair.line,fast,cap,cost] at h
  simp only [div_eq_mul_inv] at *
  norm_num at *
  linarith

theorem fourRemote {R D : ℝ} {hr : 0 < R} (r : 0.160 ≤ R) (ht : 160 ≤ D)
    (b : Balance (Pair.line R hr) {true} (D-26) 0.40 (fast 4 28 0) 0
      (cap 28 45) (cost 4 28)) : False := by
  have h : 0.40/R ≤ 2.5 := (div_le_iff₀ hr).mpr (by linarith)
  have w := mul_le_mul_of_nonneg_left h (show 0 ≤ D-26 by linarith)
  linarith only [remoteBound b,w,ht]

/-- One junction, one selected H. Conductive draw and outward wire
    charge can together remove at most the right-hand rate times t. -/
theorem edge {t R b Q₀ Q₁ draw wire : ℝ} (hr : 0 < R)
    (hi : b ≤ 1.10) (start : 0.880753542 ≤ Q₀) (stop : Q₁ ≤ 0.704485384)
    (load : draw ≤ 0.000000531*t) (out : wire ≤ (0.40/R)*t)
    (eq : (110/64)*(b-1) + Q₁-Q₀ = -draw-wire) :
    0.004393158 ≤ (0.40/R+0.000000531)*t ∧ 0 < 0.004393158/(0.40/R+0.000000531) := by
  constructor
  · linarith
  · positivity

end Resistive
