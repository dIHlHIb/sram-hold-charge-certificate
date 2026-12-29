import Numbers

namespace Capacity
open Port
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Scalar checks for the parts whose dynamical arguments stay on paper.
Voltage now in V and time in ps. Use the two extreme loads. -/
def rev := smaller 0 (smaller IHLo ILLo)
def lowC (k : Q) := 90+(64-k)*dMin
def highC (k : Q) := 110+(64-k)*dMax
def pulseCost (k : Q) := 1/10 + 2*(64-k)*ready*crossSlope
def sigA := natQ (coeff signal_aHi)/1000
def sigB := natQ (coeff signal_bHi)/1000
def adverse (k : Q) := 6/100 + lineRate - (k-1)*rev
def rebound (k : Q) :=
  k*(larger QHHi QLHi - smaller above930_QHLo above930_QLLo) + pulseCost k
def drive := signalLo - (sigA+sigB)*nodeRate
def signalMargin (k t : Q) := drive*(t-10) - adverse k*t -
  spread sigA sigB - (sigA+sigB)*(5/100) - rebound k - (73/1000)*highC k

def c0 (k : Q) := lowC k + k*recSlope
def c1 (k : Q) := highC k + k*larger rec_H_ddHi rec_L_ddHi
def cross (k : Q) := (64-k)*ready*crossSlope + k*recovery*recCross
def leakage (k : Q) := (64-k)*iMax + k*recMax

theorem portSigns :
    isolated signal_aLo signal_aHi ∧ isolated signal_bLo signal_bHi ∧
    0 ≤ ILLo ∧ 0 ≤ rec_H_ILo ∧ 0 ≤ rec_L_ILo ∧
    larger (mag selected_HLo selected_HHi) (mag selected_LLo selected_LHi)
      ≤ 320000001/1000000000 ∧ ready < 35/100 ∧ recovery < 35/100 ∧
    0 < c0 8 ∧ c0 8 ≤ c1 8 ∧ 0 < cross 8 ∧ 0 < leakage 8 := by
  unfold isolated
  decide +kernel

def Extra (k : Q) :=
  -- Overshoot, all H, one or more L, then a common recovery comparison.
  lineRate - k*rev < 4/100 ∧ k*swing+pulseCost k < 8/100*lowC k ∧
  k*IHHi+(64-k)*iMax+lineRate < 4/100 ∧
  k*(plateau_QHHi-at990_QHLo)+pulseCost k < 2/100*lowC k ∧
  adverse k < plateau_ILLo ∧ rebound k < 4/100*lowC k ∧
  adverse k < drive ∧ 40296/100000 < signalMargin k 50 ∧
  c0 8 ≤ c0 k ∧ c1 k ≤ c1 8 ∧ cross k ≤ cross 8 ∧ leakage k ≤ leakage 8

theorem comparisons (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 8) : Extra (natQ k) := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst k <;> unfold Extra <;> decide +kernel

-- Horner evaluation of the positive Taylor polynomial through degree 24.
def poly (x : Q) : Nat → Q
  | 0 => 1
  | i+1 => 1 + x*poly x i / natQ (24-i)
def decay (x : Q) := 1 / poly x 24
def lambda := 40/c1 8
def releaseError (t : Q) :=
  ((29/100)*c1 8*decay (lambda*t) + 2*cross 8 + leakage 8/lambda +
    (1/10)/(1-decay (10*lambda))) / c0 8
def restoredUV : Nat := 2979

theorem recoveryCheck :
    0 < lambda ∧ 0 < decay (10*lambda) ∧ decay (10*lambda) < 1 ∧
    0 < decay (24*lambda) ∧ decay (24*lambda) < 1 ∧
    releaseError 24 < natQ restoredUV / 1000000 ∧ restoredUV < 3000 := by
  decide +kernel

theorem controls : signalMargin 8 49 < 0 ∧ 3/1000 < releaseError 23 := by
  decide +kernel

#print axioms portSigns
#print axioms comparisons
#print axioms recoveryCheck
#print axioms controls
end Capacity
