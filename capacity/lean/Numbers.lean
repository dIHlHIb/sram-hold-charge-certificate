import Inputs

namespace Capacity
open Port
set_option maxRecDepth 4096

def larger (x y : Q) := if x < y then y else x
def smaller (x y : Q) := if x < y then x else y
def mag (a b : Q) := larger (-a) b
def natQ (n : Nat) : Q := (Int.ofNat n : Q)

/- The coefficients are integers in the per-thousand unit. Check both
endpoints and the two adjacent integers before using the recovered value. -/
def coeff (hi : Q) := hi.val.num.toNat / hi.val.den
def isolated (lo hi : Q) : Prop :=
  let v := natQ (coeff hi)
  v ≤ 1000 ∧ v-1 < lo ∧ lo ≤ v ∧ v ≤ hi ∧ hi < v+1

def aU := natQ (coeff load_aHi) / 1000
def bU := natQ (coeff load_bHi) / 1000
def aF := natQ (coeff fast_aHi) / 1000
def bF := natQ (coeff fast_bHi) / 1000
def spread (a b : Q) := a*(zLHi-zLLo) + b*(zHHi-zHLo)
def ready := larger (mag ready_HLo ready_HHi) (mag ready_LLo ready_LHi)
def crossSlope := larger (mag idle_H_dsLo idle_H_dsHi) (mag idle_L_dsLo idle_L_dsHi)
def swing := larger QHHi QLHi - smaller QHLo QLLo
def iMax := larger idle_H_IHi idle_L_IHi
def iMin := smaller idle_H_ILo idle_L_ILo
def dMax := larger idle_H_ddHi idle_L_ddHi
def dMin := smaller idle_H_ddLo idle_L_ddLo
def recovery := larger (mag recovery_HLo recovery_HHi) (mag recovery_LLo recovery_LHi)
def recCross := larger (mag rec_H_dsLo rec_H_dsHi) (mag rec_L_dsLo rec_L_dsHi)
def recMax := larger rec_H_IHi rec_L_IHi
def recSlope := smaller rec_H_ddLo rec_L_ddLo
def nodeRate : Q := (5/100)/10
def lineRate : Q := (1/10)/10

/- Exact change of units. The numbers fed to the ordered comparison
are in 10⁻¹⁸ mA, 10⁻¹⁸ fC and 10⁻¹⁵ fF, with voltage in mV. -/
def atto : Nat := 1000000000000000000
def femto : Nat := 1000000000000000
def toUnits (scale : Nat) (q : Q) := (q * natQ scale).val.num.toNat
def ticks := toUnits atto
def slope := toUnits femto
def exactAt (scale : Nat) (q : Q) := natQ (toUnits scale q) / natQ scale = q

theorem inputsChecked :
    isolated load_aLo load_aHi ∧ isolated load_bLo load_bHi ∧
    isolated fast_aLo fast_aHi ∧ isolated fast_bLo fast_bHi ∧
    0 < dMin ∧ dMin ≤ dMax ∧ 0 ≤ iMin ∧ iMin ≤ iMax ∧
    IHHi ≤ loadHi ∧ 0 < loadHi ∧ 0 < fastLo ∧
    nodeRate*10 = 5/100 ∧ lineRate*10 = 1/10 := by
  unfold isolated
  decide +kernel

theorem exactUnits :
    exactAt atto loadHi ∧ exactAt atto IHHi ∧ exactAt atto (spread aU bU) ∧
    exactAt atto (aU*nodeRate) ∧ exactAt atto (bU*nodeRate) ∧
    exactAt atto lineRate ∧ exactAt atto iMax ∧ exactAt atto iMin ∧
    exactAt atto swing ∧ exactAt atto (2*ready*crossSlope) ∧
    exactAt atto (fastLo+(aF+bF)*nodeRate) ∧ exactAt atto (spread aF bF) ∧
    exactAt atto (QLHi-QLLo) ∧ exactAt femto dMin ∧ exactAt femto dMax ∧
    exactAt atto (2*recovery*recCross) ∧ exactAt atto recMax ∧ exactAt femto recSlope ∧
    ticks (40*(1-71/100)) ≥ ticks (40*(9/100)) ∧ ticks (40*(9/100)) = 3600*femto ∧
    atto = 1000*femto ∧ ticks (33/10) = 3300*femto ∧ ticks (6213/1000) = 6213*femto := by
  unfold exactAt
  decide +kernel

def idle (k : Nat) := 64-k
def error (k : Nat) := idle k * ticks (2*ready*crossSlope)
def cMin (k : Nat) := 90*femto + idle k*slope dMin
def cFast (k : Nat) := 90*femto + idle k*slope dMax
def leak (k : Nat) := idle k*ticks iMax
def base (k : Nat) := idle k*ticks iMin
def line := ticks lineRate
def wa := ticks (aU*nodeRate)
def wb := ticks (bU*nodeRate)
def loadRate := ticks loadHi + (wa+wb)
def loadCost := ticks (spread aU bU) + (wa*10+wb*10)
def kick (k : Nat) := k*ticks swing

def need (k : Nat) := k*loadRate + leak k + line
def burst (k : Nat) := k*loadCost + line*10 + kick k + error k
def room (k : Nat) := cMin k * (850-710)

def fastRate := ticks (fastLo+(aF+bF)*nodeRate)
def fastCost := ticks (spread aF bF)
def benefit (k : Nat) := k*ticks (QLHi-QLLo)
def sustained (k : Nat) := k*fastRate + base k + line
def bank (k : Nat) := cFast k*(1100-700) + (k*fastCost + benefit k + error k)
def supply (uA : Nat) := uA*femto
def offCap (k : Nat) := cMin k + k*slope recSlope
def offError (k : Nat) := error k + k*ticks (2*recovery*recCross)
def offLoad (k : Nat) := leak k + k*ticks recMax
def offNeed (k : Nat) := offLoad k + line
def offBurst (k : Nat) := line*10 + offError k
def offRoom (k : Nat) := offCap k * (710-700)
def Restores (k : Nat) := offNeed k < supply 3600 ∧ offBurst k < offRoom k
def Sufficient (m k : Nat) := need k < supply m ∧ burst k < room k
def Deficit (m k t : Nat) := supply m*t + bank k < sustained k*t

theorem highCovered : ticks IHHi ≤ loadRate := by decide +kernel

/-- All nonempty counts. No monotonicity assumption about the table. -/
def AllCounts (m k : Nat) := ∀ j, 1 ≤ j → j ≤ k → Sufficient m j ∧ Restores j

theorem four : AllCounts 3300 4 := by
  intro j lo hi
  have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h with h|h|h|h <;> subst j <;> unfold Sufficient Restores <;> decide +kernel

theorem eight : AllCounts 6213 8 := by
  intro j lo hi
  have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst j <;> unfold Sufficient Restores <;> decide +kernel

theorem deadlines :
    10+16 = 26 ∧ Deficit 3300 (4+1) (434-26) ∧ ¬ Deficit 3300 (4+1) (433-26) ∧
    Deficit 6213 (8+1) (10450-26) ∧ ¬ Deficit 6213 (8+1) (10449-26) := by
  unfold Deficit
  decide +kernel

#print axioms inputsChecked
#print axioms exactUnits
#print axioms four
#print axioms eight
#print axioms deadlines
end Capacity

namespace Capacity

def mixed (k : Nat) := (k-1)*loadRate + ticks Port.IHHi + leak k + line
theorem margins :
    need 4 < supply 3150 ∧ supply 3450 < sustained 5 ∧
    need 8 < supply 6213 ∧ supply 6219 < sustained 9 ∧
    mixed 5 = 3123577589000000000 ∧ mixed 5 < supply 3300 ∧
    mixed 9 = 6211835577000000000 ∧ mixed 9 < supply 6213 ∧
    burst 5 < room 5 ∧ burst 9 < room 9 ∧
    sustained 5 * (434-26) - (supply 3300 * (434-26) + bank 5) = 140189059825555530 ∧
    sustained 9 * (10450-26) - (supply 6213 * (10450-26) + bank 9) = 4453782249856850 := by
  decide +kernel

#print axioms margins
end Capacity
