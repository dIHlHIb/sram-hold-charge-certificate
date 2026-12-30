/- Exact numerical certificate for the comparisons in PROOF.md.
   Only positive denominators occur. All decisions use kernel reduction. -/
import Std.Internal.Rat
namespace Five
abbrev Q := Std.Internal.Rat
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def milli (x : Int) : Q := Std.Internal.mkRat x 1000
def micro (x : Int) : Q := Std.Internal.mkRat x 1000000
def M : Q := milli 3300
def r : Q := 50 / 70
def u : Q := milli 10
def h : Q := milli 30
def sink : Q := milli 50 + u + milli 1
def cut : Q := 70 * (milli 890 - milli 700) + h
def rise : Q := milli 10
def wire : Q := 50 * (milli 1100 - milli 700)
def xL : Q := milli 20760
def xU : Q := milli 20820
def zU : Q := milli 21400
def g0 : Q := milli (-1600)
def w0 : Q := milli 44100

def loadOK (n shunt : Q) : Bool :=
  shunt + n * (7977 / 10000) == 70 &&
  decide (shunt + n * (8623 / 10000) ≤ 70 * milli 1035) &&
  decide (70 * milli 1035 ≤ milli 82600)

def launch : Bool :=
  loadOK 1 (692023 / 10000) && loadOK 5 (660115 / 10000) &&
  decide (rise < 10 ∧ 80 < (84 : Q) ∧ 84 ≤ (80 : Q) + 4) &&
  decide (10 * milli 5 ≤ milli 50 ∧ 10 * u ≤ milli 100) &&
  decide (xL - (sink + wire)*rise > cut) &&
  decide (xU + zU + (M-u+5*3)*rise < w0) &&
  decide (2*(zU+(wire+5*3)*rise)+g0 < w0) &&
  decide (xL + 21 - (sink+5*3)*rise > 41) &&
  decide (xL - zU - (sink+2*wire+5*3)*rise > g0) &&
  decide (5*(milli 728 + milli 164 * milli 400) + sink < milli 4100) &&
  decide (41 - 3*milli 4100 + g0 > 2*cut)
theorem start_ok : launch = true := by decide +kernel

-- Test S=W and 2Z+g=W on each linear piece, as well as G=g
-- for controllers with bounded sinking. The final Boolean selects a >= 3.
def early (a e W g v b dt : Q) (late : Bool) (nextW nextG : Q) : Bool :=
  let ge := g+b*dt
  let w := W-v*dt
  let delta := 2*r*(ge+e+h)
  decide (nextW = w ∧ nextG = ge) &&
  decide (0 < dt ∧ 0 < b ∧ b < v ∧ w+ge > 2*cut) &&
  decide (5*a-(milli 60-u)>v) &&
  decide (10*a-delta>v+b) &&
  decide (5*a-sink-delta>b) &&
  (!late || decide (5*a-(M-u) ≥ milli 220))

def steps : Bool :=
  early (milli 656) (milli 2600) w0 g0 (milli 3200) (milli 600) 1 false (milli 40900) (-1) &&
  early (milli 684) (milli 2160) (milli 40900) (-1) (milli 3200) (milli 600) 1 false (milli 37700) (milli (-400)) &&
  early (milli 693) (milli 1900) (milli 37700) (milli (-400)) (milli 3300) (milli 400) 1 false (milli 34400) 0 &&
  early (milli 702) (milli 1680) (milli 34400) 0 (milli 3300) (milli 280) 1 true (milli 31100) (milli 280) &&
  early (milli 704) (milli 1560) (milli 31100) (milli 280) (milli 3300) (milli 280) 1 true (milli 27800) (milli 560) &&
  early (milli 706) (milli 1450) (milli 27800) (milli 560) (milli 3300) (milli 280) (1/2) true (milli 26150) (milli 700)
theorem pieces_ok : steps = true := by decide +kernel

def Wlast := milli 26150
def ρ : Q := 100 / (100 + 5*milli 164)
def k : Q := (1-ρ)*r
def beginY := milli 26160
def entry : Bool :=
  decide (w0-2*milli 3200-(7/2)*milli 3300 = Wlast) &&
  decide (g0+2*milli 600+milli 400 = 0) &&
  decide (milli 280 > milli 220 ∧ 2*cut - milli 220*(5/2) < Wlast) &&
  decide (0<ρ ∧ ρ<1 ∧ 0<k) &&
  decide (50*(1-ρ) = 5*ρ*milli 164-50*(1-ρ)) &&
  decide (Wlast + (1-ρ)*milli 400 < beginY)
theorem entry_ok : entry = true := by decide +kernel

-- Positive Taylor sum through degree six. Multiply the transport
-- comparison by k to avoid division by any computed deficit.
def p6 (t : Q) : Q := 1+t*(1+t/2*(1+t/3*(1+t/4*(1+t/5*(1+t/6)))))
def D (a e : Q) : Q := ρ*5*a-(M-u)-k*(e+h)
def move (a e dt y z : Q) : Bool :=
  let d := D a e
  decide (d > 0 ∧ dt > 0 ∧ z > 0 ∧ k*y+d < (k*z+d)*p6 (k*dt))
def A := micro 710500
def E := milli 1150
def Y74 := milli 4820
def transfer : Bool :=
  move (micro 707400) (milli 1410) (5/2) beginY (milli 25263) &&
  move (micro 709100) (milli 1290) 3 (milli 25263) (milli 24176) &&
  move (micro 710000) (milli 1210) 5 (milli 24176) (milli 22382) &&
  move A E 58 (milli 22382) Y74
theorem transfer_ok : transfer = true := by decide +kernel

def length := milli 5990
def v := milli 240
def m := milli 121
def limit := milli 3400
def terminal : Bool :=
  decide (rise+11/2+5/2+3+5+58+length=80) &&
  decide (Y74+h < 5*ρ) &&
  decide (Y74 < limit+v*length ∧ v < D A E+k*limit) &&
  decide ((1+ρ)*r > milli 1420 ∧ (1+ρ)*m > v) &&
  decide (r*(limit+E+h)-5*A < -m) &&
  decide (5 < milli 4*p6 (milli 1420*length) ∧ milli 4 < milli 90)
theorem terminal_ok : terminal = true := by decide +kernel

theorem certificate :
    launch = true ∧ steps = true ∧ entry = true ∧ transfer = true ∧ terminal = true :=
  ⟨start_ok, pieces_ok, entry_ok, transfer_ok, terminal_ok⟩
#print axioms certificate
end Five
