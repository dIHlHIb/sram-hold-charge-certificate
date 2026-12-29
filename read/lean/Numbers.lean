import Inputs

/- Every voltage is in V except the contract keys marked mV.
   The inputs module is rendered from the checked decimal contract. -/
namespace Read
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def n := rows - 1
def leak := n * idleMax
def coupling := n * crossReady * (2 * readyDev)
def cm := capMin + n * slopeMin
def cp := capMax + n * slopeMax
def swing := evalQMax - lowQMin
def j (w : Q) := lineBudget * w + coupling
def hDown := release + ((highMax + leak)*flightEnd + riseCharge + j 5) / cm
def lDown := release + ((mixMax + leak)*flightEnd +
  baseAlpha*(zMax + readyZ + 5*nodeBudget) + riseCharge + j 5) / cm
def overshoot := release + (swing + highMax*flightEnd + j 5) / cm

def baseL (s w : Q) :=
  mixMin*(s-riseBy) - baseAlpha*(zMax-zMin+nodeBudget*(w-1)) - swing - j w
def baseH (t w : Q) := (highMax+leak)*t - highFall + j w
def coarse (s t w : Q) := baseL s w/cp - baseH t w/cm - 2*release

def back := 1 - hDown - weak - (swing+j 4)/cm
def small := capMin + n*senseMin
def big := capMax + n*senseMax
def low (s w : Q) := readMix*(s-riseBy) - readAlpha*(crossingZ + nodeBudget*(1+w)) +
  readQL - startQMax - j w
def high (s w : Q) := highMax*s + n*(idleMix*s + idleAlpha*(2*readyZ + nodeBudget*w)) +
  readQH - startQMin + j w
def score (s w : Q) := low s w / big - high s w / small - 2*release
def slope := readMix / big - (highMax + n*idleMix) / small

def first := idleMax*delay + lowMax*(riseBy-delay)
def cap := capMax+n*slopeMin
def before := (first + rows*highMax*riseBy + 2*coupling + evalQMax-startQMin +
  startQMax-highQMin)/cap - 2*release
def slowL (t : Q) := first + slowMix*(t-riseBy) + slowAlpha*(zMax-zMin-nodeBias*(t-riseBy)) +
  n*highMax*t + coupling - lineBias*t + slowQL - startQMin
def slowH (t : Q) := startQMax-slowQH + highMax*t + coupling - lineBias*t
def early (t : Q) := slowL t/cap - (-(slowH t/cap)) - 2*release
def slowRateL := (slowMix-slowAlpha*nodeBias+n*highMax-lineBias)/cap
def slowRateH := (lineBias-highMax)/cap

-- Horner evaluation of the positive degree-24 Taylor polynomial.
def poly (x : Q) : Nat → Q
  | 0 => 1
  | k+1 => 1 + x * poly x k / ((Int.ofNat (24-k)) : Q)
def decay (x : Q) := 1 / poly x 24
def cf := capMin+rows*slopeMin
def rho := (capMin+rows*slopeMax)/cf
def rate := conductance/(capMax+rows*slopeMax)
def err := n*crossReady*readyDev + crossRecover*recoverDev
def atten := decay (rate*window)
def pulse := lineBudget/(1-atten)
def common := (2*err + pulse)/cf
def tail := common + (leak+recoverMax)/rate/cf
def down (d : Q) := rho*lDown*d + tail
def up (d : Q) := rho*overshoot*d + common
def factor := decay (rate*recharge)

def Sign (s w : Q) := 0 < low s w ∧ 0 < high s w
def CoarseSign (s t w : Q) := 0 < baseL s w ∧ 0 < baseH t w
def target29 : Q := 50322/1000000
def target35 : Q := 69205/1000000
def target34 : Q := 50890/1000000
def miss : Q := 49990/1000000
def nextError : Q := 2619/1000000

/-- These are hypotheses of the abstract proof, discharged separately below. -/
structure Arithmetic : Prop where
  schedule : rows = 64 ∧ window = 10 ∧ riseBy = 10 ∧ plateauEnd = 40 ∧ flightEnd = 44 ∧
    readyBy = 16 ∧ recharge = 40 ∧ conductance = 25
  budgets : nodeBudget = 5/100 ∧ lineBudget = 1/10 ∧ nodeBudget/window = 5000/1000000
  contact : faceMargin = 48/1000000 ∧ nodeBudget/window+faceMargin = 5048/1000000
  levels : railLimit = 32/100 ∧ railLimit < 1/2 ∧ release = 3/1000
  spans : lowQMin ≤ highQMin ∧ startQMax ≤ evalQMax ∧ evalQMax-startQMin ≤ riseCharge ∧
    flatQHigh+highFall ≤ startQMin ∧ baseAlpha = 1/2
  loads : 0 < cm ∧ cm ≤ cp ∧ 0 < small ∧ small ≤ big ∧ 0 < cf ∧ 0 < cap
  evalH : hDown < 1-highFloor/1000
  evalL : lDown < 1-lowFloor/1000
  evalUp : overshoot < lineTop/1000-1
  worst : 0 < hDown ∧ hDown ≤ lDown ∧ 0 < overshoot ∧ lowFloor ≤ highFloor
  launch : release < 1-highFloor/1000 ∧ release < 1-lowFloor/1000 ∧ release < lineTop/1000-1
  original : CoarseSign 35 flightEnd 5 ∧ 52018/1000000 < coarse 35 flightEnd 5
  fixed34 : CoarseSign 34 plateauEnd 4 ∧ target34 < coarse 34 plateauEnd 4
  fixed35 : CoarseSign 35 plateauEnd 4 ∧ 54045/1000000 < coarse 35 plateauEnd 4
  backward : prefixFloor/1000 < back
  start : readyZ < crossingZ ∧ highMax ≤ idleMix
  unbroken : 0 < zMin+(29-riseBy)*restore-3*nodeBudget
  longSuffix : 0 < window*restore-3*nodeBudget
  shortSuffix : 0 < restore ∧ -nodeBudget < 0
  rising : 0 < slope ∧ (highMax + n*idleMix)/small < readMix/big
  firstBand : Sign 29 3 ∧ target29 < score 29 3
  secondBand : Sign 30 4 ∧ target29 < score 30 4 ∧ 52226/1000000 < score 30 4
  lateBand : Sign 35 4 ∧ target35 < score 35 4
  large : target29 < weak ∧ target35 < weak
  bias : 0 < delay ∧ delay < riseBy ∧ nodeBias*window ≤ nodeBudget ∧
    lineBias*window ≤ lineBudget ∧ 0 < lineBias ∧ 0 < nodeBias
  earlySigns : 0 < slowL 10 ∧ 0 < slowL 22 ∧ 0 < slowH 10 ∧ 0 < slowH 22
  earlyBound : before < miss ∧ early 10 < early 22 ∧ early 22 < miss ∧ miss < 1/20
  slowSlope : slowRateH < slowRateL
  steady : 0 < atten ∧ lineBudget < pulse ∧ lineBudget + atten*pulse = pulse
  transient : 0 < rho*lDown ∧ 0 < rho*overshoot
  positive : 0 < rate ∧ 0 < decay (rate*window) ∧ decay (rate*window) < 1 ∧
    0 < factor ∧ factor < 1 ∧ 0 < rho
  idleLow : down 1 < 1-lowFloor/1000
  idleHigh : up 1 < lineTop/1000-1
  restored : down factor < nextError ∧ up factor < nextError ∧ nextError < release

theorem checked : Arithmetic := by
  constructor <;> (try unfold Sign) <;> (try unfold CoarseSign) <;> decide +kernel

#print axioms checked
end Read
