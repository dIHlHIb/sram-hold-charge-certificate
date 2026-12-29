import Numbers
import History

namespace Read
variable {T : Type} [LE T] {c : Axis T}

/-- The ordered scalar operations used below. The intended interpretation
    of inc a t r is (t-a)*r. All rational casts here are exact. -/
structure Scale (c : Axis T) where
  q : Q → T
  add : T → T → T
  mul : Q → T → T
  addMono : ∀ {a b x y}, a ≤ b → x ≤ y → add a x ≤ add b y
  mulMono : ∀ {a b k}, 0 < k → a ≤ b → mul k a ≤ mul k b
  sum : ∀ p r, add (q p) (q r) = q (p+r)
  product : ∀ p r, mul p (q r) = q (p*r)
  inc : T → T → Q → T
  strict : ∀ {x y}, x < y → ¬ q y ≤ q x
  diff : ∀ x y, c.sub (q x) (q y) = q (x-y)
  flip : ∀ {x y z}, c.sub x y ≤ z → c.sub x z ≤ y
  cancel : ∀ {x y u v}, v ≤ u → c.sub x y ≤ c.sub (add x u) (add y v)
  increasing : ∀ {a t p r}, a ≤ t → p < r → inc a t p ≤ inc a t r

theorem Scale.mono (m : Scale c) {x y : Q} (h : x < y) : m.q x ≤ m.q y :=
  (c.total _ _).resolve_right (m.strict h)

def num (i : Nat) : Q := (Int.ofNat i : Q)
def InBand (c : Axis T) (a t : T) (s : Nat) := During (c.shift a s) (c.shift a 40) t
def Restricted (m : Scale c) (b : T → T) (a t : T) :=
  ∀ u, During a t u → m.q (prefixFloor/1000) ≤ b u

/-- Integral comparisons on an arbitrary strobe. They apply only after
    closing the full evaluation box. The two drops are from release.
    The endpoints of the last negative interval give the three z cases. -/
structure Sample (m : Scale c) (u : Noise c) (a t signal : T) where
  flatSpent : ∀ s, During (c.shift a 10) t s → Paid u s t 3
  spent : ∀ w, t ≤ c.shift a (10*w) → ∀ s, During a t s → Paid u s t w
  bL : T → T
  bH : T
  z : T
  dl : T
  dh : T
  orientation : signal = c.sub bH (bL t)
  skew : c.sub (c.sub dl dh) (m.q (2*release)) ≤ signal
  highLine : m.q (1-hDown) ≤ bH
  rebound : ∀ u, During a t u → c.sub (bL t) (bL u) ≤ m.q ((swing+j 4)/cm)
  lastZero : (∀ s, During (c.shift a 10) t s → Paid u s t 3) → Restricted m bL a t →
    m.q (zMin+(29-riseBy)*restore-3*nodeBudget) ≤ z ∨
    (0 < restore → m.q (-nodeBudget) ≤ z) ∨
    m.q (window*restore-3*nodeBudget) ≤ z
  integrate : Restricted m bL a t → m.q (-nodeBudget) ≤ z →
    readyZ < crossingZ → highMax ≤ idleMix →
    ∀ s w : Nat, 29 ≤ s → c.shift a s ≤ t → t ≤ c.shift a (10*w) →
      (∀ b, During a t b → Paid u b t w) → Sign (num s) (num w) →
      m.add (m.q (low (num s) (num w)/big)) (m.inc (c.shift a s) t (readMix/big)) ≤ dl ∧
      dh ≤ m.add (m.q (high (num s) (num w)/small))
        (m.inc (c.shift a s) t ((highMax+n*idleMix)/small))
  basic : c.shift a 34 ≤ t → Paid u a t 4 → Paid u (c.shift a 10) t 3 → CoarseSign 34 plateauEnd 4 →
    m.q (baseL 34 4/cp) ≤ dl ∧ dh ≤ m.q (baseH plateauEnd 4/cm)

variable {m : Scale c} {a t v : T} {u : Noise c}
namespace Sample

theorem prefixBound (h : Arithmetic) (x : Sample m u a t v) (hv : v ≤ m.q weak) :
    Restricted m x.bL a t := by
  rw [x.orientation] at hv
  have atEnd := c.trans (c.subMono x.highLine (c.refl _)) (m.flip hv)
  rw [m.diff] at atEnd
  intro u hu
  have k := c.trans (c.subMono atEnd (c.refl _)) (m.flip (x.rebound u hu))
  rw [m.diff] at k
  exact c.trans (m.mono h.backward) k

theorem endpoint (h : Arithmetic) (x : Sample m u a t v) (r : Restricted m x.bL a t) :
    m.q (-nodeBudget) ≤ x.z := by
  rcases x.lastZero x.flatSpent r with neg|short|long
  · exact c.trans (m.mono h.shortSuffix.2) (c.trans (m.mono h.unbroken) neg)
  · exact short h.shortSuffix.1
  · exact c.trans (m.mono h.shortSuffix.2) (c.trans (m.mono h.longSuffix) long)

theorem byWindow (h : Arithmetic) (x : Sample m u a t v)
    (s w : Nat) (start : 29 ≤ s) (past : c.shift a s ≤ t) (cost : t ≤ c.shift a (10*w))
    (goal : Q) (cut : goal < weak) (sign : Sign (num s) (num w))
    (margin : goal < score (num s) (num w)) : m.q goal ≤ v := by
  rcases c.total v (m.q weak) with hv|hv
  · have r := prefixBound h x hv
    obtain ⟨l,u⟩ := x.integrate r (endpoint h x r) h.start.1 h.start.2 s w start past cost (x.spent w cost) sign
    have k := c.trans (m.cancel (m.increasing past h.rising.2)) (c.subMono l u)
    rw [m.diff] at k
    have z := c.trans (c.subMono k (c.refl _)) x.skew
    rw [m.diff] at z
    exact c.trans (m.mono margin) z
  · exact c.trans (m.mono cut) hv

theorem from29 (h : Arithmetic) (x : Sample m u a t v) (b : InBand c a t 29) :
    m.q target29 ≤ v := by
  rcases c.total t (c.shift a 30) with before30|after30
  · exact byWindow h x 29 3 (by decide) b.1 before30 _ h.large.1 h.firstBand.1 h.firstBand.2
  · exact byWindow h x 30 4 (by decide) after30 b.2 _ h.large.1 h.secondBand.1 h.secondBand.2.1

theorem from35 (h : Arithmetic) (x : Sample m u a t v) (b : InBand c a t 35) :
    m.q target35 ≤ v :=
  byWindow h x 35 4 (by decide) b.1 b.2 _ h.large.2 h.lateBand.1 h.lateBand.2

theorem from34 (h : Arithmetic) (x : Sample m u a t v) (b : InBand c a t 34) :
    m.q target34 ≤ v := by
  obtain ⟨l,u⟩ := x.basic b.1
    (x.spent 4 b.2 a ⟨c.refl _, c.trans (c.forward _ _) b.1⟩)
    (x.flatSpent _ ⟨c.refl _, c.trans (c.mono _ (by decide : 10 ≤ 34)) b.1⟩) h.fixed34.1
  have k := c.trans (c.subMono (c.subMono l u) (c.refl _)) x.skew
  rw [m.diff,m.diff] at k
  exact c.trans (m.mono h.fixed34.2) k
end Sample

/-- The adverse corner uses a different, upper comparison. On the plateau
    its affine excess over the 22 ps value has nonpositive sign. -/
structure Corner (m : Scale c) (a : T) (signal : T → T) where
  dl : T → T
  dh : T → T
  fixedSkew : ∀ t, signal t ≤ c.sub (c.sub (dl t) (dh t)) (m.q (2*release))
  edge : ∀ t, During a (c.shift a 10) t → signal t ≤ m.q before
  flat : ∀ t, During (c.shift a 10) (c.shift a 22) t →
    0 < slowL 10 → 0 < slowL 22 → 0 < slowH 10 → 0 < slowH 22 →
    m.add (dl t) (m.inc t (c.shift a 22) slowRateL) ≤ m.q (slowL 22/cap) ∧
    m.q (-(slowH 22/cap)) ≤ m.add (dh t) (m.inc t (c.shift a 22) slowRateH)

theorem through22 (h : Arithmetic) {signal : T → T} (x : Corner m a signal)
    (b : During a (c.shift a 22) t) : ¬ m.q miss ≤ signal t := by
  intro bad
  rcases c.total t (c.shift a 10) with earlyTime|lateTime
  · exact m.strict h.earlyBound.1 (c.trans bad (x.edge t ⟨b.1,earlyTime⟩))
  · obtain ⟨l,r,u,w⟩ := h.earlySigns
    obtain ⟨ld,hd⟩ := x.flat t ⟨lateTime,b.2⟩ l r u w
    have k := c.trans (m.cancel (m.increasing b.2 h.slowSlope)) (c.subMono ld hd)
    have z := c.trans (x.fixedSkew t) (c.subMono k (c.refl _))
    rw [m.diff,m.diff] at z
    exact m.strict h.earlyBound.2.2.1 (c.trans bad z)

#print axioms through22
end Read
