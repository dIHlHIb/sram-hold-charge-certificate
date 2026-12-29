import Axis
import Numbers

namespace Capacity
abbrev Row := Fin 64
abbrev Side := Bool
abbrev Channel := Sum Side (Row × Bool)
abbrev Noise (T : Type) := Channel → T → T
variable {T : Type} [LE T] [Add T] [Sub T] [Mul T] {s : Axis T}
def Budget (s : Axis T) (q : Noise T) := ∀ i, Windows s (q i)

/-- Charge terms on a single slice. The disturbance is positive for
withdrawal. The kick is *final minus initial* selected drain charge. -/
structure Slice (T : Type) (k : Nat) where
  cap : T
  draw : Fin k → T
  leakage : T
  withdrawal : T
  kick : T
  residual : T
  source : T

variable {k : Nat}
def Slice.net (x : Slice T k) (s : Axis T) :=
  s.sum k x.draw + x.leakage + x.withdrawal + x.kick + x.residual
def Slice.Balance (x : Slice T k) (s : Axis T) (u v : T) :=
  x.cap*(u-v) + x.source = x.net s

def area (q : Noise T) (i : Channel) (a b : T) := q i b - q i a

/-- Per-row integrated port hypotheses, on a suffix at or below 850 mV.
First alternative H. Second alternative L, retaining the two separate
disturbance integrals. The idle and endpoint bounds are column totals. -/
structure Protected (s : Axis T) (q : Noise T) (side : Side) (pick : Fin k → Row)
    (m : Nat) (a b : T) (x : Slice T k) : Prop where
  capacitance : s.n (cMin k) ≤ x.cap
  selected : ∀ i, x.draw i ≤ s.n (ticks Port.IHHi)*(b-a) ∨
    x.draw i ≤ s.bill (ticks Port.loadHi) (ticks (spread aU bU)) (b-a) +
      (s.n wa * area q (.inr (pick i, false)) a b +
       s.n wb * area q (.inr (pick i, true)) a b)
  idle : x.leakage ≤ s.n (leak k)*(b-a)
  disturbance : x.withdrawal ≤ s.n line * area q (.inl side) a b
  endpoints : x.kick ≤ s.n (kick k)
  coupling : x.residual ≤ s.n (error k)
  clamp : s.n (supply m)*(b-a) ≤ x.source

variable {m : Nat} {x : Slice T k} {q : Noise T} {side : Side} {pick : Fin k → Row}
    {a b u v : T}

theorem Protected.demand (h : Protected s q side pick m a b x) (bud : Budget s q)
    (ab : a ≤ b) : x.net s ≤ s.bill (need k) (burst k) (b-a) := by
  have cost := fun r i => s.charge r ((bud i).affine ab)
  have perRow : ∀ i, x.draw i ≤ s.bill loadRate loadCost (b-a) := by
    intro i
    rcases h.selected i with high | low
    · exact s.trans high (s.trans (s.right (s.nonneg ab) (s.mono highCovered))
        (s.increase (s.positive _)))
    · have hi := s.trans low (s.add (s.refl _) (s.add
        (cost wa (.inr (pick i,false))) (cost wb (.inr (pick i,true)))))
      rw [s.collect,s.collect] at hi
      exact hi
  have idleBound := h.idle
  rw [s.flow] at idleBound
  have kickBound := h.endpoints
  rw [s.fixed _ (b-a)] at kickBound
  have couplingBound := h.coupling
  rw [s.fixed _ (b-a)] at couplingBound
  have all := s.add (s.add (s.add (s.add (s.sumUpper perRow) idleBound)
    (s.trans h.disturbance (cost line (.inl side)))) kickBound) couplingBound
  rw [s.collect,s.collect,s.collect,s.collect] at all
  simp only [Nat.add_zero] at all
  exact all

theorem barrier {r z c top bottom p : Nat} (order : bottom ≤ top)
    (rate : r < p) (head : z < c*(top-bottom)) (ab : a ≤ b)
    (cap : s.n c ≤ x.cap) (src : s.n p*(b-a) ≤ x.source)
    (demand : x.net s ≤ s.bill r z (b-a)) (eq : x.Balance s u v)
    (start : s.n top ≤ u) : ¬ v ≤ s.n bottom := by
  intro bad
  have drop := s.sub start bad
  rw [s.minus order] at drop
  have paid := s.lower cap drop
  have source := s.trans (s.right (s.nonneg ab) (s.mono (Nat.le_of_lt rate))) src
  have cover := s.add paid source
  rw [eq] at cover
  have over := s.trans cover demand
  unfold Axis.bill at over
  rw [s.comm (_ * _) (s.n z)] at over
  exact s.strict head (s.cancel over)

/-- A drop from 850 to 710 mV consumes more charge than is available,
even if the suffix lasts arbitrarily long. -/
theorem floor (test : Sufficient m k) (bud : Budget s q) (ab : a ≤ b)
    (h : Protected s q side pick m a b x) (eq : x.Balance s u v)
    (start : s.n 850 ≤ u) : ¬ v ≤ s.n 710 :=
  barrier (by decide) test.1 test.2 ab h.capacitance h.clamp (h.demand bud ab) eq start

/-- In precharge every drain is idle or recovering. Gate motion is zero
and all cross terms are included in the residual. -/
structure Resting (s : Axis T) (q : Noise T) (side : Side) (k : Nat)
    (a b : T) (y : Slice T 0) : Prop where
  capacitance : s.n (offCap k) ≤ y.cap
  idle : y.leakage ≤ s.n (offLoad k)*(b-a)
  disturbance : y.withdrawal ≤ s.n line * area q (.inl side) a b
  gates : y.kick = s.n 0
  coupling : y.residual ≤ s.n (offError k)
  restore : s.n (supply 3600)*(b-a) ≤ y.source

theorem offFloor {y : Slice T 0} (test : Restores k) (bud : Budget s q) (ab : a ≤ b)
    (h : Resting s q side k a b y) (eq : y.Balance s u v)
    (start : s.n 710 ≤ u) : ¬ v ≤ s.n 700 := by
  apply barrier (by decide) test.1 test.2 ab h.capacitance h.restore _ eq start
  have noise := s.trans h.disturbance (s.charge line ((bud (.inl side)).affine ab))
  have load := h.idle
  rw [s.flow] at load
  have e := h.coupling
  rw [s.fixed _ (b-a)] at e
  have price := s.add (s.add load noise) e
  rw [s.collect, s.collect, Nat.add_zero, Nat.zero_add] at price
  unfold Slice.net
  rw [Axis.sum,h.gates,s.zero,s.comm (s.n 0),s.zero]
  exact price

#print axioms Protected.demand
#print axioms floor
#print axioms offFloor
end Capacity
