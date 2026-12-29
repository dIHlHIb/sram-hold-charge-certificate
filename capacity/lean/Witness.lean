import Example
import Decision

namespace Capacity.Example

/-- One comparison in recovery. The restoring current is large and
the line rises 80 mV. This tests Resting separately from demo. -/
def charging : Slice Int 0 where
  cap := 145000000000000000
  draw := fun _ => 0
  leakage := 10000000000000000
  withdrawal := 10000000000000000
  kick := 0
  residual := 0
  source := 11620000000000000000

theorem recharging : Resting integers noise false 4 51 52 charging ∧
    charging.Balance integers 710 790 := by
  constructor
  · constructor <;> decide +kernel
  · unfold Slice.Balance Slice.net
    decide +kernel

/-- A 130 fF slice with all the fast draws at their sustained rates.
Choose the source by conservation, then check its sign and cap. -/
def constantDraw (k t drop : Nat) : Slice Int k where
  cap := 130000000000000000
  draw := fun _ => (fastRate*t : Nat)
  leakage := (base k*t : Nat)
  withdrawal := (line*t : Nat)
  kick := 0
  residual := 0
  source := ((sustained k*t : Nat) : Int) - 130000000000000000*drop

def Fits (m k t : Nat) (x : Slice Int k) (u v : Int) :=
  Fast integers m t x ∧ x.Balance integers u v ∧ 0 < x.source

theorem shortPulse : Fits 6213 9 24 (constantDraw 9 24 2) 1000 998 := by
  refine ⟨?_,?_,?_⟩
  · constructor
    all_goals first | (intro i; simp only [constantDraw]; decide +kernel) | decide +kernel
  · unfold Slice.Balance Slice.net
    decide +kernel
  · decide +kernel

theorem longPulse : Fits 6213 9 (10450-26) (constantDraw 9 (10450-26) 600) 1100 500 := by
  refine ⟨?_,?_,?_⟩
  · constructor
    all_goals first | (intro i; simp only [constantDraw]; decide +kernel) | decide +kernel
  · unfold Slice.Balance Slice.net
    decide +kernel
  · decide +kernel

theorem smallerPulse : Fits 3300 5 (434-26) (constantDraw 5 (434-26) 600) 1100 500 := by
  refine ⟨?_,?_,?_⟩
  · constructor
    all_goals first | (intro i; simp only [constantDraw]; decide +kernel) | decide +kernel
  · unfold Slice.Balance Slice.net
    decide +kernel
  · decide +kernel

/-- Saturate each favorable endpoint allowance. One ps earlier, even
both guard endpoints and the cap fit the comparison inequalities. -/
def favorable (k t : Nat) : Slice Int k where
  cap := cFast k
  draw := fun _ => ((fastRate*t : Nat) : Int) - fastCost
  leakage := (base k*t : Nat)
  withdrawal := (line*t : Nat)
  kick := -((benefit k) : Int)
  residual := -((error k) : Int)
  source := ((sustained k*t : Nat) : Int) - bank k

theorem earlier :
    Fits 3300 5 (433-26) (favorable 5 (433-26)) 1100 700 ∧
    Fits 6213 9 (10449-26) (favorable 9 (10449-26)) 1100 700 := by
  constructor
  all_goals
    refine ⟨?_,?_,?_⟩
    · constructor
      all_goals first | (intro i; simp only [favorable]; decide +kernel) | decide +kernel
    · unfold Slice.Balance Slice.net
      decide +kernel
    · decide +kernel

def falling : Pair Int := fun _ t => if t ≤ 26 then 1100 else 500
theorem corner : Corner integers 8 6213 10450 falling false :=
  fun _ => ⟨_,longPulse.1,longPulse.2.1⟩

theorem leaves : ¬ Guard integers falling 10450 :=
  (both integers).2.2 falling false 10450 (by decide) corner

/-- Closed applications of both comparisons. No free model, law or
arithmetic hypothesis. These are witnesses for the interface only. -/
theorem inhabited :
    (∀ i, demo.Ready i ∧ demo.Eval i ∧ demo.Off i) ∧
    (∃ x, Protected integers noise false pick 3300 50 51 x ∧ x.Balance integers 850 849) ∧
    (¬ (849 : Int) ≤ 710) ∧ (¬ (790 : Int) ≤ 700) ∧
    (∃ x, Fits 6213 9 24 x 1000 998) ∧
    (∃ x, Fits 3300 5 (434-26) x 1100 500) ∧
    (∃ x, Fits 6213 9 (10450-26) x 1100 500) ∧ ¬ (700 : Int) ≤ 500 := by
  obtain ⟨x,h,eq⟩ := (laws 0).active (ready 0) false 50 51 live
  have charge := offFloor (four 4 (by decide) (by decide)).2 full (by decide)
    recharging.1 recharging.2 (by decide)
  exact ⟨exampleRun,⟨x,h,eq⟩,floor (four 4 (by decide) (by decide)).1 full
    (by decide) h eq (by decide),charge,⟨_,shortPulse⟩,⟨_,smallerPulse⟩,⟨_,longPulse⟩,
    nine _ longPulse.1 longPulse.2.1 (by decide)⟩

/- The same voltage trace and disturbance history at eight rows. -/
def pick8 (i : Fin 8) : Row := ⟨i.val, by omega⟩
def demo8 : Run integers 8 where
  v := demo.v
  start := demo.start
  stop := demo.stop
  count := fun _ => 8
  pick := fun _ => pick8
  size := fun _ => by decide
  distinct := by
    intro _ i j eq
    exact Fin.ext (congrArg (fun r : Row => r.val) eq)
  length := demo.length
  waitTime := demo.waitTime

/-- Eight draws of 0.790 fC plus 0.033 fC give a 1 mV drop on 140 fF in one ps. -/
def load8 (d : Int) : Slice Int 8 where
  cap := 140000000000000000
  draw := fun _ => 790000000000000000*d
  leakage := 20000000000000000*d
  withdrawal := 10000000000000000*d
  kick := 3000000000000000*d
  residual := 0
  source := 6213000000000000000*d

theorem loaded8 (j : Side) (a b : Int) (d : b-a = 0 ∨ b-a = 1) :
    Protected integers noise j pick8 6213 a b (load8 (b-a)) ∧
    (load8 (b-a)).Balance integers 850 (850-(b-a)) := by
  constructor
  · constructor
    · change integers.n (cMin 8) ≤ 140000000000000000
      decide +kernel
    · intro i
      right
      simp only [area,noise,load8]
      rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
    · simp only [area,noise,load8]
      rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
  · rcases d with h|h <;> rw [h] <;> unfold Slice.Balance Slice.net <;> decide +kernel

theorem laws8 (i : Nat) : Local demo8 noise 6213 i := by
  have old := laws i
  refine ⟨old.contacts, ?_, old.idleContacts, ?_, old.recover⟩
  · intro _ j a b seg
    obtain ⟨hb,_,ha,atA,small⟩ := seg
    have time := near i b hb (small b ⟨ha.2,Int.le_refl _⟩)
    change voltage a = 850 at atA
    change 100*(i : Int) ≤ a ∧ a ≤ b at ha
    have ta : a = 100*i+50 := by
      unfold voltage at atA
      split at atA <;> (try split at atA ) <;> omega
    have vb : voltage b = 850-(b-a) := by
      unfold voltage
      split <;> (try split ) <;> omega
    obtain ⟨hp,eq⟩ := loaded8 j a b (by omega)
    refine ⟨load8 (b-a),hp,?_⟩
    change (load8 (b-a)).Balance integers (voltage a) (voltage b)
    rwa [atA,vb]
  · intro _ _ j a b seg
    have h : voltage a = 710 := seg.2.2.2.1
    have := minimum a
    omega

theorem run8 : ∀ i, demo8.Ready i ∧ demo8.Eval i ∧ demo8.Off i :=
  ((both integers).2.1 demo8 noise full (ready 0) laws8).1

#print axioms run8
#print axioms recharging
#print axioms shortPulse
#print axioms longPulse
#print axioms smallerPulse
#print axioms earlier
#print axioms leaves
#print axioms inhabited
end Capacity.Example
