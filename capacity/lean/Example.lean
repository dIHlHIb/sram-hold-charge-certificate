import Integer
import Cycles
import Pulse

namespace Capacity.Example
set_option maxRecDepth 4096

/-- Every channel spends its full window at a constant rate. -/
def noise : Noise Int := fun _ t => t
theorem full : Budget integers noise := by
  intro i
  exact ⟨fun h => h,fun a => by change a+10-a ≤ 10; omega⟩

def pick (i : Fin 4) : Row := ⟨i.val,by omega⟩
def voltage (t : Int) : Int :=
  if t % 100 = 50 then 850 else if t % 100 = 51 then 849 else 1000

def demo : Run integers 4 where
  v := fun _ => voltage
  start := fun i => 100*i
  stop := fun i => 100*i+51
  count := fun _ => 4
  pick := fun _ => pick
  size := fun _ => by decide
  distinct := by
    intro _ i j eq
    exact Fin.ext (congrArg (fun r : Row => r.val) eq)
  length := by intro i; change 100*(i : Int)+50 ≤ 100*i+51; omega
  waitTime := by intro i; change 100*(i : Int)+51+24 ≤ 100*((i+1 : Nat) : Int); omega

/-- One ps at 3.300 mA. Four draws of 0.85 fC, 0.02 fC idle,
0.01 fC withdrawal and 0.01 fC kick give a 1 mV drop on 140 fF. -/
def load (d : Int) : Slice Int 4 where
  cap := 140000000000000000
  draw := fun _ => 850000000000000000*d
  leakage := 20000000000000000*d
  withdrawal := 10000000000000000*d
  kick := 10000000000000000*d
  residual := 0
  source := 3300000000000000000*d

theorem loaded (j : Side) (a b : Int) (d : b-a = 0 ∨ b-a = 1) :
    Protected integers noise j pick 3300 a b (load (b-a)) ∧
    (load (b-a)).Balance integers 850 (850-(b-a)) := by
  constructor
  · constructor
    · change integers.n (cMin 4) ≤ 140000000000000000
      decide +kernel
    · intro i
      right
      simp only [area,noise,load]
      rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
    · simp only [area,noise,load]
      rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
    · rcases d with h|h <;> rw [h] <;> decide +kernel
  · rcases d with h|h <;> rw [h] <;> unfold Slice.Balance Slice.net <;> decide +kernel

theorem minimum (t : Int) : 849 ≤ voltage t := by
  unfold voltage
  split <;> (try split ) <;> omega

theorem ready (i : Nat) : demo.Ready i := by
  intro j
  change 997 ≤ voltage (100*i)
  unfold voltage
  split <;> (try split ) <;> omega

theorem near (i : Nat) (e : Int) (he : During (demo.start i) (demo.stop i) e)
    (h : voltage e ≤ 850) :
    e = 100*i+50 ∨ e = 100*i+51 := by
  change 100*(i : Int) ≤ e ∧ e ≤ 100*i+51 at he
  unfold voltage at h
  split at h <;> (try split at h ) <;> omega

theorem laws (i : Nat) : Local demo noise 3300 i := by
  constructor
  · constructor
    · intro _ t _ j h
      change voltage t ≤ 710 at h
      have := minimum t
      omega
    · intro _ e he j h
      have time := near i e he h
      refine ⟨100*i+50,?_,?_,?_⟩
      · change 100*(i : Int) ≤ 100*i+50 ∧ 100*i+50 ≤ e
        omega
      · change voltage (100*i+50) = 850
        unfold voltage
        split <;> omega
      · intro w hw
        change 100*(i : Int)+50 ≤ w ∧ w ≤ e at hw
        change voltage w ≤ 850
        unfold voltage
        split <;> (try split ) <;> omega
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
    obtain ⟨hp,eq⟩ := loaded j a b (by omega)
    refine ⟨load (b-a),hp,?_⟩
    change (load (b-a)).Balance integers (voltage a) (voltage b)
    rwa [atA,vb]
  · constructor
    · intro _ t _ j h
      change voltage t ≤ 700 at h
      have := minimum t
      omega
    · intro _ e _ j h
      change voltage e ≤ 710 at h
      have := minimum e
      omega
  · intro _ _ j a b seg
    have h : voltage a = 710 := seg.2.2.2.1
    have := minimum a
    omega
  · intro _ _ _ t ht j
    change 100*(i : Int)+51+24 ≤ t ∧ t ≤ 100*((i+1 : Nat) : Int) at ht
    change 1000000 ≤ 1000*voltage t+2979
    unfold voltage
    split <;> (try split) <;> omega

theorem exampleRun : ∀ i, demo.Ready i ∧ demo.Eval i ∧ demo.Off i :=
  fourRows noise demo full (ready 0) laws

/-- The active suffix obligations really occur on every cycle. -/
theorem live : Suffix demo.v (demo.start 0) (demo.stop 0)
    (integers.n 710) (integers.n 850) false 50 51 := by
  refine ⟨by unfold During; decide,?_,by unfold During; decide,by decide,?_⟩
  · intro t _ _
    change 710 ≤ voltage t
    have := minimum t
    omega
  · intro w hw
    change 50 ≤ w ∧ w ≤ 51 at hw
    have : w = 50 ∨ w = 51 := by omega
    rcases this with e|e <;> subst w <;> decide

#print axioms laws
#print axioms live
#print axioms exampleRun
end Capacity.Example
