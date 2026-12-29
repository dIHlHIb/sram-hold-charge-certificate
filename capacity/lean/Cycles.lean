import Slice
import Auxiliary

namespace Capacity
variable {T : Type} [LE T] [Add T] [Sub T] [Mul T] {s : Axis T} {K m : Nat}

def During (a b t : T) := a ≤ t ∧ t ≤ b
abbrev Pair (T : Type) := Side → T → T
def Above (v : Pair T) (level a b : T) :=
  ∀ t, During a b t → ∀ j, ¬ v j t ≤ level
def Closed (v : Pair T) (level a b : T) :=
  ∀ t, During a b t → ∀ j, level ≤ v j t

/-- Two consequences of continuity on a compact interval. First contact
is joint. Last visit is for one side and may be at the endpoint. -/
def Crossings (v : Pair T) (a b low trigger : T) :=
  ((∀ j, ¬ v j a ≤ low) → ∀ t, During a b t → ∀ j, v j t ≤ low →
    ∃ e, During a t e ∧ Closed v low a e ∧ ∃ side, v side e = low) ∧
  ((∀ j, trigger ≤ v j a) → ∀ e, During a b e → ∀ j, v j e ≤ trigger →
    ∃ u, During a e u ∧ v j u = trigger ∧ ∀ w, During u e w → v j w ≤ trigger)

def Suffix (v : Pair T) (a b low trigger : T) (j : Side) (u e : T) :=
  During a b e ∧ Closed v low a e ∧ During a e u ∧ v j u = trigger ∧
    ∀ w, During u e w → v j w ≤ trigger

theorem closePhase {v : Pair T} {a b : T} {low trigger : Nat}
    (order : low < trigger) (start : ∀ j, s.n trigger ≤ v j a)
    (continuity : Crossings v a b (s.n low) (s.n trigger))
    (bound : ∀ j u e, Suffix v a b (s.n low) (s.n trigger) j u e → ¬ v j e ≤ s.n low) :
    Above v (s.n low) a b := by
  intro t ht j bad
  have init := fun i h => s.strict order (s.trans (start i) h)
  obtain ⟨e,he,prefixOK,i,touch⟩ := continuity.1 init t ht j bad
  have inside : During a b e := ⟨he.1,s.trans he.2 ht.2⟩
  obtain ⟨u,hu,last,small⟩ := continuity.2 start e inside i
    (by rw [touch]; exact s.mono (Nat.le_of_lt order))
  exact bound i u e ⟨inside,prefixOK,hu,last,small⟩ (by rw [touch]; exact s.refl _)

/-- A single clock, voltage pair and row universe across all launches.
The comparison does not need the detailed WL waveforms. -/
structure Run (s : Axis T) (K : Nat) where
  v : Pair T
  start : Nat → T
  stop : Nat → T
  count : Nat → Nat
  pick : ∀ i, Fin (count i) → Row
  size : ∀ i, 1 ≤ count i ∧ count i ≤ K
  distinct : ∀ i j k, pick i j = pick i k → j = k
  length : ∀ i, start i + s.n 50 ≤ stop i
  waitTime : ∀ i, stop i + s.n 24 ≤ start (i+1)

variable (r : Run s K) (q : Noise T)
def Run.Ready (i : Nat) := ∀ j, s.n 997 ≤ r.v j (r.start i)
def Run.Eval (i : Nat) := Above r.v (s.n 710) (r.start i) (r.stop i)
def Run.Off (i : Nat) := Above r.v (s.n 700) (r.stop i) (r.start (i+1))

/-- No floor conclusion is an input. Local port and conservation data are
required only up to a joint closed prefix. Return to 997 mV after a safe
cycle is the external recovery comparison. -/
structure Local (m : Nat) (i : Nat) : Prop where
  contacts : Crossings r.v (r.start i) (r.stop i) (s.n 710) (s.n 850)
  active : r.Ready i → ∀ j u e, Suffix r.v (r.start i) (r.stop i) (s.n 710) (s.n 850) j u e →
    ∃ x, Protected s q j (r.pick i) m u e x ∧ x.Balance s (r.v j u) (r.v j e)
  idleContacts : Crossings r.v (r.stop i) (r.start (i+1)) (s.n 700) (s.n 710)
  idle : r.Ready i → r.Eval i → ∀ j u e,
    Suffix r.v (r.stop i) (r.start (i+1)) (s.n 700) (s.n 710) j u e →
    ∃ y, Resting s q j (r.count i) u e y ∧ y.Balance s (r.v j u) (r.v j e)
  recover : r.Ready i → r.Eval i → r.Off i → ∀ t,
    During (r.stop i + s.n 24) (r.start (i+1)) t → ∀ j,
    s.n 1000000 ≤ s.n 1000*r.v j t + s.n restoredUV

theorem nextLaunch (i : Nat) (h : Local r q m i) (init : r.Ready i)
    (on : r.Eval i) (off : r.Off i) : r.Ready (i+1) := by
  intro j
  have atEnd := h.recover init on off _ ⟨r.waitTime i,s.refl _⟩ j
  rcases s.total (s.n 997) (r.v j (r.start (i+1))) with ok|bad
  · exact ok
  · have bound := s.trans atEnd (s.add (s.left (s.positive _) bad) (s.refl _))
    rw [s.times,s.plus] at bound
    have small := recoveryCheck.2.2.2.2.2
    exact False.elim (s.strict (by omega : 1000*997+restoredUV < 1000000) bound)

theorem cycle (counts : AllCounts m K) (bud : Budget s q) (i : Nat)
    (h : Local r q m i) (init : r.Ready i) : r.Eval i ∧ r.Off i ∧ r.Ready (i+1) := by
  obtain ⟨onTest,offTest⟩ := counts _ (r.size i).1 (r.size i).2
  have on : r.Eval i := by
    apply closePhase (by decide : 710 < 850)
      (fun j => s.trans (s.mono (by decide : 850 ≤ 997)) (init j)) h.contacts
    intro j u e seg
    obtain ⟨x,hx,eq⟩ := h.active init j u e seg
    exact floor onTest bud seg.2.2.1.2 hx eq (by rw [seg.2.2.2.1]; exact s.refl _)
  have off : r.Off i := by
    have stop : During (r.start i) (r.stop i) (r.stop i) :=
      ⟨s.trans (s.increase (s.positive _)) (r.length i),s.refl _⟩
    apply closePhase (by decide : 700 < 710)
      (fun j => (s.total _ _).resolve_right (on _ stop j)) h.idleContacts
    intro j u e seg
    obtain ⟨y,hy,eq⟩ := h.idle init on j u e seg
    exact offFloor offTest bud seg.2.2.1.2 hy eq (by rw [seg.2.2.2.1]; exact s.refl _)
  exact ⟨on,off,nextLaunch r q i h init on off⟩

theorem repeated (counts : AllCounts m K) (bud : Budget s q) (init : r.Ready 0)
    (n : Nat) (laws : ∀ i, i < n → Local r q m i) :
    r.Ready n ∧ ∀ i, i < n → r.Ready i ∧ r.Eval i ∧ r.Off i := by
  induction n with
  | zero => exact ⟨init,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨ready,done⟩ := ih (fun i hi => laws i (by omega))
    obtain ⟨on,off,next⟩ := cycle r q counts bud n (laws n (by omega)) ready
    refine ⟨next,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with eq|lt
    · subst i; exact ⟨ready,on,off⟩
    · exact done i lt

theorem forever (counts : AllCounts m K) (bud : Budget s q) (init : r.Ready 0)
    (laws : ∀ i, Local r q m i) : ∀ i, r.Ready i ∧ r.Eval i ∧ r.Off i :=
  fun i => (repeated r q counts bud init (i+1) (fun j _ => laws j)).2 i (by omega)

theorem fourRows (r : Run s 4) (bud : Budget s q) (init : r.Ready 0)
    (laws : ∀ i, Local r q 3300 i) : ∀ i, r.Ready i ∧ r.Eval i ∧ r.Off i :=
  forever r q four bud init laws

theorem eightRows (r : Run s 8) (bud : Budget s q) (init : r.Ready 0)
    (laws : ∀ i, Local r q 6213 i) : ∀ i, r.Ready i ∧ r.Eval i ∧ r.Off i :=
  forever r q eight bud init laws

/-- No accumulation of launches. -/
theorem spacing (i : Nat) : r.start 0 + s.n (74*i) ≤ r.start i := by
  induction i with
  | zero => rw [Nat.mul_zero,s.zero]; exact s.refl _
  | succ i ih =>
    rw [show 74*(i+1) = 74*i+50+24 by omega, ← s.plus, ← s.plus, ← s.assoc, ← s.assoc]
    exact s.trans (s.add (s.trans (s.add ih (s.refl _)) (r.length i)) (s.refl _)) (r.waitTime i)

/-- Every observation time after first release is covered, including switches. -/
theorem allTimes (counts : AllCounts m K) (bud : Budget s q) (init : r.Ready 0)
    (laws : ∀ i, Local r q m i) (t : T) (ht : r.start 0 ≤ t) (j : Side) :
    ¬ r.v j t ≤ s.n 700 := by
  have results := forever r q counts bud init laws
  obtain ⟨i,later⟩ := s.arch (r.start 0) t
  have bound := s.trans later (s.trans (s.add (s.refl _) (s.mono
    (by omega : 10*i ≤ 74*i))) (spacing r i))
  clear later
  induction i with
  | zero =>
    have endTime := s.trans bound (s.trans (s.increase (s.positive _)) (r.length 0))
    exact fun bad => (results 0).2.1 t ⟨ht,endTime⟩ j
      (s.trans bad (s.mono (by decide : 700 ≤ 710)))
  | succ i ih =>
    rcases s.total t (r.start i) with before|after
    · exact ih before
    rcases s.total t (r.stop i) with on|off
    · exact fun bad => (results i).2.1 t ⟨after,on⟩ j (s.trans bad (s.mono (by decide : 700 ≤ 710)))
    · exact (results i).2.2 t ⟨off,bound⟩ j

#print axioms nextLaunch
#print axioms repeated
#print axioms forever
#print axioms allTimes
#print axioms fourRows
#print axioms eightRows
end Capacity
