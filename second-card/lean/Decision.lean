import Cycles
import Pulse

namespace Capacity
variable {T : Type} [LE T] [Add T] [Sub T] [Mul T] (s : Axis T)

/-- Closed guard from release to the end of the plateau (elapsed ps). -/
def Guard (v : Pair T) (stop : T) :=
  ∀ t, During (s.n 0) stop t → ∀ j, s.n 700 ≤ v j t ∧ v j t ≤ s.n 1100

/-- The comparison law need only supply a Fast slice *if* both lines
stay in range. The loaded side j can be either line of the pair.
Corner packages the paper reduction. The charge inequality is proved in necessary. -/
def Corner (K m D : Nat) (v : Pair T) (j : Side) :=
  Guard s v (s.n D) → ∃ x : Slice T (K+1),
    Fast s m (D-26) x ∧ x.Balance s (v j (s.n 26)) (v j (s.n D))

def Decision (K m D : Nat) :=
  (∀ (r : Run s K) (q : Noise T), Budget s q → r.Ready 0 → (∀ i, Local r q m i) →
    (∀ i, r.Ready i ∧ r.Eval i ∧ r.Off i) ∧
    ∀ t, r.start 0 ≤ t → ∀ j, ¬ r.v j t ≤ s.n 700) ∧
  (∀ (v : Pair T) (j : Side) (stop : T), s.n D ≤ stop → Corner s K m D v j →
    ¬ Guard s v stop)

theorem decision {K m D : Nat} (counts : AllCounts m K) (long : 26 ≤ D)
    (test : Deficit m (K+1) (D-26)) : Decision s K m D := by
  constructor
  · intro r q bud init laws
    exact ⟨forever r q counts bud init laws,allTimes r q counts bud init laws⟩
  · intro v j stop late corner inside
    have past : Guard s v (s.n D) :=
      fun t ht => inside t ⟨ht.1,s.trans ht.2 late⟩
    obtain ⟨x,h,eq⟩ := corner past
    have top := (past _ ⟨s.positive 26,s.mono long⟩ j).2
    exact exclude test h eq top (past _ ⟨s.positive D,s.refl _⟩ j).1

theorem transfer : Decision s 4 3104 745 :=
  decision s countsOK (by decide) deadlines.2.1

#print axioms transfer

theorem sameCap (r : Run s 4) (q : Noise T) (h : Budget s q) (init : r.Ready 0)
    (laws : ∀ i, Local r q 3300 i) :
    (∀ i, r.Ready i ∧ r.Eval i ∧ r.Off i) ∧
    ∀ t, r.start 0 ≤ t → ∀ j, ¬ r.v j t ≤ s.n 700 :=
  ⟨forever r q atOldCap h init laws, allTimes r q atOldCap h init laws⟩

theorem oldCapExclusion (v : Pair T) (j : Side) (stop : T) (late : s.n 151 ≤ stop)
    (corner : Corner s 5 3300 151 v j) : ¬ Guard s v stop := by
  intro inside
  have past : Guard s v (s.n 151) :=
    fun t ht => inside t ⟨ht.1,s.trans ht.2 late⟩
  obtain ⟨x,h,eq⟩ := corner past
  have top := (past _ ⟨s.positive 26,s.mono (by decide : 26 ≤ 151)⟩ j).2
  exact exclude oldLimit.1 h eq top (past _ ⟨s.positive 151,s.refl _⟩ j).1

#print axioms sameCap
#print axioms oldCapExclusion
end Capacity
