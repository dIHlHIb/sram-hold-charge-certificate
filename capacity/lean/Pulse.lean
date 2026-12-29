import Slice

namespace Capacity
variable {T : Type} [LE T] [Add T] [Sub T] [Mul T] {s : Axis T}
    {k m t : Nat} {x : Slice T k} {u v : T}

/-- The all-L corner on a sustained full-drive slice of t ps after
contraction. Neither the voltage guard nor a deficit is a field. -/
structure Fast (s : Axis T) (m t : Nat) (x : Slice T k) : Prop where
  positive : s.n 0 ≤ x.cap
  capacitance : x.cap ≤ s.n (cFast k)
  selected : ∀ i, s.n (fastRate*t) ≤ x.draw i + s.n fastCost
  idle : s.n (base k*t) ≤ x.leakage
  disturbance : s.n (line*t) ≤ x.withdrawal
  endpoints : s.n 0 ≤ x.kick + s.n (benefit k)
  coupling : s.n 0 ≤ x.residual + s.n (error k)
  policy : x.source ≤ s.n (supply m*t)

def allowance (k : Nat) := k*fastCost + benefit k + error k

theorem Fast.demand (h : Fast s m t x) :
    s.n (sustained k*t) ≤ x.net s + s.n (allowance k) := by
  have d := s.add (s.add (s.sumLower h.selected) h.idle) h.disturbance
  rw [← Nat.mul_assoc,s.plus,s.plus,← Nat.add_mul,← Nat.add_mul,
      s.assoc (s.sum _ _) _ x.leakage,s.comm _ x.leakage,← s.assoc,
      s.assoc _ _ x.withdrawal,s.comm _ x.withdrawal,← s.assoc] at d
  have pay := s.add (s.add d h.endpoints) h.coupling
  rw [s.zero,s.zero,s.shuffle _ _ x.kick,s.shuffle _ _ x.residual,s.plus,s.plus] at pay
  exact pay

/-- A necessary charge inequality for *any* controller satisfying the cap.
Use the upper capacitance only after replacing the drop by 400 mV. -/
theorem necessary (h : Fast s m t x) (eq : x.Balance s u v)
    (top : u ≤ s.n 1100) (bottom : s.n 700 ≤ v) :
    sustained k*t ≤ supply m*t + bank k := by
  have drop := s.sub top bottom
  rw [s.minus (by decide : 700 ≤ 1100)] at drop
  have c := s.trans (s.left h.positive drop)
    (s.right (s.positive _) h.capacitance)
  rw [s.times] at c
  have net := s.add c h.policy
  rw [eq,s.comm,s.plus] at net
  have d := s.trans h.demand (s.add net (s.refl _))
  rw [s.plus,Nat.add_assoc] at d
  exact Nat.le_of_not_gt fun lt => s.strict lt d

theorem exclude (test : Deficit m k t) (h : Fast s m t x)
    (eq : x.Balance s u v) (top : u ≤ s.n 1100) : ¬ s.n 700 ≤ v :=
  fun bottom => Nat.not_le_of_gt test (necessary h eq top bottom)

theorem five (x : Slice T (4+1)) (h : Fast s 3300 (434-26) x)
    (eq : x.Balance s u v) (top : u ≤ s.n 1100) : ¬ s.n 700 ≤ v :=
  exclude deadlines.2.1 h eq top

theorem nine (x : Slice T (8+1)) (h : Fast s 6213 (10450-26) x)
    (eq : x.Balance s u v) (top : u ≤ s.n 1100) : ¬ s.n 700 ≤ v :=
  exclude deadlines.2.2.2.1 h eq top

#print axioms Fast.demand
#print axioms necessary
#print axioms five
#print axioms nine
end Capacity
