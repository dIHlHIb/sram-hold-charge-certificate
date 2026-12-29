import Recovery

namespace Read
abbrev Row := Fin 64
variable {T : Type} [LE T] {c : Axis T} {m : Scale c}

/-- First-exit interface. A contact approached through a finite family
    of closed tiles has a worst upper drift f/d and level cost k/d, in nA.
    The contact alternative captures the necessary nonnegative residual.
    Tile membership and the analytic first-exit reduction are external. -/
structure Segment (c : Axis T) (a b : T) (storage box : T → Prop) where
  closed : T → Prop
  touch : T → Int → Int → Int → Prop
  relax : ∀ t, During a b t → (∀ s, During a t s → storage s ∧ box s) → closed t
  first : storage a → box a → ∀ t, During a b t → ¬ (storage t ∧ box t) →
    ∃ s, During a t s ∧ closed s ∧
      (¬box s ∨ ∃ f k d, touch s f k d ∧ 0 < d ∧ 0 ≤ f+k+5000*d)
  audit : ∀ s f k d, closed s → touch s f k d → f+k ≤ -5048*d

theorem Segment.close {a b : T} {storage box : T → Prop} (g : Segment c a b storage box)
    (st : storage a) (bx : box a) (bound : ∀ t, During a b t → g.closed t → box t)
    (t : T) (ht : During a b t) : storage t ∧ box t ∧ g.closed t := by
  have hold : ∀ u, During a b u → storage u ∧ box u := by
    intro u hu
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,hs,hcl,fault⟩ := g.first st bx u hu bad
    rcases fault with line|⟨f,k,d,touch,positive,residual⟩
    · exact line (bound s ⟨hs.1,c.trans hs.2 hu.2⟩ hcl)
    · have drift := g.audit s f k d hcl touch
      omega
  exact ⟨(hold t ht).1,(hold t ht).2,
    g.relax t ht (fun s hs => hold s ⟨hs.1,c.trans hs.2 ht.2⟩)⟩

/-- All quantities refer to the same unreset trajectory. dev is the larger
    absolute storage deviation. fall and rise are maxima over both lines. -/
structure Trace (m : Scale c) where
  zone : Row → Nat → T → Prop
  moving : Row → T → Fin 16 → T → Prop
  dev : Row → T → T
  highFallV : Row → T → T
  fall : T → T
  rise : T → T
  signal : Row → T → T
  ordered : ∀ i t, highFallV i t ≤ fall t
  nested : ∀ i t, zone i 16 t → zone i 0 t
  transfer : ∀ i e, zone i 0 e →
    (∀ j : Fin 16, During (c.shift e j.val) (c.shift e (j.val+1)) e → moving i e j e) ∧
    (c.shift e 16 ≤ e → zone i 16 e)

namespace Trace
variable (x : Trace m)
def Safe (t : T) := ∀ i, ¬ m.q railLimit ≤ x.dev i t
def Ready (t : T) := ∀ i, x.zone i 16 t
def Launch (t : T) :=
  x.Ready t ∧ x.fall t ≤ m.q release ∧ x.rise t ≤ m.q release
def Selected (r : Row) (t : T) :=
  x.zone r 0 t ∧ ∀ i, i ≠ r → x.zone i 16 t
def Shrinking (r : Row) (e t : T) :=
  (∀ i, i ≠ r → x.zone i 16 t) ∧
  (∀ j : Fin 16, During (c.shift e j.val) (c.shift e (j.val+1)) t → x.moving r e j t) ∧
  (c.shift e 16 ≤ t → x.zone r 16 t)
def IdleBox (t : T) :=
  (¬ m.q (1-lowFloor/1000) ≤ x.fall t) ∧ (¬ m.q (lineTop/1000-1) ≤ x.rise t)
def ReadBox (r : Row) (t : T) :=
  (¬ m.q (1-highFloor/1000) ≤ x.highFallV r t) ∧ x.IdleBox t

theorem shrinkReady {r : Row} {e t : T} (h : x.Shrinking r e t) (past : c.shift e 16 ≤ t) :
    x.Ready t := by
  intro i
  by_cases same : i = r
  · subst i
    exact h.2.2 past
  · exact h.1 i same
end Trace

structure Schedule (c : Axis T) where
  start : Nat → T
  stop : Nat → T
  pick : Nat → Row
  first : start 0 = c.zero
  plateau : ∀ i, c.shift (start i) 40 ≤ stop i
  endBy : ∀ i, stop i ≤ c.shift (start i) 44
  waitTime : ∀ i, c.shift (stop i) 40 ≤ start (i+1)

variable (x : Trace m) (p : Schedule c) (u : Noise c)

/-- The local interface for one control interval. No next launch, strobe
    threshold, strict invariant or unconditional voltage bound is assumed. -/
structure Local (i : Nat) where
  read : Segment (c:=c) (p.start i) (p.stop i) (x.Selected (p.pick i)) (x.ReadBox (p.pick i))
  idle : Segment (c:=c) (p.stop i) (p.start (i+1))
    (x.Shrinking (p.pick i) (p.stop i)) x.IdleBox
  flight : Bounds u → x.Launch (p.start i) → ∀ t, During (p.start i) (p.stop i) t →
    read.closed t → Paid u (p.start i) t 5 → x.highFallV (p.pick i) t ≤ m.q hDown ∧
      x.fall t ≤ m.q lDown ∧ x.rise t ≤ m.q overshoot
  onTile : ∀ t, read.closed t → x.Safe t
  offTile : ∀ t, idle.closed t → x.Safe t
  comparison : Bounds u → x.fall (p.stop i) ≤ m.q lDown → x.rise (p.stop i) ≤ m.q overshoot →
    ∀ t, During (p.stop i) (p.start (i+1)) t → idle.closed t →
      Recovery m u (p.stop i) t (x.fall t) (x.rise t)
  strobe : Bounds u → x.Launch (p.start i) → ∀ t, InBand c (p.start i) t 29 →
    read.closed t → (∀ s, During (c.shift (p.start i) 10) t s → Paid u s t 3) →
    (∀ w, t ≤ c.shift (p.start i) (10*w) → ∀ s, During (p.start i) t s → Paid u s t w) →
    Sample m u (p.start i) t (x.signal (p.pick i) t)

structure Result (i : Nat) : Prop where
  read : ∀ t, During (p.start i) (p.stop i) t →
    x.Selected (p.pick i) t ∧ x.ReadBox (p.pick i) t ∧ x.Safe t
  idle : ∀ t, During (p.stop i) (p.start (i+1)) t →
    x.Shrinking (p.pick i) (p.stop i) t ∧ x.IdleBox t ∧ x.Safe t
  storage : ∀ t, During (c.shift (p.stop i) 16) (p.start (i+1)) t → x.Ready t
  recovery : ∀ t, During (c.shift (p.stop i) 40) (p.start (i+1)) t →
    x.fall t ≤ m.q nextError ∧ x.rise t ≤ m.q nextError ∧ x.Launch t
  sense29 : ∀ t, InBand c (p.start i) t 29 → m.q target29 ≤ x.signal (p.pick i) t
  sense34 : ∀ t, InBand c (p.start i) t 34 → m.q target34 ≤ x.signal (p.pick i) t
  sense35 : ∀ t, InBand c (p.start i) t 35 → m.q target35 ≤ x.signal (p.pick i) t

theorem cycle (h : Arithmetic) (i : Nat) (g : Local x p u i)
    (bud : Bounds u) (time : c.zero ≤ p.start i) (init : x.Launch (p.start i)) : Result x p i := by
  have paid : ∀ t, During (p.start i) (p.stop i) t → Paid u (p.start i) t 5 :=
    fun t ht => bud.suffix time ⟨c.refl _, ht.1⟩
      (c.trans ht.2 (c.trans (p.endBy i) (c.mono _ (by decide : 44 ≤ 50))))
  have inside : x.ReadBox (p.pick i) (p.start i) := by
    refine ⟨fun bad => m.strict h.launch.1 (c.trans bad (c.trans (x.ordered _ _) init.2.1)),
      fun bad => m.strict h.launch.2.1 (c.trans bad init.2.1),
      fun bad => m.strict h.launch.2.2 (c.trans bad init.2.2)⟩
  have active : x.Selected (p.pick i) (p.start i) :=
    ⟨x.nested _ _ (init.1 _),fun j _ => init.1 j⟩
  have eval := g.read.close active inside (by
    intro t ht closed
    obtain ⟨a,b,d⟩ := g.flight bud init t ht closed (paid t ht)
    exact ⟨fun bad => m.strict h.evalH (c.trans bad a),
      fun bad => m.strict h.evalL (c.trans bad b),fun bad => m.strict h.evalUp (c.trans bad d)⟩)
  have stop : During (p.start i) (p.stop i) (p.stop i) :=
    ⟨c.trans (c.forward _ _) (p.plateau i), c.refl _⟩
  obtain ⟨s,box,cl⟩ := eval _ stop
  have moving : x.Shrinking (p.pick i) (p.stop i) (p.stop i) :=
    ⟨s.2,x.transfer _ _ s.1⟩
  obtain ⟨_,fl,ri⟩ := g.flight bud init _ stop cl (paid _ stop)
  have pre := fun t ht closed =>
    (g.comparison bud fl ri t ht closed).voltage h bud (c.trans time stop.1) ht.1
  have idle := g.idle.close moving box.2 (by
    intro t ht closed
    obtain ⟨a,b,_⟩ := pre t ht closed
    exact ⟨fun bad => m.strict h.idleLow (c.trans bad a),
      fun bad => m.strict h.idleHigh (c.trans bad b)⟩)
  have sample : ∀ t, InBand c (p.start i) t 29 →
      Sample m u (p.start i) t (x.signal (p.pick i) t) :=
    fun t ht => g.strobe bud init t ht
      (eval t ⟨c.trans (c.forward _ _) ht.1,c.trans ht.2 (p.plateau i)⟩).2.2
      (fun _ hs => bud.suffix (c.trans time (c.forward _ _)) hs (by rw [c.compose]; exact ht.2))
      (fun _ cost _ hs => bud.suffix time hs cost)
  constructor
  · intro t ht
    obtain ⟨a,b,d⟩ := eval t ht
    exact ⟨a,b,g.onTile t d⟩
  · intro t ht
    obtain ⟨a,b,d⟩ := idle t ht
    exact ⟨a,b,g.offTile t d⟩
  · intro t ht
    exact x.shrinkReady (idle t ⟨c.trans (c.forward _ _) ht.1,ht.2⟩).1 ht.1
  · intro t ht
    have during : During (p.stop i) (p.start (i+1)) t := ⟨c.trans (c.forward _ _) ht.1,ht.2⟩
    obtain ⟨a,_,d⟩ := idle t during
    obtain ⟨l,r⟩ := (pre t during d).2.2 ht.1
    have dn := c.trans l (m.mono h.restored.1)
    have over := c.trans r (m.mono h.restored.2.1)
    have ready := x.shrinkReady a (c.trans (c.mono _ (by decide : 16 ≤ 40)) ht.1)
    exact ⟨dn,over,ready,c.trans dn (m.mono h.restored.2.2),c.trans over (m.mono h.restored.2.2)⟩
  · exact fun t ht => (sample t ht).from29 h ht
  · intro t ht
    exact (sample t ⟨c.trans (c.mono _ (by decide : 29 ≤ 34)) ht.1,ht.2⟩).from34 h ht
  · intro t ht
    exact (sample t ⟨c.trans (c.mono _ (by decide : 29 ≤ 35)) ht.1,ht.2⟩).from35 h ht

theorem spacing (i : Nat) : c.shift c.zero (80*i) ≤ p.start i := by
  induction i with
  | zero => rw [Nat.mul_zero,c.zeroShift,p.first]; exact c.refl _
  | succ i ih =>
    rw [show 80*(i+1) = 80*i+40+40 by omega, ← c.compose, ← c.compose]
    exact c.trans (c.move 40 (c.trans (c.move 40 ih) (p.plateau i))) (p.waitTime i)

/-- Invariant of every finite prefix, including the empty one. -/
theorem repeated (h : Arithmetic) (init : x.Launch (p.start 0)) (length : Nat)
    (laws : ∀ i, i < length → Local x p u i) :
    Bounds u ∧ (∀ i, i ≤ length → x.Launch (p.start i)) ∧
      ∀ i, i < length → Result x p i := by
  have bud := budgetBounds u
  induction length with
  | zero =>
    refine ⟨bud,?_,?_⟩
    · intro i hi
      have : i = 0 := by omega
      exact this ▸ init
    · intro i hi
      omega
  | succ k ih =>
    obtain ⟨_,start,done⟩ := ih (fun i hi => laws i (by omega))
    have one := cycle x p u h k (laws k (by omega)) bud
      (c.trans (c.forward _ _) (spacing p k)) (start k (Nat.le_refl _))
    have next := (one.recovery _ ⟨p.waitTime k,c.refl _⟩).2.2
    refine ⟨bud,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with eq|lt
      · subst i; exact next
      · exact start i (by omega)
    · intro i hi
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with eq|lt
      · subst i; exact one
      · exact done i lt

theorem certificate (init : x.Launch (p.start 0)) (length : Nat)
    (laws : ∀ i, i < length → Local x p u i) :
    Bounds u ∧ (∀ i, i ≤ length → x.Launch (p.start i)) ∧
      ∀ i, i < length → Result x p i :=
  repeated x p u checked init length laws

/-- No finite accumulation. In an infinite run the phase intervals
    cover each time, even if it is exactly a release or a switching edge. -/
theorem forever (init : x.Launch (p.start 0)) (laws : ∀ i, Local x p u i) :
    Bounds u ∧ (∀ i, x.Launch (p.start i) ∧ Result x p i) ∧
    (∀ t, ∃ i, t ≤ p.start i) ∧ ∀ t, c.zero ≤ t → x.Safe t := by
  have all : ∀ i, x.Launch (p.start i) ∧ Result x p i := by
    intro i
    obtain ⟨_,launch,result⟩ := certificate x p u init (i+1) (fun j _ => laws j)
    exact ⟨launch i (by omega),result i (by omega)⟩
  have later : ∀ t, ∃ i, t ≤ p.start i := by
    intro t
    obtain ⟨k,h⟩ := c.unbounded c.zero t
    exact ⟨k,c.trans (c.trans h (c.mono _ (by omega : 10*k ≤ 80*k))) (spacing p k)⟩
  refine ⟨budgetBounds u,all,later,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := later t
  induction i with
  | zero =>
    have a : p.start 0 ≤ t := by rwa [p.first]
    exact ((all 0).2.read t ⟨a,c.trans hi (c.trans (c.forward _ _) (p.plateau 0))⟩).2.2
  | succ i ih =>
    rcases c.total t (p.start i) with past|now
    · exact ih past
    rcases c.total t (p.stop i) with read|idle
    · exact ((all i).2.read t ⟨now,read⟩).2.2
    · exact ((all i).2.idle t ⟨idle,hi⟩).2.2

#print axioms spacing
#print axioms repeated
#print axioms certificate
#print axioms forever
end Read
