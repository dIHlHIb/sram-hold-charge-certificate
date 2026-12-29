import Std

namespace Read
/- An abstract real axis. Only translation by whole ps is needed. The
   observations, launch times, extrema and endpoints can be arbitrary points.
   For an absolute-charge primitive q normalized by B/(10 ps), sub q t
   denotes q-t. No sampling or finiteness assumption on the axis. -/
structure Axis (T : Type) [LE T] where
  zero : T
  shift : T → Nat → T
  sub : T → T → T
  refl : ∀ a : T, a ≤ a
  trans : ∀ {a b c : T}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : T, a ≤ b ∨ b ≤ a
  zeroShift : ∀ a, shift a 0 = a
  compose : ∀ a i j, shift (shift a i) j = shift a (i+j)
  move : ∀ {a b : T} n, a ≤ b → shift a n ≤ shift b n
  mono : ∀ a {i j : Nat}, i ≤ j → shift a i ≤ shift a j
  last : ∀ a b k, shift a 10 ≤ b → b ≤ shift a (10*(k+1)) →
    ∃ s, (a ≤ s ∧ s ≤ shift a (10*k)) ∧ shift s 10 = b
  unbounded : ∀ a b, ∃ k, b ≤ shift a (10*k)
  subMono : ∀ {x y a b}, x ≤ y → a ≤ b → sub x b ≤ sub y a
  subShift : ∀ x a i, sub (shift x i) a = shift (sub x a) i
  cancel : ∀ x a i, sub (shift x i) (shift a i) = sub x a

variable {T : Type} [LE T] {c : Axis T}
theorem Axis.forward (c : Axis T) (a : T) (n : Nat) : a ≤ c.shift a n :=
  by simpa only [c.zeroShift] using c.mono a (Nat.zero_le n)

def During (a b t : T) := a ≤ t ∧ t ≤ b

/-- Each channel is normalized separately. The minimum m of q(t)-t
    remembers the entire past from the first release. -/
structure Input (c : Axis T) where
  q : T → T
  m : T → T
  monotone : ∀ {a b}, a ≤ b → q a ≤ q b
  sliding : ∀ {a b}, c.zero ≤ a → During a (c.shift a 10) b →
    q b ≤ c.shift (q a) 10
  attained : ∀ {b}, c.zero ≤ b → ∃ s, During c.zero b s ∧ m b = c.sub (q s) s
  least : ∀ {s b}, During c.zero b s → m b ≤ c.sub (q s) s

namespace Input
variable (u : Input c) {a b e : T}

/-- k windows suffice, including a final partial window. -/
theorem cover (k : Nat) (ha : c.zero ≤ a) (h : During a (c.shift a (10*k)) b) :
    u.q b ≤ c.shift (u.q a) (10*k) := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.mul_zero, c.zeroShift] at h ⊢
    exact u.monotone h.2
  | succ k ih =>
    have split : 10*(k+1) = 10 + 10*k := by omega
    rcases c.total b (c.shift a 10) with short|long
    · exact c.trans (u.sliding ha ⟨h.1, short⟩) (c.mono _ (by omega))
    · have right := h.2
      rw [split, ← c.compose] at right
      have mid := c.forward a 10
      have left := u.sliding ha ⟨mid,c.refl _⟩
      rw [split, ← c.compose]
      exact c.trans (ih (c.trans ha mid) ⟨long,right⟩) (c.move _ left)

/-- Full windows cannot increase the normalized excess q-t. -/
theorem excess (ha : c.zero ≤ a) (ab : a ≤ b) :
    c.sub (u.q b) b ≤ c.shift (c.sub (u.q a) a) 10 := by
  obtain ⟨k,h⟩ := c.unbounded a b
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero,c.zeroShift] at h
    exact c.trans (c.subMono (u.monotone h) ab) (c.forward _ _)
  | succ k ih =>
    rcases c.total b (c.shift a 10) with short|long
    · have p := c.subMono (u.sliding ha ⟨ab,short⟩) ab
      rwa [c.subShift] at p
    · have mid := c.forward a 10
      have left := c.subMono (u.sliding ha ⟨mid,c.refl _⟩) (c.refl (c.shift a 10))
      rw [c.cancel] at left
      rw [show 10*(k+1) = 10+10*k by omega, ← c.compose] at h
      exact c.trans (ih (c.trans ha mid) long h) (c.move _ left)

/-- Equivalent to 0 ≤ A(b) ≤ B and A(b)-A(a) ≥ ∫ₐᵇ |u| - r(b-a).
    The latter inequality is m(b) ≤ m(a) in these coordinates. -/
theorem history (ha : c.zero ≤ a) (ab : a ≤ b) :
    u.m b ≤ c.sub (u.q b) b ∧ c.sub (u.q b) b ≤ c.shift (u.m b) 10 ∧ u.m b ≤ u.m a := by
  have hb := c.trans ha ab
  obtain ⟨s,hs,eq⟩ := u.attained hb
  obtain ⟨t,ht,eq'⟩ := u.attained ha
  refine ⟨u.least ⟨hb,c.refl _⟩, ?_, ?_⟩
  · rw [eq]
    exact u.excess hs.1 hs.2
  · rw [eq']
    exact u.least ⟨ht.1,c.trans ht.2 ab⟩

/-- An arbitrary edge e cannot renew the budget. If all of it was
    spent by e, the remainder of this window carries zero additional area. -/
theorem across (ha : c.zero ≤ a) (he : During a b e) (hb : b ≤ c.shift a 10) :
    u.q b ≤ c.shift (u.q a) 10 ∧ (c.shift (u.q a) 10 ≤ u.q e → u.q b ≤ u.q e) := by
  have h := u.cover 1 ha ⟨c.trans he.1 he.2,hb⟩
  exact ⟨h,c.trans h⟩
end Input

abbrev Noise (c : Axis T) := Fin 130 → Input c

structure Bounds (u : Noise c) : Prop where
  windows : ∀ i k {a b}, c.zero ≤ a → During a (c.shift a (10*k)) b →
    (u i).q b ≤ c.shift ((u i).q a) (10*k)
  history : ∀ i {a b}, c.zero ≤ a → a ≤ b →
    (u i).m b ≤ c.sub ((u i).q b) b ∧
    c.sub ((u i).q b) b ≤ c.shift ((u i).m b) 10 ∧ (u i).m b ≤ (u i).m a
  edges : ∀ i {a b e}, c.zero ≤ a → During a b e → b ≤ c.shift a 10 →
    (u i).q b ≤ c.shift ((u i).q a) 10 ∧
    (c.shift ((u i).q a) 10 ≤ (u i).q e → (u i).q b ≤ (u i).q e)

theorem budgetBounds (u : Noise c) : Bounds u :=
  ⟨fun i k _ _ => (u i).cover k, fun i _ _ => (u i).history, fun i _ _ _ => (u i).across⟩

#print axioms budgetBounds
end Read

namespace Read
variable {T : Type} [LE T] {c : Axis T}

def Paid (u : Noise c) (a b : T) (w : Nat) :=
  ∀ i, (u i).q b ≤ c.shift ((u i).q a) (10*w)

/-- Any suffix with a later left end inherits the same allowance. -/
theorem Bounds.suffix {u : Noise c} (h : Bounds u) {a s t : T} {w : Nat}
    (ha : c.zero ≤ a) (hs : During a t s) (ht : t ≤ c.shift a (10*w)) : Paid u s t w :=
  fun i => c.trans (h.windows i w ha ⟨c.trans hs.1 hs.2,ht⟩) (c.move _ ((u i).monotone hs.1))

end Read
