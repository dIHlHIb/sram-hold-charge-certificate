import Init

namespace Capacity

/-- The fragment of ordered arithmetic used by the comparison.
Time need not be discrete. Only the *constants* have integer units. -/
structure Axis (T : Type) [LE T] [Add T] [Sub T] [Mul T] where
  n : Nat → T
  refl : ∀ x : T, x ≤ x
  trans : ∀ {x y z : T}, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : T, x ≤ y ∨ y ≤ x
  mono : ∀ {i j}, i ≤ j → n i ≤ n j
  strict : ∀ {i j}, i < j → ¬ n j ≤ n i
  plus : ∀ i j, n i + n j = n (i+j)
  times : ∀ i j, n i * n j = n (i*j)
  minus : ∀ {i j}, j ≤ i → n i - n j = n (i-j)
  add : ∀ {a b c d : T}, a ≤ b → c ≤ d → a+c ≤ b+d
  sub : ∀ {a b c d : T}, a ≤ b → c ≤ d → a-d ≤ b-c
  left : ∀ {a b c : T}, n 0 ≤ c → a ≤ b → c*a ≤ c*b
  right : ∀ {a b c : T}, n 0 ≤ c → a ≤ b → a*c ≤ b*c
  cancel : ∀ {a b c : T}, a+c ≤ b+c → a ≤ b
  comm : ∀ a b : T, a+b = b+a
  assoc : ∀ a b c : T, (a+b)+c = a+(b+c)
  zero : ∀ a : T, a + n 0 = a
  mulZero : ∀ a : T, n 0 * a = n 0
  distribute : ∀ a b c : T, (a+b)*c = a*c+b*c
  expand : ∀ a b c : T, a*(b+c) = a*b+a*c
  nonneg : ∀ {a b : T}, a ≤ b → n 0 ≤ b-a
  join : ∀ a b c : T, (b-a)+(c-b) = c-a
  step : ∀ a b : T, n 10 + (b-(a+n 10)) = b-a
  arch : ∀ a b : T, ∃ k : Nat, b ≤ a+n (10*k)

variable {T : Type} [LE T] [Add T] [Sub T] [Mul T] (s : Axis T)
namespace Axis

include s in
theorem shuffle (a b c d : T) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [s.assoc, ← s.assoc b, s.comm b c, s.assoc c, s.assoc]

theorem positive (i : Nat) : s.n 0 ≤ s.n i := s.mono (Nat.zero_le i)

def bill (r z : Nat) (t : T) := s.n r*t + s.n z

theorem collect (a b c d : Nat) (t : T) :
    s.bill a b t + s.bill c d t = s.bill (a+c) (b+d) t := by
  unfold bill
  rw [s.shuffle, ← s.distribute, s.plus, s.plus]

theorem fixed (z : Nat) (t : T) : s.n z = s.bill 0 z t := by
  unfold bill
  rw [s.mulZero, s.comm, s.zero]

theorem flow (r : Nat) (t : T) : s.n r*t = s.bill r 0 t :=
  (s.zero _).symm

theorem charge {u t : T} (r : Nat) (h : u ≤ t + s.n 10) :
    s.n r*u ≤ s.bill r (r*10) t := by
  have b := s.left (s.positive r) h
  rw [s.expand, s.times] at b
  exact b

theorem lower {y b : T} {i j : Nat} (hy : s.n i ≤ y) (hb : s.n j ≤ b) :
    s.n (i*j) ≤ y*b := by
  rw [← s.times]
  exact s.trans (s.left (s.positive i) hb) (s.right (s.trans (s.positive j) hb) hy)

theorem increase {x y : T} (h : s.n 0 ≤ y) : x ≤ x+y := by
  simpa only [s.zero] using s.add (s.refl x) h

/-- Sum of integrated draws on the selected terminals. -/
def sum : (k : Nat) → (Fin k → T) → T
  | 0, _ => s.n 0
  | k+1, f => sum k (fun i => f i.succ) + f 0

theorem sumUpper {k r z : Nat} {t : T} {f : Fin k → T}
    (h : ∀ i, f i ≤ s.bill r z t) : s.sum k f ≤ s.bill (k*r) (k*z) t := by
  induction k with
  | zero =>
    rw [sum, Nat.zero_mul, Nat.zero_mul, ← s.fixed]
    exact s.refl _
  | succ k ih =>
    rw [sum, Nat.succ_mul, Nat.succ_mul, ← s.collect]
    exact s.add (ih fun i => h i.succ) (h 0)

theorem sumLower {k a z : Nat} {f : Fin k → T}
    (h : ∀ i, s.n a ≤ f i + s.n z) : s.n (k*a) ≤ s.sum k f + s.n (k*z) := by
  induction k with
  | zero =>
    rw [sum, Nat.zero_mul, Nat.zero_mul, s.zero]
    exact s.refl _
  | succ k ih =>
    rw [sum, Nat.succ_mul, Nat.succ_mul, ← s.plus, ← s.plus, s.shuffle]
    exact s.add (ih fun i => h i.succ) (h 0)
end Axis

/-- q is cumulative absolute charge divided by the channel's rate limit.
Every window, including those straddling an operation edge, uses the same q. -/
structure Windows (s : Axis T) (q : T → T) : Prop where
  monotone : ∀ {a b}, a ≤ b → q a ≤ q b
  sliding : ∀ a, q (a+s.n 10) - q a ≤ s.n 10

theorem Windows.affine {s : Axis T} {q : T → T} (u : Windows s q) {a b : T} (ab : a ≤ b) :
    q b - q a ≤ (b-a) + s.n 10 := by
  have partialBound : ∀ x, x ≤ b → b ≤ x + s.n 10 → q b - q x ≤ (b-x) + s.n 10 := by
    intro x xb h
    rw [s.comm]
    exact s.trans (s.trans (s.sub (u.monotone h) (s.refl _)) (u.sliding x))
      (s.increase (s.nonneg xb))
  obtain ⟨k,cover⟩ := s.arch a b
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero,s.zero] at cover
    exact partialBound a ab (s.trans cover (s.increase (s.positive 10)))
  | succ k ih =>
    rcases s.total b (a+s.n 10) with short|long
    · exact partialBound a ab short
    · rw [show 10*(k+1) = 10+10*k by omega, ← s.plus, ← s.assoc] at cover
      have h := s.add (u.sliding a) (ih long cover)
      rwa [s.join, ← s.assoc, s.step] at h

#print axioms Windows.affine
end Capacity
