import Signal

namespace Read
variable {T : Type} [LE T] {c : Axis T} {m : Scale c} {u : Noise c} {e t : T}

/-- Maximum of the two exponentially weighted line-input integrals since e.
    Only a short-window rule and a one-window recurrence are assumed. -/
structure Filter (m : Scale c) (u : Noise c) (e : T) where
  value : T → T
  short : ∀ b, During e (c.shift e 10) b → Paid u e b 1 → value b ≤ m.q lineBudget
  step : ∀ s, e ≤ s → Paid u s (c.shift s 10) 1 →
    value (c.shift s 10) ≤ m.add (m.q lineBudget) (m.mul atten (value s))

theorem Filter.cap (x : Filter m u e) (h : Arithmetic) (bud : Bounds u)
    (he : c.zero ≤ e) (ht : e ≤ t) : x.value t ≤ m.q pulse := by
  have short : ∀ b, During e (c.shift e 10) b → x.value b ≤ m.q pulse := by
    intro b hb
    have pay : Paid u e b 1 := fun i => bud.windows i 1 he hb
    exact c.trans (x.short b hb pay) (m.mono h.steady.2.1)
  obtain ⟨k,last⟩ := c.unbounded e t
  induction k generalizing t with
  | zero =>
    exact short t ⟨ht,c.trans last (c.mono _ (by decide : 10*0 ≤ 10))⟩
  | succ k ih =>
    rcases c.total t (c.shift e 10) with early|late
    · exact short t ⟨ht,early⟩
    obtain ⟨s,⟨left,right⟩,eq⟩ := c.last e t k late last
    subst t
    have pay : Paid u s (c.shift s 10) 1 :=
      fun i => bud.windows i 1 (c.trans he left) ⟨c.forward _ _, c.refl _⟩
    have bound := c.trans (x.step s left pay)
      (m.addMono (c.refl _) (m.mulMono h.steady.1 (ih left right)))
    rwa [m.product,m.sum,h.steady.2.2] at bound

/-- After the integrating factor and conversion back from charge, the
    transient uses the same external capacitance at both ends. -/
structure Recovery (m : Scale c) (u : Noise c) (e t fall rise : T) where
  noise : Filter m u e
  decayAt : T
  initial : decayAt ≤ m.q 1
  late : c.shift e 40 ≤ t → decayAt ≤ m.q factor
  deficit : noise.value t ≤ m.q pulse →
    fall ≤ m.add (m.mul (rho*lDown) decayAt) (m.q tail) ∧
    rise ≤ m.add (m.mul (rho*overshoot) decayAt) (m.q common)

theorem Recovery.voltage {fall rise : T} (x : Recovery m u e t fall rise)
    (h : Arithmetic) (bud : Bounds u) (he : c.zero ≤ e) (ht : e ≤ t) :
    fall ≤ m.q (down 1) ∧ rise ≤ m.q (up 1) ∧
    (c.shift e 40 ≤ t → fall ≤ m.q (down factor) ∧ rise ≤ m.q (up factor)) := by
  obtain ⟨l,r⟩ := x.deficit (x.noise.cap h bud he ht)
  have atDecay : ∀ d, x.decayAt ≤ m.q d → fall ≤ m.q (down d) ∧ rise ≤ m.q (up d) := by
    intro d hd
    have a := c.trans l (m.addMono (m.mulMono h.transient.1 hd) (c.refl _))
    have b := c.trans r (m.addMono (m.mulMono h.transient.2 hd) (c.refl _))
    rw [m.product,m.sum] at a b
    exact ⟨a,b⟩
  exact ⟨(atDecay 1 x.initial).1,(atDecay 1 x.initial).2,fun late => atDecay _ (x.late late)⟩

#print axioms Recovery.voltage
end Read
