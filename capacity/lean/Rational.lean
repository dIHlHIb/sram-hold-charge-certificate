import Std.Internal.Rat
namespace Capacity
/- Std.Internal.Rat admits 0/0 (its default value), on which its order and
   subtraction disagree. Q keeps only nonzero denominators. -/
abbrev Raw := Std.Internal.Rat
abbrev Q := {r : Raw // r.den ≠ 0}
private theorem div_ne {a b : Nat} (h : a ≠ 0) (d : b ∣ a) : a / b ≠ 0 := by
  intro z
  have := Nat.div_mul_cancel d
  rw [z,Nat.zero_mul] at this
  exact h this.symm
private theorem addDen (a b : Raw) (ha : a.den ≠ 0) (hb : b.den ≠ 0) : (a+b).den ≠ 0 := by
  show (Std.Internal.Rat.add a b).den ≠ 0
  unfold Std.Internal.Rat.add
  have g := Nat.gcd_dvd_right a.den b.den
  have k := div_ne ha (Nat.gcd_dvd_left a.den b.den)
  dsimp only
  split
  · exact Nat.mul_ne_zero ha hb
  · split
    · exact Nat.mul_ne_zero k hb
    · exact div_ne (Nat.mul_ne_zero k hb)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_trans g (Nat.dvd_mul_left _ _)))
private theorem subDen (a b : Raw) (ha : a.den ≠ 0) (hb : b.den ≠ 0) : (a-b).den ≠ 0 := by
  show (Std.Internal.Rat.sub a b).den ≠ 0
  unfold Std.Internal.Rat.sub
  have g := Nat.gcd_dvd_right a.den b.den
  have k := div_ne ha (Nat.gcd_dvd_left a.den b.den)
  dsimp only
  split
  · exact Nat.mul_ne_zero ha hb
  · split
    · exact Nat.mul_ne_zero k hb
    · exact div_ne (Nat.mul_ne_zero k hb)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_trans g (Nat.dvd_mul_left _ _)))
private theorem mulDen (a b : Raw) (ha : a.den ≠ 0) (hb : b.den ≠ 0) : (a*b).den ≠ 0 := by
  show (Std.Internal.Rat.mul a b).den ≠ 0
  unfold Std.Internal.Rat.mul
  exact Nat.mul_ne_zero (div_ne hb (Nat.gcd_dvd_right _ _)) (div_ne ha (Nat.gcd_dvd_left _ _))
private theorem invDen (a : Raw) (ha : a.den ≠ 0) : a.inv.den ≠ 0 := by
  unfold Std.Internal.Rat.inv
  split
  · show a.num.natAbs ≠ 0
    omega
  · split
    · exact ha
    · rename_i h
      show a.num.natAbs ≠ 0
      intro z
      exact h (by simp [Int.natAbs_eq_zero.mp z])
instance : Add Q := ⟨fun a b => ⟨a.1+b.1,addDen _ _ a.2 b.2⟩⟩
instance : Sub Q := ⟨fun a b => ⟨a.1-b.1,subDen _ _ a.2 b.2⟩⟩
instance : Mul Q := ⟨fun a b => ⟨a.1*b.1,mulDen _ _ a.2 b.2⟩⟩
instance : Div Q := ⟨fun a b => ⟨a.1/b.1,mulDen _ _ a.2 (invDen _ b.2)⟩⟩
instance : Neg Q := ⟨fun a => ⟨-a.1,a.2⟩⟩
instance : LT Q := ⟨fun a b => a.1 < b.1⟩
instance : LE Q := ⟨fun a b => a.1 ≤ b.1⟩
instance (a b : Q) : Decidable (a < b) := inferInstanceAs (Decidable (a.1 < b.1))
instance (a b : Q) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.1 ≤ b.1))
instance (n : Nat) : OfNat Q n := ⟨⟨OfNat.ofNat n,Nat.one_ne_zero⟩⟩
instance : Coe Int Q := ⟨fun n => ⟨(n : Raw),Nat.one_ne_zero⟩⟩
end Capacity
