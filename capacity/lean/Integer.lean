import Axis
namespace Capacity.Example

/-- A concrete unbounded ordered axis, including every algebraic law. -/
def integers : Axis Int where
  n := fun i => (i : Int)
  refl := Int.le_refl
  trans := Int.le_trans
  total := Int.le_total
  mono := by intros; omega
  strict := by intros; omega
  plus := fun _ _ => rfl
  times := fun _ _ => rfl
  minus := by intros; omega
  add := Int.add_le_add
  sub := Int.sub_le_sub
  left := fun h l => Int.mul_le_mul_of_nonneg_left l h
  right := fun h l => Int.mul_le_mul_of_nonneg_right l h
  cancel := by intros; omega
  comm := Int.add_comm
  assoc := Int.add_assoc
  zero := Int.add_zero
  mulZero := Int.zero_mul
  distribute := Int.add_mul
  expand := Int.mul_add
  nonneg := by intros; omega
  join := by intros; omega
  step := by intros; omega
  arch := by
    intro a b
    exact ⟨(b-a).toNat,by omega⟩

#print axioms integers
end Capacity.Example
