import Apply
import Balance
noncomputable section
namespace Resistive.Example
open MeasureTheory Set Filter Topology

def q := build (p := dropTest 0 4) (by decide) (c := 70) (by norm_num)
  (R := 0.020) (by norm_num)
  (H := fun t => 0.1501 + 0.000001*t) (by fun_prop)
  (s := fun _ => 0) continuous_const
def x (i : Bool) (t : ℝ) := q.T i t - if i then 0 else 0.001

theorem affine (a b : ℝ) : AC (fun t => 70*((0.1501 + 0.000001*t + a) - b)) := by
  refine ⟨fun _ => 70*0.000001,continuous_const.locallyIntegrable,fun t => ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- A moving reference, nonzero wire current and an active remote law. -/
def path : q.Path 80 where
  x := x
  Y := fun i t => 70*x i t
  h := fun _ v => 70*v
  on := fun i _ => i = true
  volts := by intro i; exact (q.moving i).sub continuous_const
  secant := by
    intro i a b h
    change 70*(b-a) ≤ 70*b-70*a ∧ 70*b-70*a ≤ 1.035*70*(b-a)
    constructor <;> linarith
  band := by
    intro i t _
    exact ⟨sub_le_self _ (q.width i),le_rfl⟩
  charge := by
    intro i
    cases i
    · simpa only [add_zero] using affine 0 0.001
    · simpa [q,build,x] using affine ((dropTest 0 4).offset 70 0.020) 0
  reference := by
    intro i
    cases i
    · simpa only [add_zero,sub_zero] using affine 0 0
    · simpa [q,build,Function.comp_def] using affine ((dropTest 0 4).offset 70 0.020) 0
  near := by
    intro i t _ h
    cases i
    · norm_num [x] at h
    · exact Eventually.of_forall fun _ => rfl
  law := by
    intro i
    apply Eventually.of_forall
    intro t _ hi
    change i = true at hi
    subst i
    have e : (fun s => 70*x true s) = ((fun v => 70*v) ∘ q.T true) := by
      funext s; simp [x]
    rw [e,sub_self]
    norm_num [x,q,build,Graph.flow,Pair.line,Pair.offset,Pair.D,Pair.B,dropTest,loads]
  init := by
    intro S ne
    have m : 0 < q.K S := by
      norm_num [q,build,ne.ne_empty,Pair.level,Pair.B,dropTest,loads]
    apply lt_of_le_of_lt _ m
    exact Finset.sum_nonpos fun i _ => by cases i <;> simp [x]; linarith

/-- A nonempty, shorter suffix with the very same fast five-row numbers. -/
def short : Balance (Pair.line 0.020 (by norm_num)) Finset.univ 1 0.40
    (fast 5 59 0.01) 3.300 (cap 59 90) (cost 5 59) where
  cap := fun _ => 60
  drop := fun _ => 0.002
  phi := fun i => if i then 0.217 else 0.25
  draw := fun _ => 1.77
  supply := fun i => if i then 0 else 3.300
  time := by norm_num
  width := by norm_num
  positive := by intros; norm_num
  total := by norm_num [cap]
  guard := by intros; norm_num
  range := by intro i; cases i <;> norm_num [Set.mem_Icc]
  demand := by norm_num [fast,cost]
  policy := by norm_num
  conservation := by intro i _; cases i <;> norm_num [Graph.flow,Pair.line]

/-- Remote-only conservation. Here the positive supply term comes entirely
    from the crossing wire. -/
def remote : Balance (Pair.line 0.160 (by norm_num)) {true} 1 0.40
    (fast 4 28 0) 0 (cap 28 45) (cost 4 28) where
  cap := fun _ => 60
  drop := fun _ => 0.015
  phi := fun i => if i then 0.05 else 0.35
  draw := fun _ => 2.775
  supply := fun _ => 0
  time := by norm_num
  width := by norm_num
  positive := by intros; norm_num
  total := by norm_num [cap]
  guard := by intros; norm_num
  range := by intro i; cases i <;> norm_num [Set.mem_Icc]
  demand := by norm_num [fast,cost]
  policy := by norm_num
  conservation := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst i
    norm_num [Graph.flow,Pair.line]

theorem live : q.Pass 80 ∧ path.on true 1 ∧ path.x false 1 ≠ path.x true 1 ∧
    path.Y true 1 ≠ path.Y true 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 80, path.x true t < 0.295) ∧
    Nonempty (Balance (Pair.line 0.020 (by norm_num)) Finset.univ 1 0.40
      (fast 5 59 0.01) 3.300 (cap 59 90) (cost 5 59)) := by
  have h : q.Pass 80 := builtPass _ _ _ _ _
  refine ⟨h,rfl,?_,?_,?_,⟨short⟩⟩
  · norm_num [path,x,q,build,Pair.offset,Pair.D,Pair.B,dropTest,loads]
  · norm_num [path,x,q,build,Pair.offset,Pair.D,Pair.B,dropTest,loads]
  · intro t ht
    have u := path.voltage h true ht (q.width true) (path.band true t ht).1
    apply lt_trans u
    norm_num [q,build,Pair.level,Pair.offset,Pair.D,Pair.B,dropTest,loads]
    linarith [ht.2]
end Resistive.Example
