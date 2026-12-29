import Enclosure
noncomputable section
open Set MeasureTheory
namespace Delay
set_option maxHeartbeats 800000

def den (r : ℝ) := max u (24*r+u/2)
def bend (l h : ℝ) := min h (max l (u/48))
def inc (l h z a : ℝ) :=
  let f := fun r => (z+r*a)/den r
  max 0 (max (f l) (max (f h) (f (bend l h))))

theorem inc_bound {l r h : ℝ} (lr : l ≤ r) (rh : r ≤ h) (z a : ℝ) :
    z+r*a ≤ den r * inc l h z a := by
  let d := inc l h z a
  have pos (v : ℝ) : 0 < den v := upos.trans_le (le_max_left _ _)
  have l' : z+l*a ≤ den l*d := by
    rw [mul_comm (den l),← div_le_iff₀ (pos l)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h' : z+h*a ≤ den h*d := by
    rw [mul_comm (den h),← div_le_iff₀ (pos h)]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let k := bend l h
  have k' : z+k*a ≤ den k*d := by
    rw [mul_comm (den k),← div_le_iff₀ (pos k)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  change z+r*a ≤ den r*d
  unfold den at *
  rcases le_total r (u/48) with e|e
  · have rk : r ≤ k := le_min rh (e.trans (le_max_right _ _))
    have ku : k ≤ u/48 := (min_le_right _ _).trans (max_le (lr.trans e) le_rfl)
    rw [max_eq_left (by linarith)] at l' k' ⊢
    rcases le_total 0 a with g|g
    · linarith [mul_le_mul_of_nonneg_right rk g]
    · linarith [mul_le_mul_of_nonpos_right lr g]
  · have kr : k ≤ r := (min_le_right _ _).trans (max_le lr e)
    have uk : u/48 ≤ k := le_min (e.trans rh) (le_max_right _ _)
    rw [max_eq_right (by linarith)] at h' k' ⊢
    rcases le_total 0 (a-24*d) with g|g
    · linarith [mul_le_mul_of_nonneg_right rh g]
    · linarith [mul_le_mul_of_nonpos_right kr g]

/-- One parameter box. Z0 bounds the initial total, D1 the deficit (saturated
    at 5.6), n the coefficient 81.25 N / c, optional at the zero endpoint. -/
structure Box where
  (l h Z0 D1 : ℝ)
  n : Option ℝ

def time (s : ℝ) (i : ℕ) := s + (i:ℝ)/24
namespace Box
variable (b : Box)
def j (M : ℝ) (i : ℕ) :=
  let x := 1-(i:ℝ)/24
  min 3.25 (min (81.25/140*(b.D1+M*x)) (match b.n with
    | none => 3.25
    | some n => n*x))
def S (M F : ℝ) : ℕ → ℝ
  | 0 => b.Z0
  | i+1 => S M F i + (F+b.j M i)/24
def W (M F : ℝ) (i : ℕ) := max 0 (max (b.S M F i) (b.S M F (i+1)))
def X (M F H : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let x := X M F H i
    x + inc b.l b.h (b.W M F i-u*x) (H+b.j M i)
end Box

namespace Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)
structure Covers (s : ℝ) (b : Box) : Prop where
  left : b.l ≤ c*R
  right : c*R ≤ b.h
  start : p.Z s ≤ b.Z0
  d : p.K-p.Z s ≤ b.D1 ∨ 5.6 ≤ b.D1
  coeff : ∀ n, b.n = some n → 81.25/c*p.N ≤ n

variable {p} {s t : ℝ} {b : Box}
theorem input (w : p.Exc s t) (h : p.Covers s b) {i : ℕ} {r : ℝ}
    (sr : time s i ≤ r) (rt : r ≤ t) (one : r ≤ s+1) : p.J r ≤ b.j p.M i := by
  have x : 0 ≤ (i:ℝ) := by positivity
  unfold time at sr
  have n : 0 ≤ 1-(r-s) := by linarith
  have v : 1-(r-s) ≤ 1-(i:ℝ)/24 := by linarith
  obtain ⟨a,g⟩ := le_min_iff.mp (p.seven w ⟨by linarith,rt⟩ one)
  obtain ⟨f,j⟩ := le_min_iff.mp g
  refine le_min a (le_min ?_ ?_)
  · rcases h.d with e|e
    · linarith [mul_le_mul_of_nonneg_left v p.mpos.le]
    · linarith [mul_nonneg p.mpos.le (n.trans v)]
  · cases e : b.n with
    | none => exact a
    | some d =>
      have q := div_nonneg (by norm_num : (0:ℝ) ≤ 81.25) p.cp0.le
      exact j.trans (mul_le_mul (h.coeff d e) v n
        ((mul_nonneg q p.npos).trans (h.coeff d e)))

/-- The recursion bounds the whole prefix, even if t truncates the final step. -/
theorem enclose (w : p.Exc s t) (h : p.Covers s b) (i : ℕ) (hi : i ≤ 24) :
    (time s i ≤ t → p.Z (time s i) ≤ b.S p.M p.F i) ∧
    ∀ r ∈ Icc s t, r ≤ time s i → p.Q r ≤ b.X p.M p.F p.H i := by
  induction i with
  | zero =>
    have z : time s 0 = s := by simp [time]
    rw [z]
    refine ⟨fun _ => h.start,fun r hr e => ?_⟩
    rw [le_antisymm e hr.1,w.eq,Box.X]
  | succ i ih =>
    obtain ⟨z,q⟩ := ih (by omega)
    let a := time s i
    let y := time s (i+1)
    let j := b.j p.M i
    let x := b.X p.M p.F p.H i
    let S := b.S p.M p.F i
    let W := b.W p.M p.F i
    have e : y = a+1/24 := by simp [y,a,time]; ring
    have sa : s ≤ a := le_add_of_nonneg_right (by positivity)
    have last : y ≤ s+1 := by
      have n : (↑(i+1) : ℝ) ≤ 24 := by exact_mod_cast hi
      unfold y time; linarith
    have law (r : ℝ) (ar : a ≤ r) (rt : r ≤ t) (ry : r ≤ y) :
        p.Z r ≤ S+(p.F+j)*(r-a) := by
      have l := (p.rates w.low (by linarith [w.start] : 10 ≤ a) ar
        (rt.trans w.td) (rt.trans w.te)).1
      have g : (∫ v in a..r, p.J v) ≤ j*(r-a) :=
        const_bound ar (p.cj.intervalIntegrable _ _) (fun _ hv =>
          input w h hv.1 (hv.2.trans rt) (hv.2.trans (ry.trans last)))
      have y₀ : p.Z a ≤ S := z (ar.trans rt)
      linarith
    have eq : b.S p.M p.F (i+1) = S+(p.F+j)/24 := by rw [Box.S]
    constructor
    · intro yt
      change p.Z y ≤ _
      rw [eq]
      have zz := law y (by linarith) yt le_rfl
      rw [show y-a=1/24 by linarith] at zz
      linarith
    intro r hr ry
    change r ≤ y at ry
    let d := inc b.l b.h (W-u*x) (p.H+j)
    have dn : 0 ≤ d := le_max_left _ _
    rw [Box.X]
    change p.Q r ≤ x+d
    rcases le_total r a with ra|ar
    · exact (q r hr ra).trans (le_add_of_nonneg_right dn)
    refine step w sa ar hr.2 (by linarith) (W := W) (j := j) (le_max_left _ _)
      ?_ (q a ⟨sa,ar.trans hr.2⟩ le_rfl) dn ?_
    · intro v hv
      have vt := hv.2.trans hr.2
      have vy := hv.2.trans ry
      refine ⟨?_,input w h hv.1 vt (vy.trans last)⟩
      have g := law v hv.1 vt vy
      have b0 : S ≤ W := (le_max_left _ _).trans (le_max_right _ _)
      have b1 : b.S p.M p.F (i+1) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
      rcases le_total 0 (p.F+j) with l|l
      · linarith [mul_le_mul_of_nonneg_left (show v-a ≤ 1/24 by linarith) l]
      · linarith [mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.mpr hv.1)]
    · have cap : W-u*x+c*R*(p.H+j) ≤ den (c*R)*d := inc_bound h.left h.right _ _
      unfold den at cap
      change W+c*R*(p.H+j)-u*x ≤ _*d
      linarith
#print axioms enclose
end Path
end Delay
