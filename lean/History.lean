import Windows

/-! The absolute-weight links in the hold audit (link mode 3).
The coefficient uses the exact series, independently of its numerical enclosure. -/

noncomputable section
open Real MeasureTheory Set
namespace Hold

variable {T B t l m c : ℝ} {u : ℝ → ℝ}

def difference (x y m l r : ℝ) := x * exp (-m*r) - y * exp (-l*r)

def peak (T : ℝ) (k : ℝ → ℝ) (j : ℕ) :=
  max 0 (sSup (k '' Icc (j*T) ((↑j+1)*T)))

def coeff (T x y m l : ℝ) :=
  ∑' j, peak T (difference x y m l) j

theorem peak_summable {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (hT : 0 < T) : Summable (peak T (difference x y m l)) := by
  have hg := summable_geometric_of_lt_one (exp_pos _).le (decay_lt_one hm hT)
  refine Summable.of_nonneg_of_le (fun _ => le_max_left _ _) ?_ (hg.mul_left x)
  intro j
  apply max_le (mul_nonneg hx (pow_nonneg (exp_pos _).le j))
  refine csSup_le ((nonempty_Icc.mpr (by linarith : (j:ℝ)*T ≤ (↑j+1)*T)).image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact (sub_le_self _ (mul_nonneg hy (exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_left (decay_on_window hm j hr.1) hx)

theorem history_integrable (hu : Local u) (l t : ℝ) :
    Local (fun s => exp (-l * (t-s)) * u s) :=
  fun a b => (hu a b).continuousOn_mul (by fun_prop)

theorem history_difference (w : Window T B u) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (hT : 0 < T) (ht : 0 ≤ t) :
    x * history m u t - y * history l u t ≤ B * coeff T x y m l := by
  have hk : Continuous (difference x y m l) := by unfold difference; fun_prop
  calc
    _ = ∫ s in (0 : ℝ)..t, difference x y m l (t-s) * u s := by
      unfold history
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          ((history_integrable w.integrable m t 0 t).const_mul x)
          ((history_integrable w.integrable l t 0 t).const_mul y)]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [difference, sub_mul, mul_assoc]
    _ ≤ _ := kernel_bound hT w ht hk (fun _ => le_max_left _ _)
      (peak_summable hx hy hm hT) (fun _ r hr =>
        le_max_of_le_right (le_csSup (isCompact_Icc.bddAbove_image hk.continuousOn)
          (mem_image_of_mem _ hr)))

abbrev Vec := ℝ × ℝ

def dot (p z : Vec) : ℝ := p.1 * z.1 + p.2 * z.2

structure Face where
  dir : Vec
  K : ℝ
  rate : ℝ
  pos : 0 < rate

def Face.proj (p : Face) (z : Vec) := dot p.dir z
def Face.cap (p : Face) (T : ℝ) :=
  (|p.dir.1| + |p.dir.2|) / (1 - exp (-p.rate*T))

def weight (p : Face) (u : ℝ → Vec) (s : ℝ) : ℝ :=
  |p.dir.1| * |(u s).1| + |p.dir.2| * |(u s).2|

def A (p : Face) (u : ℝ → Vec) := history p.rate (weight p u)

/-- Exact C_qp(c). Arguments are ordered as in linkCap(p,q,c,true). -/
def linkCap (T : ℝ) (p q : Face) (c : ℝ) :=
  coeff T |q.dir.1| (c * |p.dir.1|) q.rate p.rate +
  coeff T |q.dir.2| (c * |p.dir.2|) q.rate p.rate

structure Input (T B : ℝ) (u : ℝ → Vec) : Prop where
  first : Local (fun s => (u s).1)
  second : Local (fun s => (u s).2)
  first_budget : ∀ a, 0 ≤ a → (∫ s in a..a+T, |(u s).1|) ≤ B
  second_budget : ∀ a, 0 ≤ a → (∫ s in a..a+T, |(u s).2|) ≤ B

variable {v : ℝ → Vec}

theorem Input.left (h : Input T B v) : Window T B (fun s => |(v s).1|) :=
  ⟨fun a b => (h.first a b).abs, fun _ _ => abs_nonneg _, h.first_budget⟩

theorem Input.right (h : Input T B v) : Window T B (fun s => |(v s).2|) :=
  ⟨fun a b => (h.second a b).abs, fun _ _ => abs_nonneg _, h.second_budget⟩

theorem weight_nonneg (p : Face) (v : ℝ → Vec) (s : ℝ) : 0 ≤ weight p v s := by
  unfold weight
  positivity

theorem proj_le_weight (p : Face) (v : ℝ → Vec) (s : ℝ) :
    p.proj (v s) ≤ weight p v s := by
  unfold Face.proj dot weight
  rw [← abs_mul, ← abs_mul]
  exact add_le_add (le_abs_self _) (le_abs_self _)

theorem Input.weight_local (h : Input T B v) (p : Face) : Local (weight p v) :=
  fun a b => ((h.left.integrable a b).const_mul _).add ((h.right.integrable a b).const_mul _)

theorem A_nonneg (p : Face) (v : ℝ → Vec) (ht : 0 ≤ t) : 0 ≤ A p v t :=
  intervalIntegral.integral_nonneg ht (fun s _ =>
    mul_nonneg (exp_pos _).le (weight_nonneg p v s))

theorem A_split (h : Input T B v) (p : Face) (t : ℝ) :
    A p v t = |p.dir.1| * history p.rate (fun s => |(v s).1|) t +
      |p.dir.2| * history p.rate (fun s => |(v s).2|) t := by
  unfold A history
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((history_integrable h.left.integrable p.rate t 0 t).const_mul |p.dir.1|)
      ((history_integrable h.right.integrable p.rate t 0 t).const_mul |p.dir.2|)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [weight]
  ring

theorem A_cap (h : Input T B v) (hT : 0 < T) (p : Face) (ht : 0 ≤ t) :
    A p v t ≤ B * p.cap T := by
  rw [A_split h]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (h.left.bound hT p.pos ht) (abs_nonneg p.dir.1))
    (mul_le_mul_of_nonneg_left (h.right.bound hT p.pos ht) (abs_nonneg p.dir.2))).trans_eq ?_
  unfold Face.cap
  ring

theorem common_history (h : Input T B v) (hT : 0 < T) (p q : Face) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : A q v t - c * A p v t ≤ B * linkCap T p q c := by
  have h₁ := history_difference (l := p.rate) h.left (abs_nonneg q.dir.1)
    (mul_nonneg hc (abs_nonneg p.dir.1)) q.pos hT ht
  have h₂ := history_difference (l := p.rate) h.right (abs_nonneg q.dir.2)
    (mul_nonneg hc (abs_nonneg p.dir.2)) q.pos hT ht
  rw [A_split h, A_split h]
  unfold linkCap
  linarith only [h₁, h₂]

end Hold
