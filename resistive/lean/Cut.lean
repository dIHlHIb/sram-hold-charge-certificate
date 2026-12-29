import AC

/-! Finite resistor networks on a closed phase [0,E]. Continuous paths and
    primitives can be extended constantly off the phase. No law is requested
    outside its interior. Conductance zero includes missing edges. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Resistive
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def AC (f : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, LocallyIntegrable v ∧ ∀ t, f t = f 0 + ∫ s in (0 : ℝ)..t, v s

theorem AC.density {f : ℝ → ℝ} (h : AC f) : Continuous f ∧
    LocallyIntegrable (deriv f) ∧ ∀ a t, f t - f a = ∫ s in a..t, deriv f s := by
  obtain ⟨v,hv,e⟩ := h
  have l := Hold.local_of_locallyIntegrable hv
  have he : deriv f =ᵐ[volume] v := by
    filter_upwards [Hold.primitive_deriv_ae hv] with t ht
    exact ((ht.const_add (f 0)).congr_of_eventuallyEq (Eventually.of_forall e)).deriv
  refine ⟨(continuous_const.add (intervalIntegral.continuous_primitive l 0)).congr
    (fun t => (e t).symm), locallyIntegrable_iff.mpr fun s k =>
      (locallyIntegrable_iff.mp hv s k).congr_fun_ae (ae_restrict_of_ae he.symm), fun a t => ?_⟩
  rw [e t,e a,intervalIntegral.integral_congr_ae (he.mono (fun _ h _ => h)),
    ← intervalIntegral.integral_add_adjacent_intervals (l 0 a) (l a t)]
  ring

structure Graph (ι : Type*) where
  g : ι → ι → ℝ
  sym : ∀ i j, g i j = g j i
  passive : ∀ i j, 0 ≤ g i j

def Graph.flow (G : Graph ι) (x : ι → ℝ) (i : ι) := ∑ j, G.g i j * (x i - x j)

theorem Graph.cancel (G : Graph ι) (x : ι → ℝ) (S : Finset ι) :
    ∑ i ∈ S, G.flow x i = ∑ i ∈ S, ∑ j ∈ Sᶜ, G.g i j * (x i - x j) := by
  let w (i j : ι) := G.g i j * (x i - x j)
  have z : ∑ i ∈ S, ∑ j ∈ S, w i j = 0 := by
    have h : ∑ i ∈ S, ∑ j ∈ S, w i j = -(∑ i ∈ S, ∑ j ∈ S, w i j) := by
      conv => lhs; rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold w
      rw [G.sym j i]
      ring
    linarith
  change (∑ i ∈ S, ∑ j, w i j) = _
  simp_rw [← Finset.sum_add_sum_compl S (w _)]
  rw [Finset.sum_add_distrib,z,zero_add]

structure Test (G : Graph ι) where
  K : Finset ι → ℝ
  empty : K ∅ = 0
  mono : Monotone K
  B : ι → ℝ
  width : ∀ i, 0 ≤ B i
  l : ι → ℝ
  u : ι → ℝ
  pos : ∀ i, 0 < l i
  order : ∀ i, l i ≤ u i
  T : ι → ℝ → ℝ
  D : ι → ℝ → ℝ
  moving : ∀ i, Continuous (T i)
  cont : ∀ i, Continuous (D i)

namespace Test
variable {G : Graph ι} (q : Test G)
def inside (S : Finset ι) (i : ι) (t : ℝ) :=
  q.T i t + (q.K S - q.K (S.erase i)) / q.u i
def outside (S : Finset ι) (j : ι) (t : ℝ) :=
  q.T j t + (q.K (insert j S) - q.K S + q.B j) / q.l j

def Pass (E : ℝ) : Prop := ∀ S : Finset ι, S.Nonempty → ∀ t ∈ Icc 0 E,
  ∑ i ∈ S, q.D i t <
    ∑ i ∈ S, ∑ j ∈ Sᶜ, G.g i j * (q.inside S i t - q.outside S j t)

/-- Y absorbs the constant upper residual. The on-set allows separate
    open thresholds and a.e. laws, including at a moving reference. -/
structure Path (E : ℝ) where
  x : ι → ℝ → ℝ
  Y : ι → ℝ → ℝ
  h : ι → ℝ → ℝ
  on : ι → ℝ → Prop
  volts : ∀ i, Continuous (x i)
  secant : ∀ i a b, a ≤ b → q.l i * (b-a) ≤ h i b - h i a ∧
    h i b - h i a ≤ q.u i * (b-a)
  band : ∀ i t, t ∈ Icc 0 E → h i (x i t) - q.B i ≤ Y i t ∧ Y i t ≤ h i (x i t)
  charge : ∀ i, AC (Y i)
  reference : ∀ i, AC (h i ∘ q.T i)
  near : ∀ i t, t ∈ Ioc 0 E → q.T i t ≤ x i t → ∀ᶠ s in 𝓝[<] t, on i s
  law : ∀ i, ∀ᵐ s : ℝ, s ∈ Ioo 0 E → on i s →
    deriv (Y i) s - deriv (h i ∘ q.T i) s ≤ q.D i s - G.flow (fun j => x j s) i
  init : ∀ S : Finset ι, S.Nonempty → ∑ i ∈ S, (Y i 0 - h i (q.T i 0)) < q.K S

namespace Path
variable {q} {E : ℝ} (p : Path q E)
def y (i : ι) (t : ℝ) := p.Y i t - p.h i (q.T i t)
def v (i : ι) (s : ℝ) := deriv (p.Y i) s - deriv (p.h i ∘ q.T i) s
def drift (S : Finset ι) (s : ℝ) :=
  ∑ i ∈ S, (q.D i s - G.flow (fun j => p.x j s) i)

omit [DecidableEq ι] in
theorem increment (i : ι) (a t : ℝ) : IntervalIntegrable (p.v i) volume a t ∧
    p.y i t - p.y i a = ∫ s in a..t, p.v i s := by
  obtain ⟨_,l,e⟩ := (p.charge i).density
  obtain ⟨_,k,f⟩ := (p.reference i).density
  have u := Hold.local_of_locallyIntegrable l a t
  have w := Hold.local_of_locallyIntegrable k a t
  refine ⟨u.sub w,?_⟩
  unfold v y
  rw [intervalIntegral.integral_sub u w, ← e, ← f]
  simp only [Function.comp_apply]
  ring

theorem boundary {S : Finset ι} {t} (ht : t ∈ Icc 0 E)
    (weak : ∀ U, ∑ i ∈ U, p.y i t ≤ q.K U) (eq : ∑ i ∈ S, p.y i t = q.K S) :
    (∀ i ∈ S, q.T i t ≤ p.x i t ∧ q.inside S i t ≤ p.x i t) ∧
    (∀ j ∈ Sᶜ, p.x j t ≤ q.outside S j t) := by
  constructor
  · intro i hi
    have m := q.mono (Finset.erase_subset i S)
    have d : q.K S - q.K (S.erase i) ≤ p.y i t := by
      have e := S.add_sum_erase (fun j => p.y j t) hi
      linarith only [weak (S.erase i),e,eq]
    unfold y at d
    have b := (p.band i t ht).2
    have lo : q.T i t ≤ p.x i t := by
      by_contra! hn
      have w := mul_pos (q.pos i) (sub_pos.mpr hn)
      linarith only [w,(p.secant i _ _ hn.le).1,m,b,d]
    refine ⟨lo,?_⟩
    rw [inside,add_comm,← le_sub_iff_add_le, div_le_iff₀ ((q.pos i).trans_le (q.order i)),
        mul_comm]
    linarith only [b,d,(p.secant i _ _ lo).2]
  · intro j hj
    have d := weak (insert j S)
    rw [Finset.sum_insert (Finset.mem_compl.mp hj),eq] at d
    unfold y at d
    unfold outside
    rcases le_total (p.x j t) (q.T j t) with h|h
    · exact h.trans (le_add_of_nonneg_right (div_nonneg
        (add_nonneg (sub_nonneg.mpr (q.mono (Finset.subset_insert j S))) (q.width j)) (q.pos j).le))
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (q.pos j),mul_comm]
    linarith only [d,(p.secant j _ _ h).1,(p.band j t ht).1]

omit [DecidableEq ι] in
theorem retreat {S : Finset ι} {t} (ht : t ∈ Ioc 0 E)
    (on : ∀ i ∈ S, q.T i t ≤ p.x i t) (neg : p.drift S t < 0) :
    ∃ a ∈ Ico 0 t, ∑ i ∈ S, p.y i t ≤ ∑ i ∈ S, p.y i a := by
  have c : Continuous (p.drift S) := by
    have hx := p.volts
    have hD := q.cont
    exact continuous_finset_sum S fun i _ => (hD i).sub
      (continuous_finset_sum _ fun j _ => continuous_const.mul ((hx i).sub (hx j)))
  have act : ∀ᶠ s in 𝓝[<] t, ∀ i ∈ S, p.on i s :=
    (eventually_all_finset S).mpr fun i hi => p.near i t ht (on i hi)
  obtain ⟨a,ha,u⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht.1).mp
    (act.and ((c.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually_le_const neg))
  have l (i) (_ : i ∈ S) := (p.increment i a t).1
  have le : (∫ s in a..t, ∑ i ∈ S, p.v i s) ≤ ∫ _ in a..t, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict ha.2.le
    · rw [show (fun s => ∑ i ∈ S, p.v i s) = ∑ i ∈ S, p.v i by
        funext s; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum S l
    · exact intervalIntegrable_const
    rw [EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_all_iff.mpr p.law] with s hs
    intro m
    exact le_trans (Finset.sum_le_sum fun i hi =>
      hs i ⟨ha.1.trans_lt m.1,m.2.trans_le ht.2⟩ ((u m).1 i hi)) (u m).2
  rw [intervalIntegral.integral_finset_sum l] at le
  simp only [intervalIntegral.integral_zero] at le
  refine ⟨a,ha,sub_nonpos.mp ?_⟩
  rw [← Finset.sum_sub_distrib]
  simpa only [fun i => (p.increment i a t).2] using le

theorem invariant (ok : q.Pass E) (U : Finset ι) (hu : U.Nonempty) (b : ℝ)
    (hb : b ∈ Icc 0 E) : ∑ i ∈ U, p.y i b < q.K U := by
  let A := {S : Finset ι // S.Nonempty}
  let r (S : A) (s : ℝ) := (∑ i ∈ S.val, p.y i s) - q.K S.val
  have c (S : A) : ContinuousOn (r S) (Ici 0) := by
    apply Continuous.continuousOn
    exact (continuous_finset_sum _ fun i _ =>
      (p.charge i).density.1.sub (p.reference i).density.1).sub continuous_const
  by_contra hn
  have bad : ¬∀ s : ℝ, 0 ≤ s → s ∈ (univ : Set ℝ) ∧ ∀ S, r S s < 0 :=
    fun h => hn (sub_neg.mp ((h b hb.1).2 ⟨U,hu⟩))
  obtain ⟨t,ht,_,all,pre,f⟩ := Hold.first_failure c isOpen_univ
    ⟨mem_univ _,fun S => sub_neg.mpr (p.init _ S.property)⟩ bad
  have stop : t ≤ b := le_of_not_gt fun h => hn (sub_neg.mp ((pre b ⟨hb.1,h⟩).2 ⟨U,hu⟩))
  obtain ⟨⟨S,ne⟩,hit⟩ := f (mem_univ _)
  have weak (W : Finset ι) : ∑ i ∈ W, p.y i t ≤ q.K W := by
    rcases W.eq_empty_or_nonempty with e|w
    · simp [e,q.empty]
    exact sub_nonpos.mp (all ⟨W,w⟩)
  have m := stop.trans hb.2
  have eq : ∑ i ∈ S, p.y i t = q.K S := sub_eq_zero.mp hit
  obtain ⟨lo,hi⟩ := p.boundary ⟨ht.le,m⟩ weak eq
  have neg : p.drift S t < 0 := by
    rw [drift,Finset.sum_sub_distrib,sub_neg,G.cancel]
    exact lt_of_lt_of_le (ok S ne t ⟨ht.le,m⟩)
      (Finset.sum_le_sum fun i h => Finset.sum_le_sum fun j k =>
        mul_le_mul_of_nonneg_left (sub_le_sub (lo i h).2 (hi j k)) (G.passive i j))
  obtain ⟨a,ha,le⟩ := p.retreat ⟨ht,m⟩ (fun i h => (lo i h).1) neg
  exact (lt_of_le_of_lt le (sub_neg.mp ((pre a ha).2 ⟨S,ne⟩))).ne eq

theorem voltage (ok : q.Pass E) (i : ι) {t B : ℝ} (ht : t ∈ Icc 0 E)
    (nn : 0 ≤ B) (tight : p.h i (p.x i t) - B ≤ p.Y i t) :
    p.x i t < q.T i t + (q.K {i} + B) / q.l i := by
  have d := p.invariant ok {i} (Finset.singleton_nonempty i) t ht
  rw [Finset.sum_singleton,y] at d
  by_cases h : q.T i t ≤ p.x i t
  · rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ (q.pos i),mul_comm]
    linarith only [d,tight,(p.secant i _ _ h).1]
  have n : 0 ≤ q.K {i} := q.empty ▸ q.mono (Finset.empty_subset {i})
  exact lt_of_lt_of_le (not_le.mp h)
    (le_add_of_nonneg_right (div_nonneg (add_nonneg n nn) (q.pos i).le))

end Path
end Test
end Resistive
