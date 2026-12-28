import Evolution

/-! First contact, including ties and a possible first exit from a chart.
We work with the actual history at the putative first contact and relax it
to a vector of real numbers satisfying the necessary link inequalities. -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Hold

variable {ι : Type*} {P : ι → Face} {z f u : ℝ → Vec} {T B t : ℝ}

def Outer (T B : ℝ) (P : ι → Face) (y : Vec) :=
  ∀ j, (P j).proj y ≤ (P j).K + B * (P j).cap T

structure Contact (T B : ℝ) (P : ι → Face) (i : ι) (y : Vec) (a : ι → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ a j
  cap : ∀ j, a j ≤ B * (P j).cap T
  links : ∀ j c, 0 ≤ c → a j - c * a i ≤ B * linkCap T (P i) (P j) c
  below : ∀ j, (P j).proj y - (P j).K ≤ a j
  touch : (P i).proj y - (P i).K = a i

theorem Contact.outer {i : ι} {y : Vec} {a : ι → ℝ} (h : Contact T B P i y a) :
    Outer T B P y := by
  intro j
  linarith only [h.below j, h.cap j]

def residual (z u : ℝ → Vec) (p : Face) (s : ℝ) :=
  p.proj (z s) - p.K - A p u s

theorem Face.proj_cont (p : Face) : Continuous p.proj := by
  unfold Face.proj dot
  fun_prop

theorem residual_cont (sol : Solution z f u) (inp : Input T B u) (p : Face) :
    ContinuousOn (residual z u p) (Ici 0) :=
  ((p.proj_cont.comp_continuousOn sol.cont).sub continuousOn_const).sub
    (history_continuous (inp.weight_local p) p.rate).continuousOn

/-- At a positive time a right-half-line continuous path has the usual left limit. -/
theorem left_limit {X : Type*} [TopologicalSpace X] {g : ℝ → X}
    (hg : ContinuousOn g (Ici 0)) (ht : 0 < t) :
    Tendsto g (𝓝[<] t) (𝓝 (g t)) :=
  (hg.continuousAt (Ici_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds

variable [Finite ι]

/-- Least bad time for any of finitely many inequalities or an open domain D.
All constraints are weak at that time, including at a corner. -/
theorem first_failure {r : ι → ℝ → ℝ} {D : Set ℝ}
    (hc : ∀ i, ContinuousOn (r i) (Ici 0)) (ho : IsOpen D)
    (init : 0 ∈ D ∧ ∀ i, r i 0 < 0)
    (bad : ¬ ∀ s, 0 ≤ s → s ∈ D ∧ ∀ i, r i s < 0) :
    ∃ t, 0 < t ∧ t ∈ closure D ∧ (∀ i, r i t ≤ 0) ∧
      (∀ s ∈ Ico 0 t, s ∈ D ∧ ∀ i, r i s < 0) ∧ (t ∈ D → ∃ i, r i t = 0) := by
  let S := (Ici (0 : ℝ) ∩ Dᶜ) ∪ ⋃ i, {s ∈ Ici (0 : ℝ) | 0 ≤ r i s}
  have closed : IsClosed S := (isClosed_Ici.inter ho.isClosed_compl).union
    (isClosed_iUnion_of_finite fun i => isClosed_Ici.isClosed_le continuousOn_const (hc i))
  have mem (s : ℝ) : s ∈ S ↔ 0 ≤ s ∧ ¬ (s ∈ D ∧ ∀ i, r i s < 0) := by
    simp only [S, mem_union, mem_inter_iff, mem_Ici, mem_compl_iff, mem_iUnion, mem_setOf_eq]
    constructor
    · rintro (⟨hs, h⟩ | ⟨i, hs, h⟩)
      · exact ⟨hs, fun k => h k.1⟩
      · exact ⟨hs, fun k => not_le_of_gt (k.2 i) h⟩
    · rintro ⟨hs, h⟩
      by_cases hd : s ∈ D
      · have hn : ¬ ∀ i, r i s < 0 := fun k => h ⟨hd, k⟩
        obtain ⟨i, hi⟩ := not_forall.mp hn
        exact Or.inr ⟨i, hs, le_of_not_gt hi⟩
      · exact Or.inl ⟨hs, hd⟩
  have ne : S.Nonempty := by
    obtain ⟨s, hs⟩ := not_forall.mp bad
    exact ⟨s, (mem s).mpr (_root_.not_imp.mp hs)⟩
  let t := sInf S
  have least : IsLeast S t :=
    closed.isLeast_csInf ne ⟨0, fun s hs => ((mem s).mp hs).1⟩
  have ht := (mem t).mp least.1
  have pos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro e
    exact ht.2 (e ▸ init))
  have before (s : ℝ) (hs : s ∈ Ico 0 t) : s ∈ D ∧ ∀ i, r i s < 0 := by
    by_contra hn
    exact not_le_of_gt hs.2 (least.2 ((mem s).mpr ⟨hs.1, hn⟩))
  have ev : ∀ᶠ s in 𝓝[<] t, s ∈ D ∧ ∀ i, r i s < 0 :=
    (mem_nhdsLT_iff_exists_Ico_subset).mpr ⟨0, pos, fun s hs => before s hs⟩
  have weak (i : ι) : r i t ≤ 0 :=
    le_of_tendsto (left_limit (hc i) pos) (ev.mono fun _ h => (h.2 i).le)
  refine ⟨t, pos, isClosed_closure.mem_of_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds) (ev.mono fun _ h => subset_closure h.1),
    weak, before, ?_⟩
  intro hd
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, r i t < 0 from fun h => ht.2 ⟨hd, h⟩)
  exact ⟨i, (weak i).antisymm (le_of_not_gt hi)⟩

/-- A chart is needed only up to the prospective exit. The drift test is
local from the left and will follow from finite closed tiles or continuity. -/
theorem barrier (hT : 0 < T) (inp : Input T B u) (sol : Solution z f u)
    (start : ∀ i, (P i).proj (z 0) < (P i).K)
    {D : Set ℝ} (ho : IsOpen D) (h0 : 0 ∈ D)
    (stay : ∀ t, 0 ≤ t → t ∈ closure D → Outer T B P (z t) → t ∈ D)
    (test : ∀ t, 0 < t → t ∈ D → ∀ i,
      Contact T B P i (z t) (fun j => A (P j) u t) →
      ∀ᶠ s in 𝓝[<] t, (P i).proj (f s) + loss (P i).rate t (A (P i) u t) s ≤ 0) :
    ∀ t, 0 ≤ t → t ∈ D ∧ ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t := by
  let r (i : ι) := residual z u (P i)
  have init (i : ι) : r i 0 < 0 := by
    simpa [r, residual, A, history] using sub_neg.mpr (start i)
  suffices ok : ∀ s, 0 ≤ s → s ∈ D ∧ ∀ i, r i s < 0 by
    intro t ht
    refine ⟨(ok t ht).1, fun i => ?_⟩
    have h := (ok t ht).2 i
    unfold r residual at h
    linarith only [h]
  by_contra bad
  obtain ⟨t, ht, hd, weak, before, failure⟩ :=
    first_failure (r := r) (fun i => residual_cont sol inp (P i)) ho ⟨h0, init⟩ bad
  have below (j : ι) : (P j).proj (z t) - (P j).K ≤ A (P j) u t :=
    sub_nonpos.mp (weak j)
  have inside := stay t ht.le hd (fun j => by
    linarith only [below j, A_cap inp hT (P j) ht.le])
  obtain ⟨i, hi⟩ := failure inside
  have contact : Contact T B P i (z t) (fun j => A (P j) u t) :=
    ⟨fun j => A_nonneg (P j) u ht.le, fun j => A_cap inp hT (P j) ht.le,
      fun j _ hc => common_history inp hT (P i) (P j) hc ht.le, below, sub_eq_zero.mp hi⟩
  obtain ⟨a, ha, htest⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht).mp (test t ht inside i contact)
  have decrease : r i t ≤ r i a := no_rise sol inp (P i) ha.1 ha.2.le (fun _ hs => htest hs)
  exact (lt_of_le_of_lt decrease ((before a ha).2 i)).ne hi

/-- Pointwise form for a continuous restoring field. The vector a stands
for the simultaneous histories. No strictness is required of the other faces. -/
theorem first_contact (hT : 0 < T) (inp : Input T B u) {F : Vec → Vec} (hF : Continuous F)
    (sol : Solution z (F ∘ z) u) (start : ∀ i, (P i).proj (z 0) < (P i).K)
    (test : ∀ i y a, Contact T B P i y a →
      (P i).proj (F y) + (P i).rate * ((P i).proj y - (P i).K) < 0) :
    ∀ t, 0 ≤ t → ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t := by
  suffices h : ∀ t, 0 < t → t ∈ (univ : Set ℝ) → ∀ i,
      Contact T B P i (z t) (fun j => A (P j) u t) →
      ∀ᶠ s in 𝓝[<] t, (P i).proj ((F ∘ z) s) + loss (P i).rate t (A (P i) u t) s ≤ 0 by
    exact fun t ht => (barrier hT inp sol start isOpen_univ (mem_univ _)
      (fun _ _ _ _ => mem_univ _) h t ht).2
  intro t ht _ i hc
  have drift := test i _ _ hc
  rw [hc.touch] at drift
  have cont := (((P i).proj_cont.comp hF).comp_continuousOn sol.cont).add
    (loss_cont (P i).rate t (A (P i) u t)).continuousOn
  apply (left_limit cont ht).eventually_le_const
  ·
    simp only [Pi.add_apply, Function.comp_apply, loss_end]
    exact drift

end Hold
