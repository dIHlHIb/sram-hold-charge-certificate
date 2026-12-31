import Tiles

/-! A conditional first-contact rule for voltage jumps.
The hypothesis at a possible exit is an intermediate-value property:
the completed voltage path must meet the chart boundary with the same
charge. It does not assume either retention or any barrier inequality.
All numerical enclosures, the inverse branch and existence remain external. -/

noncomputable section
open Set Filter Topology
namespace Hold

variable {ι κ : Type*} {T B : ℝ} {P : ι → Face} {Ω : Set Vec}
    {grid : κ → Tile ι} {x z f u : ℝ → Vec} {D : Set ℝ}

def chargeBox (d : Tile ι) (P : ι → Face) (y : Vec) : Prop :=
  ∀ j, (P j).proj y ∈ Icc (d.lo j) (d.hi j)

theorem chargeBox_closed (d : Tile ι) (P : ι → Face) :
    IsClosed {y | chargeBox d P y} := by
  unfold chargeBox
  rw [setOf_forall]
  exact isClosed_iInter (fun j => isClosed_Icc.preimage (P j).proj_cont)

/-- D is any open set of times on which all values of the completed
voltage path are in the chart. At an exit, only the charge of a point
on the intervening path is required. The actual voltage may jump. -/
structure ChartPath (D : Set ℝ) (Ω : Set Vec) (grid : κ → Tile ι) (P : ι → Face)
    (x z : ℝ → Vec) : Prop where
  opened : IsOpen D
  init : 0 ∈ D
  inside : ∀ t, 0 ≤ t → t ∈ D → x t ∈ Ω
  exit : ∀ t, 0 ≤ t → t ∈ closure D → t ∉ D →
    ∃ v ∈ closure Ω, v ∉ Ω ∧ ∀ k, v ∈ (grid k).patch → chargeBox (grid k) P (z t)

variable [Finite κ]

/-- Inspect charge boxes at the limiting charge. A box missing that
charge is excluded on an open neighborhood, even if voltage jumps. -/
theorem near_jump (audit : Audit T B P Ω grid) (encl : Enclosed P Ω grid x z f)
    (sol : Solution z f u) (path : ChartPath D Ω grid P x z)
    {t : ℝ} (ht : 0 < t) (hd : t ∈ D)
    {i : ι} (hc : Contact T B P i (z t) (fun j => A (P j) u t)) :
    ∀ᶠ s in 𝓝[<] t, (P i).proj (f s) + loss (P i).rate t (A (P i) u t) s ≤ 0 := by
  let L := loss (P i).rate t (A (P i) u t)
  have all : ∀ᶠ s in 𝓝 t, ∀ k, (grid k).encloses P (z s) (f s) →
      (grid k).drift i + L s < 0 := by
    apply eventually_all.mpr
    intro k
    by_cases h : chargeBox (grid k) P (z t)
    · have keep : (grid k).kept T B P := fun j => (h j).1.trans (hc.outer j)
      have cont : Continuous (fun s => (grid k).drift i + L s) :=
        continuous_const.add (loss_cont _ _ _)
      by_cases good : (grid k).drift i + L t < 0
      · exact (cont.continuousAt.eventually_lt continuousAt_const good).mono
          (fun _ hs _ => hs)
      · apply Eventually.of_forall
        intro s he
        have atCharge : (grid k).encloses P (z t) (f s) :=
          fun j => ⟨(h j).1, (h j).2, (he j).2.2⟩
        have hneg := Tile.contact_drift atCharge hc (audit.passes k keep i)
        exact (good (by simpa [L] using hneg)).elim
    · have miss : ∀ᶠ s in 𝓝 t, ¬chargeBox (grid k) P (z s) :=
        (sol.cont.continuousAt (Ici_mem_nhds ht)).preimage_mem_nhds
          ((chargeBox_closed (grid k) P).isOpen_compl.mem_nhds h)
      exact miss.mono fun _ hs he => (hs fun j => ⟨(he j).1, (he j).2.1⟩).elim
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [all, path.opened.mem_nhds hd, Ici_mem_nhds ht] with s hs hD h0
  have hΩ := subset_closure (path.inside s h0 hD)
  obtain ⟨k, hk⟩ := audit.cover _ hΩ
  have he := encl s h0 hΩ k hk
  exact (add_le_add (he i).2.2 le_rfl).trans (hs k he).le

variable [Finite ι]

theorem first_contact_jumps (hT : 0 < T) (inp : Input T B u) (sol : Solution z f u)
    (path : ChartPath D Ω grid P x z) (start : ∀ i, (P i).proj (z 0) < (P i).K)
    (audit : Audit T B P Ω grid) (encl : Enclosed P Ω grid x z f) :
    ∀ t, 0 ≤ t → x t ∈ Ω ∧ Certified T B P grid (x t) ∧
      ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t := by
  have stay (t : ℝ) (ht : 0 ≤ t) (hd : t ∈ closure D) (h : Outer T B P (z t)) : t ∈ D := by
    by_contra hn
    obtain ⟨v, hv, hv', box⟩ := path.exit t ht hd hn
    obtain ⟨k, hk⟩ := audit.cover _ hv
    have keep : (grid k).kept T B P := fun j => (box k hk j).1.trans (h j)
    exact hv' (audit.interior k keep hk)
  intro t ht
  obtain ⟨hd, below⟩ := barrier hT inp sol start path.opened path.init stay
    (fun _ hp hi _ hc => near_jump audit encl sol path hp hi hc) t ht
  have outer : Outer T B P (z t) := fun j =>
    (below j).le.trans (add_le_add le_rfl (A_cap inp hT _ ht))
  have hx := path.inside t ht hd
  exact ⟨hx, audit.retained encl ht (subset_closure hx) outer, below⟩

end Hold
