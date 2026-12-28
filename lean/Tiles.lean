import Contact

/-! Finite closed voltage tiles. The input is the real inequality certified
by each outward interval comparison, with exact series as the link caps. -/

noncomputable section
open Set Filter Topology
namespace Hold

variable {ι κ : Type*} {T B : ℝ} {P : ι → Face} {Ω : Set Vec}

/-- Voltage patch and bounds on p·z (lower and upper) and p·F (upper).
The projection bounds need not be sharp. -/
structure Tile (ι : Type*) where
  patch : Set Vec
  closed : IsClosed patch
  lo : ι → ℝ
  hi : ι → ℝ
  drift : ι → ℝ

def Tile.kept (d : Tile ι) (T B : ℝ) (P : ι → Face) : Prop :=
  ∀ j, d.lo j ≤ (P j).K + B * (P j).cap T

/-- The three successful branches for a face on a retained tile. -/
def Tile.passes (d : Tile ι) (T B : ℝ) (P : ι → Face) (i : ι) : Prop :=
  d.hi i < (P i).K ∨
  d.drift i + (P i).rate * (d.hi i - (P i).K) < 0 ∨
  ∃ j c, 0 ≤ c ∧ d.lo j - (P j).K > c * (d.hi i - (P i).K) + B * linkCap T (P i) (P j) c

def Tile.encloses (d : Tile ι) (P : ι → Face) (y g : Vec) : Prop :=
  ∀ j, d.lo j ≤ (P j).proj y ∧ (P j).proj y ≤ d.hi j ∧ (P j).proj g ≤ d.drift j

structure Audit (T B : ℝ) (P : ι → Face) (Ω : Set Vec) (grid : κ → Tile ι) : Prop where
  opened : IsOpen Ω
  cover : ∀ x ∈ closure Ω, ∃ k, x ∈ (grid k).patch
  interior : ∀ k, (grid k).kept T B P → (grid k).patch ⊆ Ω
  passes : ∀ k, (grid k).kept T B P → ∀ i, (grid k).passes T B P i

variable {d : Tile ι} {y g : Vec} {grid : κ → Tile ι}

theorem Tile.encloses.kept (e : d.encloses P y g) (h : Outer T B P y) :
    d.kept T B P := fun j => (e j).1.trans (h j)

/-- Neither the below-K branch nor a history exclusion can hide a true
contact, even when several faces touch simultaneously. -/
theorem Tile.contact_drift {i : ι} {a : ι → ℝ} (e : d.encloses P y g)
    (hc : Contact T B P i y a) (hp : d.passes T B P i) :
    d.drift i + (P i).rate * a i < 0 := by
  have ub : a i ≤ d.hi i - (P i).K := by
    rw [← hc.touch]
    exact sub_le_sub (e i).2.1 le_rfl
  rcases hp with below | drift | ⟨j, c, hc0, exclude⟩
  · linarith only [below, ub, hc.nonneg i]
  · exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_left ub (P i).pos.le) _) drift
  · linarith only [exclude, (e j).1, hc.below j, hc.links j c hc0,
      mul_le_mul_of_nonneg_left ub hc0]

variable {x z f u : ℝ → Vec}

/-- The device-law interface. Only points of the closed chart must be
enclosed. At a shared edge the enclosures hold on every incident tile. -/
def Enclosed (P : ι → Face) (Ω : Set Vec) (grid : κ → Tile ι)
    (x z f : ℝ → Vec) : Prop :=
  ∀ s, 0 ≤ s → x s ∈ closure Ω → ∀ k, x s ∈ (grid k).patch →
    (grid k).encloses P (z s) (f s)

def Certified (T B : ℝ) (P : ι → Face) (grid : κ → Tile ι) (v : Vec) :=
  ∃ k, v ∈ (grid k).patch ∧ (grid k).kept T B P

theorem Audit.retained (audit : Audit T B P Ω grid) (encl : Enclosed P Ω grid x z f)
    {t : ℝ} (ht : 0 ≤ t) (hd : x t ∈ closure Ω) (h : Outer T B P (z t)) :
    Certified T B P grid (x t) := by
  obtain ⟨k, hk⟩ := audit.cover _ hd
  exact ⟨k, hk, (encl t ht hd k hk).kept h⟩

variable [Finite κ]

/-- Finiteness lets us intersect the neighborhoods for all tiles. For a
tile missing the endpoint we use its open complement. For every incident
tile we have a strict upper bound at the endpoint and a continuous loss. -/
theorem Audit.near (audit : Audit T B P Ω grid) (encl : Enclosed P Ω grid x z f)
    (hx : Continuous x) {t : ℝ} (ht : 0 < t) (hd : x t ∈ Ω)
    {i : ι} (hc : Contact T B P i (z t) (fun j => A (P j) u t)) :
    ∀ᶠ s in 𝓝[<] t, (P i).proj (f s) + loss (P i).rate t (A (P i) u t) s ≤ 0 := by
  let L := loss (P i).rate t (A (P i) u t)
  have all : ∀ᶠ s in 𝓝 t, ∀ k, x s ∈ (grid k).patch → (grid k).drift i + L s < 0 := by
    apply eventually_all.mpr
    intro k
    by_cases hk : x t ∈ (grid k).patch
    · have he := encl t ht.le (subset_closure hd) k hk
      have h := Tile.contact_drift he hc (audit.passes k (he.kept hc.outer) i)
      have at_t : (grid k).drift i + L t < 0 := by simpa [L] using h
      have cont : Continuous (fun s => (grid k).drift i + L s) :=
        continuous_const.add (loss_cont _ _ _)
      exact (cont.continuousAt.eventually_lt continuousAt_const at_t).mono
        (fun _ hs _ => hs)
    · have miss : ∀ᶠ s in 𝓝 t, x s ∉ (grid k).patch :=
        hx.continuousAt.preimage_mem_nhds ((grid k).closed.isOpen_compl.mem_nhds hk)
      exact miss.mono (fun _ hs h => (hs h).elim)
  have dom : ∀ᶠ s in 𝓝 t, x s ∈ Ω := hx.continuousAt.preimage_mem_nhds (audit.opened.mem_nhds hd)
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [all, dom, Ici_mem_nhds ht] with s hs hΩ h0
  obtain ⟨k, hk⟩ := audit.cover (x s) (subset_closure hΩ)
  have hle := (encl s h0 (subset_closure hΩ) k hk i).2.2
  exact (add_le_add hle le_rfl).trans (hs k hk).le

variable [Finite ι]

/-- The finite tile theorem. The current selection f may be discontinuous.
There is no assumption of a global tile enclosure after exiting the chart. -/
theorem first_contact_tiles (hT : 0 < T) (inp : Input T B u) (sol : Solution z f u)
    (hx : Continuous x) (start : ∀ i, (P i).proj (z 0) < (P i).K) (h0 : x 0 ∈ Ω)
    (audit : Audit T B P Ω grid) (encl : Enclosed P Ω grid x z f) :
    ∀ t, 0 ≤ t → x t ∈ Ω ∧ Certified T B P grid (x t) ∧
      ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t := by
  let D := x ⁻¹' Ω
  have dom : closure D ⊆ x ⁻¹' closure Ω :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hx)
  have stay (t : ℝ) (ht : 0 ≤ t) (hd : t ∈ closure D) (h : Outer T B P (z t)) : t ∈ D := by
    obtain ⟨k, hk, keep⟩ := audit.retained encl ht (dom hd) h
    exact audit.interior k keep hk
  intro t ht
  obtain ⟨hd, below⟩ := barrier hT inp sol start (audit.opened.preimage hx) h0 stay
    (fun _ hpos inside _ hc => audit.near encl hx hpos inside hc) t ht
  have outer : Outer T B P (z t) := fun j =>
    (below j).le.trans (add_le_add le_rfl (A_cap inp hT _ ht))
  exact ⟨hd, audit.retained encl ht (subset_closure hd) outer, below⟩

end Hold
