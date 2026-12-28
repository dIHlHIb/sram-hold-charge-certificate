import AC
import Hold

/-! From the checker's upper estimates to the real audit, and from an
a.e. evolution equation to tiled safety. No rounding operation is evaluated. -/

noncomputable section
open Set MeasureTheory
namespace Hold

variable {ι κ : Type*} {T B : ℝ} {P : ι → Face} {Ω : Set Vec} {grid : κ → Tile ι}

/-- The checker may round each outer limit and each selected link upward.
Here H is its estimate for that link, and limit is the array used to cull tiles.
Only the links actually used to exclude contacts need witnesses. -/
theorem Audit.of_checker (hb : 0 ≤ B) (ho : IsOpen Ω)
    (cover : ∀ x ∈ closure Ω, ∃ k, x ∈ (grid k).patch)
    (limit : ι → ℝ) (upper : ∀ i, (P i).K + B * (P i).cap T ≤ limit i)
    (check : ∀ k, (∀ j, (grid k).lo j ≤ limit j) →
      (grid k).patch ⊆ Ω ∧ ∀ i,
        (grid k).hi i < (P i).K ∨
        (grid k).drift i + (P i).rate * ((grid k).hi i - (P i).K) < 0 ∨
        ∃ j c H, 0 ≤ c ∧ linkCap T (P i) (P j) c ≤ H ∧
          0 < (grid k).lo j - (P j).K - c * ((grid k).hi i - (P i).K) - B * H) :
    Audit T B P Ω grid := by
  have kept (k : κ) (h : (grid k).kept T B P) (j : ι) :=
    (h j).trans (upper j)
  refine ⟨ho, cover, fun k h => (check k (kept k h)).1, ?_⟩
  intro k h i
  rcases (check k (kept k h)).2 i with h₁ | h₂ | ⟨j, c, H, hc, hH, h₃⟩
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₂)
  · refine Or.inr (Or.inr ⟨j, c, hc, ?_⟩)
    linarith only [h₃, mul_le_mul_of_nonneg_left hH hb]

variable [Finite ι] [Finite κ] {x z f u : ℝ → Vec}

theorem first_contact_tiles_ac (hT : 0 < T) (inp : Input T B u)
    (ac : ACPath z) (hf₁ : Local (fun s => (f s).1)) (hf₂ : Local (fun s => (f s).2))
    (ode : ∀ᵐ s : ℝ, 0 < s → HasDerivAt z (f s + u s) s)
    (hx : Continuous x) (start : ∀ i, (P i).proj (z 0) < (P i).K) (h0 : x 0 ∈ Ω)
    (audit : Audit T B P Ω grid) (encl : Enclosed P Ω grid x z f) :
    ∀ t, 0 ≤ t → x t ∈ Ω ∧ Certified T B P grid (x t) ∧
      ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t :=
  first_contact_tiles hT inp (Solution.of_ac ac inp hf₁ hf₂ ode) hx start h0 audit encl

theorem Input.weaken {b : ℝ} (inp : Input T b u) (h : b ≤ B) : Input T B u :=
  ⟨inp.first, inp.second, fun a ha => (inp.first_budget a ha).trans h,
    fun a ha => (inp.second_budget a ha).trans h⟩

variable {model : Device} {δ : Offsets} {bl q : ℝ → Vec}

/-- The 0.12 fC design target for either highlighted offset row. -/
theorem hold_target {r : Row} (row : r = row560 ∨ r = row600)
    (cert : RowCertificate r model P Ω grid)
    (offsets : InBox r δ) (rails : ∀ t, 0 ≤ t → Rails r (bl t))
    (law : ∀ t, 0 ≤ t → model r.supply δ (bl t) (dev r.supply (q t)) (z t) (f t))
    (hq : Continuous q) (init : NearRails (dev r.supply (q 0)))
    (inp : Input 10 0.12 u) (sol : Solution z f u) :
    ∀ t, 0 ≤ t → Certified 10 r.budget P grid (dev r.supply (q t)) ∧
      r.supply / 2 < (q t).1 ∧ (q t).2 < r.supply / 2 := by
  have enough : (0.12 : ℝ) ≤ r.budget := by
    rcases row with rfl | rfl <;> norm_num [row560, row600]
  intro t ht
  have h := hold_row cert offsets rails law hq init (inp.weaken enough) sol t ht
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Nominal 1 V row. All six offsets are fixed to zero. -/
theorem hold_nominal (cert : RowCertificate nominal model P Ω grid)
    (rails : ∀ t, 0 ≤ t → Rails nominal (bl t))
    (law : ∀ t, 0 ≤ t → model 1 (fun _ => 0) (bl t) (dev 1 (q t)) (z t) (f t))
    (hq : Continuous q) (init : NearRails (dev 1 (q 0)))
    (inp : Input 10 1.498 u) (sol : Solution z f u) :
    ∀ t, 0 ≤ t → Certified 10 1.498 P grid (dev 1 (q t)) ∧
      1 / 2 < (q t).1 ∧ (q t).2 < 1 / 2 := by
  have offsets : InBox nominal (fun _ => 0) := by simp [InBox, nominal]
  intro t ht
  have h := hold_row cert offsets rails law hq init inp sol t ht
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Hold
