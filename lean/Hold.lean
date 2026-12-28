import Tiles

/-! Conditional 6T hold claim. The model relation, its initial enclosure,
and the numerical interval audit are external inputs. -/

noncomputable section
open Set
namespace Hold

structure Row where
  supply : ℝ
  shift : ℝ
  budget : ℝ

abbrev Offsets := Fin 6 → ℝ

/-- Arguments are VDD, the six fixed gate offsets, bit lines, oriented
voltage deviations x, signed charge change z and restoring current f.
The choice of transistor law and the reference charge belong to the model. -/
abbrev Device := ℝ → Offsets → Vec → Vec → Vec → Vec → Prop

def InBox (r : Row) (δ : Offsets) := ∀ i, |δ i| ≤ r.shift

def Rails (r : Row) (b : Vec) := b.1 ∈ Icc 0 r.supply ∧ b.2 ∈ Icc 0 r.supply

/-- Node order is stored high, stored low. -/
def dev (V : ℝ) (q : Vec) : Vec := (V - q.1, q.2)

def NearRails (x : Vec) := |x.1| ≤ 0.00025 ∧ |x.2| ≤ 0.00025

variable {ι κ : Type*}

/-- Obligations on an external certificate for one fixed row of the table.
All numerical enclosure statements concern individual points, not future paths. -/
structure RowCertificate (r : Row) (model : Device) (P : ι → Face)
    (Ω : Set Vec) (grid : κ → Tile ι) : Prop where
  audit : Audit 10 r.budget P Ω grid
  safe : ∀ k, (grid k).kept 10 r.budget P → ∀ x ∈ (grid k).patch,
    x.1 < r.supply / 2 ∧ x.2 < r.supply / 2
  initial : ∀ δ b x y g, InBox r δ → Rails r b → model r.supply δ b x y g →
    NearRails x → x ∈ Ω ∧ ∀ i, (P i).proj y < (P i).K
  bounds : ∀ δ b x y g, InBox r δ → Rails r b → model r.supply δ b x y g →
    x ∈ closure Ω → ∀ k, x ∈ (grid k).patch → (grid k).encloses P y g

variable [Finite ι] [Finite κ] {P : ι → Face} {Ω : Set Vec} {grid : κ → Tile ι}
    {model : Device} {δ : Offsets} {bl q z f u : ℝ → Vec}

/-- At every nonnegative time the voltage is in a retained tile, both
nodes stay strictly on their stored sides, and all charge faces are strict. -/
theorem hold_row {r : Row} (cert : RowCertificate r model P Ω grid)
    (offsets : InBox r δ) (rails : ∀ t, 0 ≤ t → Rails r (bl t))
    (law : ∀ t, 0 ≤ t → model r.supply δ (bl t) (dev r.supply (q t)) (z t) (f t))
    (hq : Continuous q) (init : NearRails (dev r.supply (q 0)))
    (inp : Input 10 r.budget u) (sol : Solution z f u) :
    ∀ t, 0 ≤ t → Certified 10 r.budget P grid (dev r.supply (q t)) ∧
      r.supply / 2 < (q t).1 ∧ (q t).2 < r.supply / 2 ∧
      ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t := by
  let x := fun t => dev r.supply (q t)
  have hx : Continuous x := (continuous_const.sub hq.fst).prodMk hq.snd
  obtain ⟨inside, start⟩ := cert.initial _ _ _ _ _ offsets (rails 0 le_rfl) (law 0 le_rfl) init
  have encl : Enclosed P Ω grid x z f :=
    fun t ht => cert.bounds _ _ _ _ _ offsets (rails t ht) (law t ht)
  intro t ht
  obtain ⟨_, kept, strict⟩ := first_contact_tiles (by norm_num : (0 : ℝ) < 10) inp sol
    hx start inside cert.audit encl t ht
  refine ⟨kept, ?_⟩
  obtain ⟨k, hk, hkeep⟩ := kept
  have hs := cert.safe k hkeep _ hk
  change r.supply - (q t).1 < r.supply / 2 ∧ (q t).2 < r.supply / 2 at hs
  exact ⟨by linarith only [hs.1], hs.2, strict⟩

def row560 : Row := ⟨0.56, 0.03, 0.122875⟩
def row600 : Row := ⟨0.60, 0.06, 0.129091⟩
def nominal : Row := ⟨1, 0, 1.498⟩

/-- 0.56 V, independent ±30 mV offsets, 0.122875 fC per node per 10 ps.
No numerical validity of the imported row is asserted here. -/
theorem hold_056 (cert : RowCertificate row560 model P Ω grid)
    (offsets : ∀ i, |δ i| ≤ 0.03)
    (rails : ∀ t, 0 ≤ t → (bl t).1 ∈ Icc 0 0.56 ∧ (bl t).2 ∈ Icc 0 0.56)
    (law : ∀ t, 0 ≤ t → model 0.56 δ (bl t) (dev 0.56 (q t)) (z t) (f t))
    (hq : Continuous q) (init : NearRails (dev 0.56 (q 0)))
    (inp : Input 10 0.122875 u) (sol : Solution z f u) :
    ∀ t, 0 ≤ t → Certified 10 0.122875 P grid (dev 0.56 (q t)) ∧
      0.28 < (q t).1 ∧ (q t).2 < 0.28 := by
  intro t ht
  have h := hold_row cert offsets rails law hq init inp sol t ht
  have half : row560.supply / 2 = 0.28 := by norm_num [row560]
  exact ⟨h.1, half ▸ h.2.1, half ▸ h.2.2.1⟩

end Hold
