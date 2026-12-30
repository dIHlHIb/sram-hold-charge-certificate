import Checker

/-! Conditional hold statement at 0.9 V, offsets ±30 mV and 1.029 fC.
The certificate `cert` is a hypothesis. Nothing here depends on a transistor card:
the same text compiles with any other budget. The number is the interval program's result. -/

noncomputable section
namespace Hold
open Set
variable {ι κ : Type*} [Finite ι] [Finite κ] {P : ι → Face} {Ω : Set Vec}
    {grid : κ → Tile ι} {model : Device} {δ : Offsets} {bl q z f u : ℝ → Vec}

def row_32_900 : Row := ⟨0.9, 0.03, 1.029⟩
theorem hold_32_900 (cert : RowCertificate row_32_900 model P Ω grid)
    (offsets : ∀ i, |δ i| ≤ 0.03)
    (rails : ∀ t, 0 ≤ t → (bl t).1 ∈ Icc 0 0.9 ∧ (bl t).2 ∈ Icc 0 0.9)
    (law : ∀ t, 0 ≤ t → model 0.9 δ (bl t) (dev 0.9 (q t)) (z t) (f t))
    (hq : Continuous q) (init : NearRails (dev 0.9 (q 0)))
    (inp : Input 10 1.029 u) (sol : Solution z f u) :
    ∀ t, 0 ≤ t → Certified 10 1.029 P grid (dev 0.9 (q t)) ∧
      0.45 < (q t).1 ∧ (q t).2 < 0.45 := by
  intro t ht
  have h := hold_row cert offsets rails law hq init inp sol t ht
  have half : row_32_900.supply / 2 = 0.45 := by norm_num [row_32_900]
  exact ⟨h.1, half ▸ h.2.1, half ▸ h.2.2.1⟩

#print axioms hold_32_900

end Hold
