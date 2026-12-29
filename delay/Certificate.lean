import Cover
import High
import Kernel
noncomputable section
open Set
namespace Delay.Path
variable {c R E D τ : ℝ} (p : Path c R E D τ)

/-- The numerical premise of someLow is now discharged in the kernel. -/
theorem lowRead (low : p.hasLow) {t : ℝ} (ht : t ∈ Icc 80 D) (te : t ≤ E) :
    p.h.v t < 0.9293 :=
  p.someLow (p.arithmetic Grid.verified) low ht te

/-- Any evaluation prefix on which the input intervals hold. Readout is
    conditional on the pulse still being on its plateau at the test time. -/
theorem certificate {t : ℝ} (ht : t ∈ Icc 0 E) :
    p.h.v t ∈ Ioo 0.703 1.053636 ∧ p.f.v t ∈ Ioo 0.703 1.053636 ∧
    (t ∈ Icc 80 D →
      (p.h.m = 0 ∧ p.f.m = 0 → 0.970493 < p.h.v t) ∧
      (0 < p.h.m+p.f.m → p.h.v t < 0.9293)) := by
  obtain ⟨a,b⟩ := p.lower ht
  obtain ⟨x,y⟩ := p.upper ht
  refine ⟨⟨a,x⟩,⟨b,y⟩,fun h => ⟨fun e => p.allHigh e.1 e.2 ht h,fun l => ?_⟩⟩
  apply p.lowRead _ h ht.2
  unfold hasLow
  exact_mod_cast (show 1 ≤ p.h.m+p.f.m by omega)

#print axioms lowRead
#print axioms certificate
end Delay.Path
