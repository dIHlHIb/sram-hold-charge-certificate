import Contact
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A separate a.e. derivative interface for the first-contact theorem.
Absolute continuity on compact time intervals is expressed by the usual
primitive characterization. Its density is arbitrary, independent of the ODE.
Lebesgue differentiation identifies the density from the derivative equation. -/

noncomputable section
open Real MeasureTheory Set Filter Topology IsUnifLocDoublingMeasure
namespace Hold

theorem primitive_deriv_ae {v : ℝ → ℝ} (hv : LocallyIntegrable v) :
    ∀ᵐ x : ℝ, HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, v s) (v x) x := by
  have hi := local_of_locallyIntegrable hv
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hv] with x hx
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · apply Tendsto.congr' _ (hx.comp (Real.tendsto_Icc_vitaliFamily_left x))
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y < x at hy
    simp only [Function.comp_apply, setAverage_eq, volume_real_Icc_of_le hy.le,
      smul_eq_mul, integral_Icc_eq_integral_Ioc]
    rw [intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x),
      intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy.le,
      show y - x = -(x - y) by ring, neg_div_neg_eq, div_eq_mul_inv, mul_comm]
  · apply Tendsto.congr' _ (hx.comp (Real.tendsto_Icc_vitaliFamily_right x))
    filter_upwards [self_mem_nhdsWithin] with y hy
    change x < y at hy
    simp only [Function.comp_apply, setAverage_eq, volume_real_Icc_of_le hy.le,
      smul_eq_mul, integral_Icc_eq_integral_Ioc]
    rw [intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x),
      intervalIntegral.integral_of_le hy.le, div_eq_mul_inv, mul_comm]

def primitive (z₀ : Vec) (v : ℝ → Vec) (t : ℝ) :=
  z₀ + ((∫ s in (0 : ℝ)..t, (v s).1), (∫ s in (0 : ℝ)..t, (v s).2))

def ACPath (z : ℝ → Vec) : Prop :=
  ∃ v : ℝ → Vec, LocallyIntegrable (fun s => (v s).1) ∧
    LocallyIntegrable (fun s => (v s).2) ∧ ∀ t, 0 ≤ t → z t = primitive (z 0) v t

variable {z f u : ℝ → Vec} {T B : ℝ}

/-- An a.e. equation determines the AC density, even if it fails at every
individual tile change. We allow arbitrary locally integrable current selections. -/
theorem Solution.of_ac (ac : ACPath z) (inp : Input T B u)
    (hf₁ : Local (fun s => (f s).1)) (hf₂ : Local (fun s => (f s).2))
    (ode : ∀ᵐ s : ℝ, 0 < s → HasDerivAt z (f s + u s) s) : Solution z f u := by
  obtain ⟨v, hv₁, hv₂, he⟩ := ac
  have heq : ∀ᵐ s : ℝ, 0 < s → v s = f s + u s := by
    filter_upwards [primitive_deriv_ae hv₁, primitive_deriv_ae hv₂, ode] with s h₁ h₂ hs
    intro hpos
    have hd : HasDerivAt (primitive (z 0) v) (v s) s :=
      (h₁.prodMk h₂).const_add (z 0)
    have local_eq : z =ᶠ[𝓝 s] primitive (z 0) v :=
      (eventually_ge_nhds hpos).mono he
    exact (hd.congr_of_eventuallyEq local_eq).unique (hs hpos)
  refine ⟨fun a b => (hf₁ a b).add (inp.first a b),
    fun a b => (hf₂ a b).add (inp.second a b), ?_⟩
  intro t ht
  rw [he t ht]
  unfold primitive
  congr 2
  · apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht]
    filter_upwards [heq] with s hs
    exact fun h => congrArg Prod.fst (hs h.1)
  · apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht]
    filter_upwards [heq] with s hs
    exact fun h => congrArg Prod.snd (hs h.1)

theorem first_contact_ac {ι : Type*} [Finite ι] {P : ι → Face}
    (hT : 0 < T) (inp : Input T B u) {F : Vec → Vec} (hF : Continuous F)
    (ac : ACPath z) (ode : ∀ᵐ s : ℝ, 0 < s → HasDerivAt z (F (z s) + u s) s)
    (start : ∀ i, (P i).proj (z 0) < (P i).K)
    (test : ∀ i y a, Contact T B P i y a →
      (P i).proj (F y) + (P i).rate * ((P i).proj y - (P i).K) < 0) :
    ∀ t, 0 ≤ t → ∀ i, (P i).proj (z t) < (P i).K + A (P i) u t := by
  -- Use the continuous primitive before zero as a convenient extension.
  obtain ⟨v, hv₁, hv₂, he⟩ := ac
  let g := primitive (z 0) v
  have eq (t : ℝ) (ht : 0 ≤ t) : g t = z t := (he t ht).symm
  have cont : Continuous g := continuous_const.add
    ((intervalIntegral.continuous_primitive (local_of_locallyIntegrable hv₁) 0).prodMk
      (intervalIntegral.continuous_primitive (local_of_locallyIntegrable hv₂) 0))
  have acg : ACPath g := ⟨v, hv₁, hv₂, fun t _ => by rw [eq 0 le_rfl]⟩
  have ode_g : ∀ᵐ s : ℝ, 0 < s → HasDerivAt g ((F ∘ g) s + u s) s := by
    filter_upwards [ode] with s hs
    intro hpos
    rw [Function.comp_apply, eq s hpos.le]
    exact (hs hpos).congr_of_eventuallyEq ((eventually_ge_nhds hpos).mono eq)
  have sol := Solution.of_ac acg inp
    (fun a b => (hF.comp cont).fst.intervalIntegrable a b)
    (fun a b => (hF.comp cont).snd.intervalIntegrable a b) ode_g
  intro t ht
  rw [← eq t ht]
  exact first_contact hT inp hF sol (fun i => by rw [eq 0 le_rfl]; exact start i) test t ht

end Hold
