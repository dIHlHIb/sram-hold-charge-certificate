import History

/-! Integral form of the absolutely continuous equation. A comparison on a
left interval avoids differentiating the solution or its history at contact. -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Hold

variable {u z f : ℝ → Vec} {a t T B l : ℝ} {w : ℝ → ℝ}

/-- The AC equation z' = f + u a.e., specified by its primitive on [0,∞).
Here f is the restoring current along the trajectory, e.g. f = F ∘ z. -/
structure Solution (z f u : ℝ → Vec) : Prop where
  first : Local (fun s => (f s).1 + (u s).1)
  second : Local (fun s => (f s).2 + (u s).2)
  equation : ∀ t, 0 ≤ t → z t = z 0 +
    ((∫ s in (0 : ℝ)..t, (f s).1 + (u s).1), (∫ s in (0 : ℝ)..t, (f s).2 + (u s).2))

theorem Solution.cont (h : Solution z f u) : ContinuousOn z (Ici 0) := by
  exact (continuous_const.add ((intervalIntegral.continuous_primitive h.first 0).prodMk
    (intervalIntegral.continuous_primitive h.second 0))).continuousOn.congr h.equation

theorem Solution.proj_local (h : Solution z f u) (p : Face) :
    Local (fun s => p.proj (f s + u s)) :=
  fun x y => ((h.first x y).const_mul p.dir.1).add ((h.second x y).const_mul p.dir.2)

theorem Solution.increment (h : Solution z f u) (p : Face) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    p.proj (z t) - p.proj (z a) = ∫ s in a..t, p.proj (f s + u s) := by
  rw [h.equation t ht, h.equation a ha]
  simp only [Face.proj, dot, Prod.fst_add, Prod.snd_add]
  rw [intervalIntegral.integral_add ((h.first a t).const_mul p.dir.1)
    ((h.second a t).const_mul p.dir.2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (h.first 0 a) (h.first a t),
    ← intervalIntegral.integral_add_adjacent_intervals (h.second 0 a) (h.second a t)]
  ring

theorem history_factor (l t : ℝ) (w : ℝ → ℝ) :
    history l w t = exp (-l*t) * ∫ s in (0 : ℝ)..t, exp (l*s) * w s := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← exp_add]
  congr 2
  ring

theorem history_continuous (hw : Local w) (l : ℝ) : Continuous (history l w) := by
  have h : Local (fun s => exp (l*s) * w s) := fun a b =>
    (hw a b).continuousOn_mul (by fun_prop)
  simp_rw [show history l w = _ from funext (fun t => history_factor l t w)]
  exact (show Continuous (fun t => exp (-l*t)) by fun_prop).mul
    (intervalIntegral.continuous_primitive h 0)

/-- Undo decay as far as a. Every new input then has weight at least one. -/
theorem recover (hw : Local w) (hn : ∀ s, 0 ≤ w s) (hl : 0 < l) (hat : a ≤ t) :
    history l w a + (∫ s in a..t, w s) ≤ exp (l*(t-a)) * history l w t := by
  have h : Local (fun s => exp (l*(s-a)) * w s) :=
    fun x y => (hw x y).continuousOn_mul (by fun_prop)
  calc
    _ ≤ (∫ s in (0 : ℝ)..a, exp (l*(s-a)) * w s) +
        ∫ s in a..t, exp (l*(s-a)) * w s := by
      apply add_le_add
      · apply le_of_eq
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [show -l * (a-s) = l*(s-a) by ring]
      · refine intervalIntegral.integral_mono_on hat (hw a t) (h a t) ?_
        intro s hs
        exact le_mul_of_one_le_left (hn s)
          (one_le_exp_iff.mpr (mul_nonneg hl.le (sub_nonneg.mpr hs.1)))
    _ = _ := by
      rw [intervalIntegral.integral_add_adjacent_intervals (h 0 a) (h a t),
        history, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← mul_assoc, ← exp_add, show l*(t-a) + -l*(t-s) = l*(s-a) by ring]

/-- Viewed from the right endpoint, this continuous correction tends
to λ A(t) as s tends to t. -/
def loss (l t y s : ℝ) := l * exp (l*(t-s)) * y

theorem loss_cont (l t y : ℝ) : Continuous (loss l t y) := by
  unfold loss
  fun_prop

@[simp] theorem loss_end (l t y : ℝ) : loss l t y t = l * y := by simp [loss]

theorem integral_loss (l a t y : ℝ) :
    (∫ s in a..t, loss l t y s) = exp (l*(t-a))*y - y := by
  let g (s : ℝ) := -(exp (l*(t-s))*y)
  have hd (s : ℝ) : HasDerivAt g (loss l t y s) s := by
    have h := (((((hasDerivAt_id' s).const_sub t).const_mul l).exp).mul_const y).neg
    convert h using 1
    unfold loss
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((loss_cont _ _ _).intervalIntegrable a t)]
  simp [g]
  ring

/-- If the projected restoring current beats the correction to the left,
the residual cannot increase up to the endpoint. -/
theorem no_rise (sol : Solution z f u) (inp : Input T B u) (p : Face)
    (ha : 0 ≤ a) (hat : a ≤ t)
    (h : ∀ s ∈ Ioo a t, p.proj (f s) + loss p.rate t (A p u t) s ≤ 0) :
    p.proj (z t) - p.K - A p u t ≤ p.proj (z a) - p.K - A p u a := by
  have hw := inp.weight_local p
  have hi := (loss_cont p.rate t (A p u t)).intervalIntegrable a t (μ := volume)
  have hinc : p.proj (z t) - p.proj (z a) ≤
      ∫ s in a..t, weight p u s - loss p.rate t (A p u t) s := by
    rw [sol.increment p ha (ha.trans hat)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hat (sol.proj_local p a t)
      ((hw a t).sub hi) ?_
    intro s hs
    have hlin : p.proj (f s + u s) = p.proj (f s) + p.proj (u s) := by
      simp only [Face.proj, dot, Prod.fst_add, Prod.snd_add]
      ring
    linarith only [hlin, proj_le_weight p u s, h s hs]
  rw [intervalIntegral.integral_sub (hw a t) hi, integral_loss] at hinc
  have hr := recover hw (weight_nonneg p u) p.pos hat
  unfold A at *
  linarith only [hr, hinc]

end Hold
