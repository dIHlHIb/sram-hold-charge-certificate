import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sliding budgets for scalar inputs. All integrals are Lebesgue integrals.
The time domain starts at zero. Values at negative arguments are never used
in a bound and may be extended by zero for the integrability condition. -/

noncomputable section
open Real MeasureTheory Set
namespace Hold

def Local (u : ℝ → ℝ) : Prop :=
  ∀ a b, IntervalIntegrable u volume a b

theorem local_of_locallyIntegrable {u : ℝ → ℝ} (hu : LocallyIntegrable u) : Local u :=
  fun _ _ => intervalIntegrable_iff'.mpr (hu.integrableOn_isCompact isCompact_uIcc)

structure Window (T B : ℝ) (u : ℝ → ℝ) : Prop where
  integrable : Local u
  nonneg : ∀ s, 0 ≤ s → 0 ≤ u s
  budget : ∀ a, 0 ≤ a → (∫ s in a..a+T, u s) ≤ B

def history (l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, exp (-l * (t - s)) * u s

variable {T B t l : ℝ} {u : ℝ → ℝ}

theorem Window.budget_nonneg (w : Window T B u) (hT : 0 < T) : 0 ≤ B :=
  (intervalIntegral.integral_nonneg (show (0 : ℝ) ≤ 0 + T by linarith)
    (fun s hs => w.nonneg s hs.1)).trans (w.budget 0 le_rfl)

theorem Window.short (w : Window T B u) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a + T) : (∫ s in a..b, u s) ≤ B := by
  refine le_trans ?_ (w.budget a ha)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (w.integrable a b) (w.integrable b (a+T))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hb
    fun s hs => w.nonneg s ((ha.trans hab).trans hs.1))

/-- One bound for a possibly signed continuous kernel. On each backward
window only a nonnegative upper bound is needed. The oldest window is clipped. -/
theorem kernel_bound (hT : 0 < T) (w : Window T B u) (ht : 0 ≤ t)
    {k : ℝ → ℝ} (hk : Continuous k) {M : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ M j) (hsum : Summable M)
    (hmax : ∀ j : ℕ, ∀ r ∈ Icc (j*T) ((↑j+1)*T), k r ≤ M j) :
    (∫ s in (0 : ℝ)..t, k (t-s) * u s) ≤ B * ∑' j, M j := by
  let a (j : ℕ) := max 0 (t - j*T)
  let g (s : ℝ) := k (t-s) * u s
  have gi : Local g := fun x y => (w.integrable x y).continuousOn_mul
    (hk.comp (continuous_const.sub continuous_id)).continuousOn
  have step (j : ℕ) : (∫ s in a (j+1)..a j, g s) ≤ B * M j := by
    have h0 : 0 ≤ a (j+1) := le_max_left _ _
    have he : a (j+1) = max 0 (t - (↑j+1)*T) := by simp [a]
    have h1 : t - (↑j+1)*T ≤ a (j+1) := he.symm ▸ le_max_right _ _
    have hab : a (j+1) ≤ a j := by
      rw [he]
      exact max_le_max le_rfl (by linarith)
    have hb : a j ≤ a (j+1) + T := max_le (by linarith) (by linarith)
    calc
      _ ≤ ∫ s in a (j+1)..a j, M j * u s := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hab (gi _ _)
          ((w.integrable _ _).const_mul _) ?_
        intro s h
        have hpos := h0.trans h.1.le
        have hlt : s < t - j*T := (lt_max_iff.mp h.2).resolve_left (not_lt.mpr hpos)
        exact mul_le_mul_of_nonneg_right
          (hmax j _ ⟨by linarith, by linarith [h.1]⟩) (w.nonneg _ hpos)
      _ ≤ B * M j := by
        rw [intervalIntegral.integral_const_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (w.short h0 hab hb) (hm j)
  have partialBound (n : ℕ) :
      (∫ s in a n..t, g s) ≤ B * ∑ j ∈ Finset.range n, M j := by
    induction n with
    | zero => simp [a, max_eq_right ht]
    | succ n ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (gi (a (n+1)) (a n)) (gi (a n) t),
        Finset.sum_range_succ, mul_add, add_comm (B * _)]
      exact add_le_add (step n) ih
  obtain ⟨n, hn⟩ := exists_nat_gt (t/T)
  have an : a n = 0 := max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hT).mp hn).le)
  have h := partialBound n
  rw [an] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum _ (fun j _ => hm j)) (w.budget_nonneg hT))

theorem decay_lt_one (hl : 0 < l) (hT : 0 < T) : exp (-l * T) < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) hT)

theorem decay_on_window (hl : 0 < l) (j : ℕ) {r : ℝ} (hr : j*T ≤ r) :
    exp (-l * r) ≤ exp (-l * T) ^ j := by
  rw [← exp_nat_mul, show (j : ℝ) * (-l * T) = -l * (j*T) by ring]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (by linarith))

theorem Window.bound (w : Window T B u) (hT : 0 < T) (hl : 0 < l) (ht : 0 ≤ t) :
    history l u t ≤ B / (1 - exp (-l*T)) := by
  have h := decay_lt_one hl hT
  have hp := (exp_pos (-l*T)).le
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hp h]
  exact kernel_bound hT w ht (k := fun r => exp (-l*r)) (by fun_prop)
    (fun j => pow_nonneg hp j) (summable_geometric_of_lt_one hp h)
    (fun j _ hr => decay_on_window hl j hr.1)

/-- Scalar window theorem with the standard local-integrability hypothesis. -/
theorem window_bound (hT : 0 < T) (hl : 0 < l) (hu : LocallyIntegrable u)
    (h0 : ∀ s, 0 ≤ s → 0 ≤ u s) (hw : ∀ a, 0 ≤ a → (∫ s in a..a+T, u s) ≤ B)
    (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, exp (-l*(t-s)) * u s) ≤ B / (1 - exp (-l*T)) :=
  Window.bound ⟨local_of_locallyIntegrable hu, h0, hw⟩ hT hl ht

end Hold
