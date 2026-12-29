import Numbers
noncomputable section
namespace Resistive
open Set
variable {c R : ℝ}

/-- Physical interpretation of the signed slacks. -/
theorem highBound {k : ℕ} {p : Pair}
    (h : ∀ f ∈ highGaps p k, 0 < f.value c R) :
    max 0.0101 (0.0045-p.offset c R) +
      (p.level + p.B false - 0.277*k)/c < 0.029396 := by
  have saved : Form.value c R ⟨0,100000*277000*k,0⟩ = 0.277*k/c := by
    simp [Form.value]; ring
  simp only [highGaps,List.forall_mem_cons,Form.diff,Form.plus,Form.volts,saved,Pair.w_eq,
    Pair.err_eq] at h
  rw [sub_div]
  rcases le_total 0.0101 (0.0045-p.offset c R) with w|w
  · rw [max_eq_right w]; norm_num at h; linarith
  · rw [max_eq_left w]; norm_num at h; linarith

theorem lowBound {p : Pair} (h : ∀ f ∈ lowGaps p, 0 < f.value c R) :
    0.055 < 0.0751 + p.offset c R ∧ 0.0751 + p.offset c R < 0.100 ∧
    -0.1099 + (p.level + p.B false)/c < -0.074212 := by
  norm_num [lowGaps,Pair.w_eq,Pair.err_eq] at h
  constructor
  · linarith
  constructor <;> linarith

theorem restoreBound (hc : 70 ≤ c) (hr : R ∈ Ioc (0 : ℝ) 0.020)
    {t : ℝ} (ht : 40 ≤ t) :
    let v := 0.295 * Real.exp (-0.16*t)
    let a := (restore.level + restore.B false)/c
    let b := restore.offset c R + (restore.level + restore.B true)/c
    max a b < 0.005 ∧
    0.0015 + max (v+a) ((1+18*R)*v+b) < 0.004175 := by
  have h := (twoTap hc hr 0 1 (by decide) true (by decide) restore recoveryGaps
    (by simp [checks])).2.2.2.2.2
  have rem : Form.value c R ⟨(Form.nv 490160).a,0,7000*490160*18/50⟩ =
      (1+18*R)*0.000490160 := by
    norm_num [Form.value,Form.nv]; ring
  simp only [recoveryGaps,List.forall_mem_cons,Form.diff,Form.plus,Form.volts,
    Pair.w_eq,Pair.err_eq,rem] at h
  norm_num at h
  have m := mul_lt_mul_of_pos_left (decay ht)
    (show 0 < 1+18*R by linarith [hr.1])
  dsimp only
  rw [max_lt_iff,add_max,max_lt_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [decay ht]
end Resistive
