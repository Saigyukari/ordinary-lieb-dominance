module
public import OrdinaryLieb.TailTests

/-! Interpolation between the two endpoints and a single tangent
on the rest of the interval. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy.Line
open Real
variable {p : Line} {x n : ℝ}

theorem log_chord {a b : ℝ} (ha : 0 < a) (hl : a ≤ x) (hr : x ≤ b) :
    (b-x)*log a+(x-a)*log b ≤ (b-a)*log x := by
  have hx := ha.trans_le hl
  have h₁ := mul_le_mul_of_nonneg_left (log_tangent ha hx) (sub_nonneg.mpr hr)
  have h₂ := mul_le_mul_of_nonneg_left (log_tangent (hx.trans_le hr) hx) (sub_nonneg.mpr hl)
  simp only [div_eq_mul_inv] at h₁ h₂
  linarith only [h₁,h₂]

theorem Basic.body_chord (d : Basic p) (hl : p.δ ≤ x) (hr : x ≤ 0.22) :
    (0.22-p.δ)*p.midBody x ≤ (0.22-x)*p.midBody p.δ+(x-p.δ)*p.midBody 0.22 := by
  have hi := penalty_chord (by norm_num : 0 < (1:ℝ)-2*0.22)
    (by linarith : 1-2*0.22 ≤ 1-2*x) (by linarith : 1-2*x ≤ 1-2*p.δ) 0.78
  unfold midBody
  linarith only [hi,ent_chord d.dpos hl hr]

theorem Basic.fee_chord (d : Basic p) (hl : p.δ ≤ x) (hr : x ≤ 0.22) :
    (0.22-p.δ)*p.midFee x ≤ (0.22-x)*p.midFee p.δ+(x-p.δ)*p.midFee 0.22 := by
  have hi := log_chord (by norm_num : 0 < (1:ℝ)-2*0.22)
    (by linarith : 1-2*0.22 ≤ 1-2*x) (by linarith : 1-2*x ≤ 1-2*p.δ)
  have hp := (mul_pos d.Npos d.dpos).ne'
  unfold midFee
  rw [log_div hp (by linarith),log_div hp (by linarith),log_div hp (by norm_num)]
  simp only [div_eq_mul_inv]
  linarith only [hi]

theorem Analytic.middle (d : Analytic p) (hl : p.δ ≤ x) (hr : x ≤ 0.22) :
    p.mid x ≤ -1.5 := by
  apply le_of_mul_le_mul_left _ (by linarith [d.max] : 0 < 0.22-p.δ)
  have he := mul_le_mul_of_nonneg_left (d.body_chord hl hr) d.Npos.le
  have ht := d.fee_chord hl hr
  have h₁ := mul_le_mul_of_nonneg_left d.left (sub_nonneg.mpr hr)
  have h₂ := mul_le_mul_of_nonneg_left d.right (sub_nonneg.mpr hl)
  unfold mid at h₁ h₂ ⊢
  linarith only [he,ht,h₁,h₂]

theorem Analytic.upper (d : Analytic p) (hl : 0.22 ≤ x) :
    p.highBody x+p.highFee/p.N ≤ -0.08 := by
  have he := d.high
  unfold highBody at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left d.slope (sub_nonneg.mpr hl)]

theorem Analytic.mid_scaled (d : Analytic p) (hl : p.δ ≤ x) (hr : x ≤ 0.22)
    (hn : p.N ≤ n) :
    n*p.midBody x+(p.midFee x+0.5*log (n/p.N)) ≤ -1.5 := by
  have hn' := d.Npos.trans_le hn
  have ht := d.middle hl hr
  unfold mid at ht
  have h₁ := fee_scale d.Npos hn (by norm_num) (d.mid_fee_lower hl hr)
  refine le_trans (add_le_add le_rfl h₁) ?_
  rw [← mul_add]
  have hh : p.midBody x+p.midFee x/p.N ≤ -1.5/p.N := by
    have := d.Npos
    field_simp
    linarith only [ht]
  refine (mul_le_mul_of_nonneg_left hh hn'.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ d.Npos]
  linarith only [hn]

theorem Analytic.high_scaled (d : Analytic p) (hl : 0.22 ≤ x) (hn : p.N ≤ n) :
    n*p.highBody x+(p.highFee+log (n/p.N)) ≤ -0.08*n := by
  have he := fee_scale d.Npos hn (by norm_num) d.high_fee_lower
  rw [one_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left (d.upper hl) (d.Npos.trans_le hn).le]

end OrdinaryLieb.Energy.Line
