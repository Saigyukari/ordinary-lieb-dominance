module
public import OrdinaryLieb.FallingLog

/-! Two complementary affine estimates suffice even at the last
possible cycle count. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real
variable {N l : ℕ} {D n d y : ℝ}

def penalty (d y : ℝ) := d-y+ent y-y*log d

theorem adjust_small (h : l ≤ N) (hd : 0 < D) (hN : D ≤ N) :
    adjust N l D ≤ 1 := by
  have hp := hd.trans_le hN
  have he := ent_tangent (by positivity : 0 ≤ (N:ℝ)+l) hp
  have hi := mul_le_mul_of_nonneg_left (log_le_log hd hN) (Nat.cast_nonneg (α := ℝ) l)
  rw [← log_le_log_iff (adjust_pos h hd) one_pos,log_one]
  linarith only [he,hi,adjust_log h hd]

theorem adjust_penalty (h : l ≤ N) (hn : 0 < n) (hd : 0 < d) (hy : 0 ≤ y)
    (he : (N:ℝ) = y*n) :
    log (adjust N l (d*n)) ≤ n*penalty d y := by
  have hp := mul_pos hd hn
  have ht := ent_tangent (by positivity : 0 ≤ (N:ℝ)+l) hp
  have hi := adjust_log h hp
  rw [he,ent_mul hy hn,log_mul hd.ne' hn.ne'] at hi
  rw [he,ent_mul hd.le hn,log_mul hd.ne' hn.ne'] at ht
  unfold penalty ent at *
  linarith only [hi,ht]

theorem adjust_quarter (h : l ≤ N) (hd : 0 < D) :
    log (adjust N l D) ≤ D/4 := by
  refine (adjust_log h hd).trans ?_
  rcases eq_zero_or_pos l with rfl|hl
  · simp; positivity
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hh := ent_secant hl' (Nat.cast_le.mpr h)
  have ht := log_tangent hd (show 0 < 4*(l:ℝ) by positivity)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at ht
  linarith only [ht,hh]

theorem ent_chord {x a b : ℝ} (ha : 0 < a) (hl : a ≤ x) (hr : x ≤ b) :
    (b-a)*ent x ≤ (b-x)*ent a+(x-a)*ent b := by
  have hx := ha.trans_le hl
  have h₁ := mul_le_mul_of_nonneg_left (ent_tangent ha.le hx) (sub_nonneg.mpr hr)
  have h₂ := mul_le_mul_of_nonneg_left (ent_tangent (hx.le.trans hr) hx) (sub_nonneg.mpr hl)
  linarith only [h₁,h₂]

theorem penalty_chord {x a b : ℝ} (ha : 0 < a) (hl : a ≤ x) (hr : x ≤ b) (d : ℝ) :
    (b-a)*penalty d x ≤ (b-x)*penalty d a+(x-a)*penalty d b := by
  unfold penalty
  linarith only [ent_chord ha hl hr]

theorem penalty_ratio (hd : 0 < d) (hy : 0 < y) :
    penalty d y = d-y+y*log (y/d) := by
  rw [penalty,ent,log_div hy.ne' hd.ne']
  ring

theorem penalty_endpoints : penalty 0.78 0.56 ≤ 0.035 ∧ penalty 0.78 0.30 ≤ 0.1975 := by
  constructor
  · rw [penalty_ratio (by norm_num) (by norm_num)]
    refine le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (LogBound.log_up (by norm_num)) (by norm_num))) ?_
    norm_num [LogBound.up,LogBound.P,LogBound.Q]
  · rw [penalty_ratio (by norm_num) (by norm_num)]
    refine le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (LogBound.log_up (by norm_num)) (by norm_num))) ?_
    norm_num [LogBound.up,LogBound.P,LogBound.Q]

theorem adjust_line {x : ℝ} (h : l ≤ N) (hn : 0 < n) (hl : 0.22 ≤ x) (hr : x ≤ 0.5)
    (he : (N:ℝ) = (1-2*x)*n) :
    log (adjust N l (0.78*n)) ≤ n*(0.035+1.25*(x-0.22)) := by
  rcases le_total x 0.35 with hx | hx
  · refine (adjust_penalty h hn (by norm_num) (by linarith) he).trans
      (mul_le_mul_of_nonneg_left ?_ hn.le)
    have h₁ : 0.30 ≤ 1-2*x := by linarith
    have h₂ : 1-2*x ≤ 0.56 := by linarith
    linarith only [penalty_chord (by norm_num) h₁ h₂ 0.78,
      mul_le_mul_of_nonneg_left penalty_endpoints.1 (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left penalty_endpoints.2 (sub_nonneg.mpr h₂)]
  have hi := adjust_quarter h (by positivity : 0 < 0.78*n)
  linarith only [hi,mul_le_mul_of_nonneg_left hx hn.le,hn]

end OrdinaryLieb.Energy
