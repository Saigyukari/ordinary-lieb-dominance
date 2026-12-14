module
public import OrdinaryLieb.ColorEstimate

/-! Coefficients above the transition, including the endpoint 2a=n. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy.Line
open Real Young
variable {p : Line} {a n : ℕ} {x : ℝ} {Λ : n.Partition}

theorem Analytic.raw_mid {m : ℝ} (d : Analytic p) (hn : p.N ≤ m)
    (hl : p.δ ≤ x) (hr : x ≤ 0.22) :
    p.raw m x (1/√(1-2*x)) (penalty 0.78 (1-2*x)) ≤ -1.5 := by
  have hp := d.Npos.trans_le hn
  have hy : 0 < 1-2*x := by linarith
  have hx := d.dpos.trans_le hl
  refine le_trans ?_ (d.mid_scaled hl hr hn)
  rw [raw,midBody,midFee,one_div,log_inv,log_sqrt hy.le,log_mul hp.ne' hx.ne',
    log_div (mul_pos d.Npos d.dpos).ne' hy.ne',log_mul d.Npos.ne' d.dpos.ne',
    log_div hp.ne' d.Npos.ne']
  linarith only [log_tangent hx d.dpos]

theorem Analytic.raw_high {m : ℝ} (d : Analytic p) (hn : p.N ≤ m)
    (hl : 0.22 ≤ x) (hr : x ≤ 0.5) :
    p.raw m x (2*√m) (0.035+1.25*(x-0.22)) ≤ 2*m*I x-0.08*m := by
  have hp := d.Npos.trans_le hn
  have hx : 0 < x := by linarith
  have hj := log_le_log (mul_pos hp hx) (mul_le_mul_of_nonneg_left hr hp.le)
  rw [show m*0.5 = m/2 by ring,log_div hp.ne' (by norm_num)] at hj
  have he := d.high_scaled hl hn
  unfold highBody highFee highSlope at he
  rw [log_div hp.ne' d.Npos.ne'] at he
  rw [raw,log_mul (by norm_num) (sqrt_pos_of_pos hp).ne',log_sqrt hp.le,I]
  have ht := ent_tangent hx.le (by norm_num : (0:ℝ) < 0.25)
  rw [show ent 0.25 = 0.25*log 0.25 from rfl] at ht
  linarith only [he,hj,mul_le_mul_of_nonneg_left ht hp.le]

theorem exp_mid : exp (-1.5) ≤ (1/2:ℝ)^2 := by
  rw [exp_neg,inv_eq_one_div,show (1/2:ℝ)^2 = 1/4 by norm_num]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4),show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two.2]

theorem marked_size (ha : 2*a ≤ n) (he : (a:ℝ) = n*x) :
    (↑(n-2*a):ℝ) = (1-2*x)*n := by
  rw [Nat.cast_sub ha,Nat.cast_mul,Nat.cast_ofNat,he]
  ring

theorem Colored.middle (d : Colored p Λ) (hl : p.δ ≤ x) (hr : x ≤ 0.22)
    (he : (a:ℝ) = n*x) : D (S Λ) a ≤ 1/2 := by
  have hp := d.npos
  have hy : 0 < 1-2*x := by linarith
  have hm := match_fraction (a := a) hp hy (by linarith only [he])
  have ha : 2*a ≤ n := by
    have : 2*(a:ℝ) ≤ n := by linarith [mul_pos hy hp]
    exact_mod_cast this
  apply le_of_sq_le_sq _ (by norm_num)
  refine (d.bound (q := penalty 0.78 (1-2*x)) hl he (by positivity) hm ?_).trans
    ((exp_le_exp.mpr (d.check.raw_mid d.size hl hr)).trans exp_mid)
  exact fun l h => adjust_penalty h hp (by norm_num) hy.le (marked_size ha he)

theorem Colored.high (d : Colored p Λ) (hl : 0.22 ≤ x) (hr : x ≤ 0.5)
    (he : (a:ℝ) = n*x) :
    D (S Λ) a ≤ exp (n*I x-0.04*n) := by
  have hp := d.npos
  have ha : 2*a ≤ n := by
    have : 2*(a:ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_left hr hp.le]
    exact_mod_cast this
  have hm := match_all ha (Nat.cast_pos.mp hp)
  apply le_of_sq_le_sq _ (exp_pos _).le
  refine (d.bound (q := 0.035+1.25*(x-0.22)) (by linarith [d.check.max]) he
    (by positivity) hm ?_).trans ?_
  · exact fun _ h => adjust_line h hp hl hr (marked_size ha he)
  · rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith only [d.check.raw_high d.size hl hr]

end OrdinaryLieb.Energy.Line
