module
public import OrdinaryLieb.EntropyReduction

/-! Two global tangent inequalities for y log y, both reduced to a fourth power times a positive polynomial. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

theorem log_remainder_low (hx : 0 < x) :
    3*(x-1)^2 / (2*(2*x+1)) ≤ x-1-log x := by
  have he : x-1-LogBound.up x - 3*(x-1)^2 / (2*(2*x+1)) =
      7*(x-1)^4*(9*x^2+28*x+8)/(30*(2*x+1)*LogBound.Q x) := by
    have hh := LogBound.Q_pos hx
    unfold LogBound.up
    field_simp
    unfold LogBound.P LogBound.Q
    ring
  have hh := LogBound.Q_pos hx
  exact le_trans (sub_nonneg.mp (le_trans (by positivity) he.ge)) (by linarith [LogBound.log_up hx])

theorem log_remainder_high (hx : 0 < x) :
    x*log x - (x-1) ≤ (x-1)^2 * (2+1/x) / 6 := by
  have he : x-1+(x-1)^2*(2+1/x)/6 - x*LogBound.up x =
      (x-1)^4*(44*x^3+176*x^2+90*x+5)/(30*x*LogBound.Q x) := by
    have hh := LogBound.Q_pos hx
    unfold LogBound.up
    field_simp
    unfold LogBound.P LogBound.Q
    ring
  have hh := LogBound.Q_pos hx
  have ht : 0 ≤ x-1+(x-1)^2*(2+1/x)/6 - x*LogBound.up x := le_trans (by positivity) he.ge
  linarith only [ht,mul_le_mul_of_nonneg_left (LogBound.log_up hx) hx.le]

theorem ent_lower (hx : 0 < x) (hy : 0 < y) :
    y * log x + (y-x) + 3/(2*(2*x+y))*(y-x)^2 ≤ ent y := by
  have he := mul_le_mul_of_nonneg_left (log_remainder_low (div_pos hx hy)) hy.le
  have ha : y * (3*(x/y-1)^2 / (2*(2*(x/y)+1))) = 3/(2*(2*x+y))*(y-x)^2 := by
    field_simp
    ring
  rw [ha,log_div hx.ne' hy.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hy.ne'] at he
  unfold ent;linarith only [he]

theorem ent_upper (hx : 0 < x) (hy : 0 < y) :
    ent y ≤ y * log x + (y-x) + ((2/x+1/y)/6)*(y-x)^2 := by
  have he := mul_le_mul_of_nonneg_left (log_remainder_high (div_pos hy hx)) hx.le
  have ha : x * ((y/x-1)^2*(2+1/(y/x))/6) = ((2/x+1/y)/6)*(y-x)^2 := by
    field_simp
  rw [ha,log_div hy.ne' hx.ne',mul_sub,← mul_assoc,mul_div_cancel₀ _ hx.ne',
    mul_sub x,mul_div_cancel₀ _ hx.ne'] at he
  unfold ent;linarith only [he]


theorem ent_lo {p a k : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : y ≤ p)
    (ha : a ≤ LogBound.low x) (hk : k ≤ 3/(2*(2*x+p))) :
    y*a + (y-x) + k*(y-x)^2 ≤ ent y := by
  have h₁ := mul_le_mul_of_nonneg_left (ha.trans (LogBound.low_log hx)) hy.le
  have h₂ := mul_le_mul_of_nonneg_right (hk.trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0 < 2*(2*x+y)) (by linarith))) (sq_nonneg (y-x))
  exact (add_le_add (add_le_add_left h₁ _) h₂).trans (ent_lower hx hy)

theorem ent_hi {p a k : ℝ} (hx : 0 < x) (hp : 0 < p) (hy : p ≤ y)
    (ha : LogBound.up x ≤ a) (hk : (2/x+1/p)/6 ≤ k) :
    ent y ≤ y*a + (y-x) + k*(y-x)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left ((LogBound.log_up hx).trans ha) (hp.le.trans hy)
  have h₂ := mul_le_mul_of_nonneg_right
    ((show (2/x+1/y)/6 ≤ (2/x+1/p)/6 by linarith [one_div_le_one_div_of_le hp hy]).trans hk)
    (sq_nonneg (y-x))
  exact (ent_upper hx (hp.trans_le hy)).trans (add_le_add (add_le_add_left h₁ _) h₂)

end OrdinaryLieb.Spectral
