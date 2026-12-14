module
public import OrdinaryLieb.OptimumLower

/-! Chord estimates for the large-energy covariance. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real LogBound

variable {t u x y A B : ℝ}

theorem chord (hx : 0 < x) (hy : 0 < y) (ha : A ≤ log x) (hb : B ≤ log y)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*A+t*B ≤ log ((1-t)*x+t*y) := by
  let m := (1-t)*x+t*y
  have h1 : 0 ≤ 1-t := by linarith
  have hm : 0 < m := by
    rcases ht.eq_or_lt with h|h
    · simp [m,← h,hx]
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hl (z : ℝ) (hz : 0 < z) : log z ≤ log m + z/m-1 := by
    have he := log_le_sub_one_of_pos (div_pos hz hm)
    rw [log_div hz.ne' hm.ne'] at he
    linarith only [he]
  have he : (1-t)*(x/m)+t*(y/m) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_self hm.ne'
  change _ ≤ log m
  linarith only [he,mul_le_mul_of_nonneg_left (ha.trans (hl x hx)) h1,
    mul_le_mul_of_nonneg_left (hb.trans (hl y hy)) ht]

theorem chord_between (hx : 0 < x) (hy : 0 < y) (ha : A ≤ log x) (hb : B ≤ log y)
    (ht : 0 ≤ t) (hu : t ≤ u) (hp : 0 < u) :
    A+t/u*(B-A) ≤ log (x+t/u*(y-x)) := by
  convert chord hx hy ha hb (div_nonneg ht hp.le) ((div_le_one hp).mpr hu) using 1 <;>
    ring_nf

theorem log_464 : 1.534 ≤ log 4.64 :=
  le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))

theorem spectral_chord (ht : 0 ≤ t) (hu : t ≤ 26/5) :
    0.295*t ≤ log (1+0.7*t) := by
  have h := chord_between zero_lt_one (by norm_num) (log_one.ge) log_464 ht hu (by norm_num)
  convert h using 1 <;> ring_nf

theorem cold (ht : 0 ≤ t) (hu : t ≤ 1) :
    0.1227+0.405*t+1.6/(26/5) ≤ log (t+0.7*t^2+1.6) := by
  have ha : 0.47 ≤ log 1.6 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
  have hb : 0.95 ≤ log 2.6 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
  have he := chord (by norm_num) (by norm_num) ha hb ht hu
  refine le_trans ?_ (he.trans (log_le_log ?_ ?_)) <;> nlinarith [sq_nonneg t]

theorem hot (ht : 0 ≤ t) (hu : t ≤ 1) :
    0.1227+0.405*t+1.6/(26/5)+0.225*(t*(26/5-t)) ≤ log (1.6+4.64*t) := by
  have ha : 0.47 ≤ log 1.6 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
  have hb : 1.36 ≤ log 3.92 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
  have hc : 1.82 ≤ log 6.24 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
  rcases le_total t (1/2) with h|h
  · have he := chord (by norm_num) (by norm_num) ha hb
      (show 0 ≤ 2*t by linarith) (by linarith)
    rw [show (1-2*t)*1.6+2*t*3.92 = 1.6+4.64*t by ring] at he
    linarith only [he,ht,sq_nonneg t]
  have he := chord (by norm_num) (by norm_num) hb hc
    (show 0 ≤ 2*t-1 by linarith) (by linarith)
  rw [show (1-(2*t-1))*3.92+(2*t-1)*6.24 = 1.6+4.64*t by ring] at he
  linarith only [he,hu,sq_nonneg (1-t)]

end OrdinaryLieb.Cap
