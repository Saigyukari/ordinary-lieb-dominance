module
public import OrdinaryLieb.LogChords

/-! One-site control of the covariance trial. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real LogBound

variable {t z e : ℝ}

theorem lower_zero (ht : 0 ≤ t) (hu : t ≤ 1) (hz : 0 ≤ z) (hv : z ≤ 1)
    (ha : t < 1 → z = 1) :
    0.1227+0.405*t+1.6*z/(26/5) ≤ log (t+0.7*t^2+1.6*z) := by
  rcases hu.eq_or_lt with h|h
  · subst t
    have h1 : 0.53 ≤ log 1.7 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
    have h2 : 1.19 ≤ log 3.3 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
    have he := chord (by norm_num) (by norm_num) h1 h2 hz hv
    rw [show (1-z)*1.7+z*3.3 = 1+0.7*1^2+1.6*z by ring] at he
    linarith only [he,hz]
  rw [ha h,mul_one]
  exact cold ht hu

theorem lower_full (ht : 0 ≤ t) (hu : t ≤ 1) (hz : 0 ≤ z) (hv : z ≤ 1)
    (ha : t < 1 → z = 1) :
    0.1227+0.405*t+1.6*z/(26/5)+0.225*(t*(26/5-t)) ≤
      log (t+0.7*(t^2+t*(26/5-t))+1.6*z) := by
  rcases hu.eq_or_lt with h|h
  · subst t
    have h2 : 1.82 ≤ log 6.24 := le_trans (by norm_num [low,up,P,Q]) (low_log (by norm_num))
    have he := chord (by norm_num) (by norm_num) log_464 h2 hz hv
    rw [show (1-z)*4.64+z*6.24 = 1+0.7*(1^2+1*(26/5-1))+1.6*z by ring] at he
    linarith only [he,hz,hv]
  rw [ha h,mul_one,show t+0.7*(t^2+t*(26/5-t))+1.6 = 1.6+4.64*t by ring]
  exact hot ht hu

theorem covariance_scalar (ht : 0 < t) (hu : t ≤ 1) (hz : 0 ≤ z) (hv : z ≤ 1)
    (ha : t < 1 → z = 1) (he : 0 ≤ e) (he' : e ≤ t*(26/5-t)) :
    0.225*e-0.455 + 0.405*t+1.6*z/(26/5) ≤
      log (t+0.7*(t^2+e)+1.6*z)-eulerMascheroniConstant := by
  have hp : 0 < t*(26/5-t) := mul_pos ht (by linarith)
  have hh := chord_between (by positivity) (by positivity)
    (lower_zero ht.le hu hz hv ha) (lower_full ht.le hu hz hv ha) he he' hp
  have h0 : 0 < 26-t*5 := by linarith
  have h1 : t+0.7*t^2+1.6*z+e/(t*(26/5-t))*
      (t+0.7*(t^2+t*(26/5-t))+1.6*z-(t+0.7*t^2+1.6*z)) =
      t+0.7*(t^2+e)+1.6*z := by field_simp;ring
  have h2 : e/(t*(26/5-t))*(0.1227+0.405*t+1.6*z/(26/5)+0.225*(t*(26/5-t))-
      (0.1227+0.405*t+1.6*z/(26/5))) = 0.225*e := by field_simp;ring
  rw [h1,h2] at hh
  linarith only [hh,Radial.euler_bounds.2]

end OrdinaryLieb.Cap
