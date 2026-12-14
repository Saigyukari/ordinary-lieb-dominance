module
public import OrdinaryLieb.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The increment of the log moment is a positive Stieltjes transform. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real MeasureTheory Set Filter Topology

theorem parts {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hc : ContinuousAt f 0)
    (ht : Tendsto (fun x => f x * exp (-x)) atTop (𝓝 0)) :
    (∫ x, f x ∂ν) = f 0 + ∫ x, g x ∂ν := by
  have hd' : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => f x * exp (-x))
      (exp (-x)*g x - exp (-x)*f x) x := by
    intro x hx
    convert (hd x hx).mul ((hasDerivAt_id' x).neg.exp) using 1
    simp [Pi.neg_apply]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f' := fun x => exp (-x)*g x - exp (-x)*f x)
    (hc.mul (by fun_prop : ContinuousAt (fun x : ℝ => exp (-x)) 0)).continuousWithinAt hd'
    ((ν_integrable.mp hg).sub (ν_integrable.mp hf)) ht
  rw [integral_sub (ν_integrable.mp hg) (ν_integrable.mp hf)] at h
  rw [ν_int,ν_int]
  norm_num at h
  linarith

def L (k : ℕ) (t : ℝ) := (∫ x, x^k * log (t+x) ∂ν) / (k.factorial:ℝ)

def D (k : ℕ) (t : ℝ) := (∫ x, x^(k+1) / (t+x) ∂ν) / ((k+1).factorial:ℝ)

def A (t : ℝ) := ∫ x, 1/(t+x) ∂ν

theorem pow_div_ok (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => x^(k+1) / (t+x)) ν := by
  refine (pow_ok k).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [pos_ae] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),pow_succ]
  gcongr
  linarith

theorem recip_ok {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun x => 1/(t+x)^k) ν := by
  refine (integrable_const (1/t^k : ℝ)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [pos_ae] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  gcongr
  linarith

theorem A_ok {t : ℝ} (ht : 0 < t) : Integrable (fun x => 1/(t+x)) ν := by
  simpa only [pow_one] using recip_ok ht 1

theorem pow_log_end (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun x => x^k * log (t+x) * exp (-x)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul t).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+1))
  simp only [mul_zero,add_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have : 0 < x := by linarith
    have := log_nonneg (show 1 ≤ t+x by linarith)
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [pow_succ, show t * (x ^ k * exp (-x)) + x ^ k * x * exp (-x) =
      x^k*(t+x)*exp (-x) by ring]
    gcongr
    linarith [log_le_sub_one_of_pos (show 0<t+x by positivity)]

theorem L_zero {t : ℝ} (ht : 0 < t) : L 0 t = log t + A t := by
  have h := parts (pow_log_ok 0 ht.le) (A_ok ht)
    (by
      intro x hx
      simp only [pow_zero,one_mul]
      exact ((hasDerivAt_id' x).const_add t).log (by positivity))
    (by simp only [pow_zero,one_mul]; exact (continuousAt_const.add continuousAt_id).log (by simpa using ht.ne'))
    (pow_log_end 0 ht.le)
  simpa [L,A] using h

theorem L_origin : L 0 0 = -eulerMascheroniConstant := by simpa [L] using log_int

theorem D_zero {t : ℝ} (ht : 0 < t) : D 0 t = 1-t*A t := by
  have h : (∫ x, x/(t+x) ∂ν) = ∫ x, 1-t*(1/(t+x)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [pos_ae] with x hx
    field_simp
    ring
  rw [integral_sub (integrable_const _) ((A_ok ht).const_mul t), integral_const_mul] at h
  simpa [D,A] using h

theorem D_origin : D 0 0 = 1 := by
  have h : (∫ x, x/x ∂ν) = ∫ _ : ℝ, (1:ℝ) ∂ν := by
    apply integral_congr_ae
    filter_upwards [pos_ae] with x hx
    exact div_self hx.ne'
  simpa [D] using h

theorem L_step (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : L (k+1) t - L k t = D k t := by
  have hi := (pow_log_ok k ht).const_mul ((k:ℝ)+1)
  have hj := pow_div_ok k ht
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => x^(k+1) * log (t+x))
      (((k:ℝ)+1) * (x^k * log (t+x)) + x^(k+1)/(t+x)) x := by
    intro x hx
    have hd := ((hasDerivAt_id' x).fun_pow (k+1)).mul
      (((hasDerivAt_id' x).const_add t).log (by positivity))
    convert hd using 1
    simp
    ring
  have hc : ContinuousAt (fun x : ℝ => x^(k+1) * log (t+x)) 0 := by
    rcases ht.eq_or_lt with he|he
    · subst t
      simp only [zero_add,pow_succ,mul_assoc]
      exact (continuousAt_id.pow _).mul continuous_mul_log.continuousAt
    · exact (continuousAt_id.pow _).mul ((continuousAt_const.add continuousAt_id).log (by simpa using he.ne'))
  have h := parts (pow_log_ok (k+1) ht) (hi.add hj) hd hc (pow_log_end (k+1) ht)
  simp only [Pi.add_apply,zero_pow (Nat.succ_ne_zero _),zero_mul,zero_add] at h
  rw [integral_add hi hj, integral_const_mul] at h
  unfold L D
  rw [h, Nat.factorial_succ]
  push_cast
  have : 0 < (k.factorial:ℝ) := by positivity
  field_simp
  ring

end OrdinaryLieb.Radial
