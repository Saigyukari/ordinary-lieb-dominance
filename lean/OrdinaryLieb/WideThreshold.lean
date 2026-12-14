module
public import OrdinaryLieb.ReferenceRate

/-! Two endpoint comparisons cover every lower index in the wide range. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

theorem hRate_at : 0.0103 ≤ hRate 0.96 := by
  have h₁ : 1.21488 ≤ log 3.37 := le_trans (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q])
    (LogBound.low_log (by norm_num))
  have h₂ : log 2.41 ≤ 0.87963 :=
    (LogBound.log_up (by norm_num)).trans (by norm_num [LogBound.up,LogBound.P,LogBound.Q])
  have h₃ : log 0.64 ≤ -0.44628 :=
    (LogBound.log_up (by norm_num)).trans (by norm_num [LogBound.up,LogBound.P,LogBound.Q])
  have h₄ : 0.03922 ≤ log 1.04 := le_trans (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q])
    (LogBound.low_log (by norm_num))
  have h₅ : -0.99426 ≤ log 0.37 := le_trans (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q])
    (LogBound.low_log (by norm_num))
  have h₆ : log 1.33 ≤ 0.28518 :=
    (LogBound.log_up (by norm_num)).trans (by norm_num [LogBound.up,LogBound.P,LogBound.Q])
  have h₇ : 0.69314 ≤ log 2 := le_trans (by norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q])
    (LogBound.low_log (by norm_num))
  have h₈ : log 2 ≤ 0.69315 :=
    (LogBound.log_up (by norm_num)).trans (by norm_num [LogBound.up,LogBound.P,LogBound.Q])
  rw [show (0.64:ℝ)=0.04*2^4 by norm_num,log_mul (by norm_num) (by norm_num),log_pow] at h₃
  norm_num [hRate,ent] at *
  linarith

theorem hRate_tail (hx : 0.9 ≤ x) (hy : x ≤ 0.96) : 0.0103 ≤ hRate x := by
  rcases hy.eq_or_lt with rfl|h
  · exact hRate_at
  have hd y (he : y ∈ Set.Icc x 0.96) := h_deriv
    (show 0 ≤ y by linarith [he.1]) (by linarith [he.2])
  obtain ⟨y,he,hy⟩ := exists_hasDerivAt_eq_slope hRate (fun t => log (hRatio t)) h
    (fun y he => (hd y he).continuousAt.continuousWithinAt)
    (fun y he => hd y (Set.Ioo_subset_Icc_self he))
  have hr : hRatio y ≤ 1 := (h_decr (by norm_num : (0:ℝ) ≤ 0.9)
    (hx.trans he.1.le) (by linarith [he.2])).trans (by norm_num [hRatio])
  have ht := log_nonpos (h_pos (by linarith [he.1]) (by linarith [he.2])).le hr
  rw [hy,div_nonpos_iff] at ht
  rcases ht with ha|ha <;> linarith [ha.1,ha.2,hRate_at]

theorem threshold_rate (hb : 68 ≤ b) : Easy b (wideRef b) (1/2) (threshold b) := by
  have hp : (68:ℝ) ≤ b := by exact_mod_cast hb
  have ht : (0:ℝ) < b := by linarith
  have h₁ : 0.9 ≤ (threshold b:ℝ)/b := by
    rw [le_div_iff₀ ht]
    have hx : 9*b ≤ 10*threshold b := by unfold threshold;omega
    linarith only [show (9:ℝ)*b ≤ 10*threshold b by exact_mod_cast hx]
  have h₂ : (threshold b:ℝ)/b ≤ 0.96 := by
    rw [div_le_iff₀ ht]
    have hx : 25*threshold b ≤ 24*b := by unfold threshold;omega
    linarith only [show (25:ℝ)*threshold b ≤ 24*b by exact_mod_cast hx]
  have hq : threshold b < b := by unfold threshold;omega
  have hh := (mul_le_mul_of_nonneg_left (hRate_tail h₁ h₂) ht.le).trans (reference_rate hb hq)
  have he : (2:ℝ) ≤ R b (wideRef b) (threshold b) := by
    rw [← log_le_log_iff (by norm_num) (R_pos (by omega) (ref_nonneg hb) hq.le)]
    linarith only [hh,hp,Energy.log_two.2]
  unfold Easy;linarith only [he]

theorem initial_rate (hb : 68 ≤ b) : Easy b (wideRef b) (1/2) 1 := by
  have hp : (68:ℝ) ≤ b := by exact_mod_cast hb
  rw [Easy,R_succ,R_zero,ratio,wideRef]
  push_cast
  have he : 0 < (2:ℝ)*b-2 := by linarith
  have hf : 0 < (0.37:ℝ)*b-2+1 := by linarith
  simp only [sub_zero,add_zero]
  have hx : 0 < (b:ℝ)-1 := by linarith
  field_simp
  nlinarith

end OrdinaryLieb.Spectral
