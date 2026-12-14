module
public import OrdinaryLieb.LogRational
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Logarithmic factorial estimates. For the upper bound, the monotone
Stirling sequence need only be evaluated at five. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real Stirling
variable {n : ℕ}

def stir (n : ℕ) :=
  log (n.factorial:ℝ)-((n:ℝ)*log (n:ℝ)-n+log (n:ℝ)/2)

theorem stir_eq (hn : 0 < n) :
    stir n = log (stirlingSeq n)+log 2/2 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [stir,log_stirlingSeq_formula,log_mul (by norm_num) hp.ne',
    log_div hp.ne' (exp_pos _).ne',log_exp]
  ring

theorem stir_five : stir 5 ≤ 0.94 := by
  norm_num [stir,Nat.factorial]
  have h₁ : log 120 = log 1.875 + 6*log 2 := by
    rw [show (120:ℝ) = 1.875*2^6 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  have h₂ : log 5 = log 1.25 + 2*log 2 := by
    rw [show (5:ℝ) = 1.25*2^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  have h₃ := LogBound.log_up (show 0 < (1.875:ℝ) by norm_num)
  have h₄ := LogBound.low_log (show 0 < (1.25:ℝ) by norm_num)
  have h₅ := LogBound.low_log (show 0 < (2:ℝ) by norm_num)
  norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q] at h₃ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem stirling_up (hn : 5 ≤ n) :
    log (n.factorial:ℝ) ≤ (n:ℝ)*log (n:ℝ)-n+log (n:ℝ)/2+0.94 := by
  have he : stir n ≤ stir 5 := by
    rw [stir_eq (by omega),stir_eq (by decide)]
    apply add_le_add_left
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact log_stirlingSeq'_antitone (show 4 ≤ m by omega)
  have hh := he.trans stir_five
  unfold stir at hh
  linarith only [hh]

theorem log_two : 0.6931 ≤ log 2 ∧ log 2 ≤ 0.6932 := by
  refine ⟨le_trans ?_ (LogBound.low_log (by norm_num)),
    (LogBound.log_up (by norm_num)).trans ?_⟩ <;>
    norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q]

theorem stirling_low (hn : 0 < n) :
    (n:ℝ)*log (n:ℝ)-n+log (n:ℝ)/2+0.918 ≤ log (n.factorial:ℝ) := by
  have he : 1.836 ≤ log (2*π) := by
    have hl : 0 < (1.57:ℝ) := by norm_num
    have hh := LogBound.low_log hl
    norm_num [LogBound.low,LogBound.up,LogBound.P,LogBound.Q] at hh
    rw [log_mul (by norm_num) pi_pos.ne']
    have hp := log_le_log (by norm_num : (0:ℝ) < 2*1.57)
      (show 2*1.57 ≤ π by linarith [pi_gt_d2])
    rw [log_mul (by norm_num) hl.ne'] at hp
    linarith only [hh,hp,log_two.1]
  linarith only [le_log_factorial_stirling hn.ne',he]

end OrdinaryLieb.Energy
