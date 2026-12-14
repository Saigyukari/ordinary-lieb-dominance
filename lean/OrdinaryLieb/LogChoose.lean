module
public import OrdinaryLieb.ColorCells

/-! A binomial coefficient at the center, and its ratios on the way out. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open Energy Real Finset
variable {h w : ℕ}

theorem central (hh : 5 ≤ h) : log ((h+h).choose h : ℝ) ≤
    ((h:ℝ)+h)*log 2 - log h/2 - 0.549 := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := Nat.choose_mul_factorial_mul_factorial (show h ≤ h+h by omega)
  rw [Nat.add_sub_cancel_left] at he
  have ha : ((h+h).choose h:ℝ)*h.factorial*h.factorial = (h+h).factorial := by
    exact_mod_cast he
  have hf : 0 < (h.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc : 0 < ((h+h).choose h:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ht := stirling_up (show 5 ≤ h+h by omega)
  rw [← ha,log_mul (by positivity) hf.ne',log_mul hc.ne' hf.ne',Nat.cast_add,← two_mul (h:ℝ),
    log_mul (by norm_num) hp.ne'] at ht
  linarith only [ht,stirling_low (show 0 < h by omega),log_two.2]

theorem binomial (hh : 5 ≤ h) (hw : h ≤ w) : log ((h+w).choose h : ℝ) ≤
    ((h:ℝ)+w)*log 2 - log h/2 - 0.549 := by
  induction hw with
  | refl => exact central hh
  | @step k hk ih =>
    have he := Nat.choose_mul_succ_eq (h+k) h
    rw [show h+k+1-h = k+1 by omega] at he
    have hr : (h+k+1).choose h ≤ 2*(h+k).choose h := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
      rw [← he]
      nlinarith [Nat.mul_le_mul_left ((h+k).choose h) hk]
    have hc : 0 < ((h+k).choose h:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ht := log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (show h ≤ h+k+1 by omega)))
      (show ((h+k+1).choose h:ℝ) ≤ 2*↑((h+k).choose h) by exact_mod_cast hr)
    rw [log_mul (by norm_num) hc.ne'] at ht
    rw [Nat.cast_succ,show h+k.succ = h+k+1 by rfl]
    linarith only [ht,ih]

end OrdinaryLieb.Colors
