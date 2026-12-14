module
public import OrdinaryLieb.LogRational
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! A two-sided rational certificate for Euler's constant. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real Filter LogBound Topology

def corr (a x : ℝ) := -1/(2*x)+1/(12*x*(x+a))

def em (a : ℝ) (n : ℕ) :=
  (harmonic (n+1):ℝ) - log (↑n+1) + corr a (↑n+1)

theorem em_step (a : ℝ) (n : ℕ) :
    em a (n+1) - em a n = 1 / ((n:ℝ)+2) + corr a (n+2) - corr a (n+1) -
      log (((n:ℝ)+2)/(n+1)) := by
  unfold em
  rw [harmonic_succ (n+1), log_div (by positivity) (by positivity)]
  push_cast
  rw [show (n:ℝ)+1+1=n+2 by ring]
  ring

theorem em_tendsto (a : ℝ) : Tendsto (em a) atTop (𝓝 eulerMascheroniConstant) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => corr a (↑n+1)) atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (-1:ℝ)) |>.div_atTop
      (h.const_mul_atTop (by norm_num : (0:ℝ)<2))
    have h2 := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      ((h.const_mul_atTop (by norm_num : (0:ℝ)<12)).atTop_mul_atTop₀
        (tendsto_atTop_add_const_right _ a h))
    simpa only [add_zero, corr] using h1.add h2
  have hl := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  unfold em
  simpa [Function.comp_def] using hl.add hc

theorem em_upper : Antitone (em 0) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sub_nonpos.mp
  rw [em_step]
  apply sub_nonpos.mpr
  apply le_trans _ (low_log (by positivity))
  generalize hn : (↑n:ℝ) = x
  have hx : 0 ≤ x := hn ▸ Nat.cast_nonneg n
  unfold corr low up Q P
  rw [inv_div]
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem em_lower : Monotone (em 1) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  rw [em_step]
  apply sub_nonneg.mpr
  apply le_trans (log_up (by positivity))
  generalize hn : (↑n:ℝ) = x
  have hx : 0 ≤ x := hn ▸ Nat.cast_nonneg n
  unfold corr up Q P
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem euler_bounds :
    0.57719 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.57722 := by
  have hh : harmonic 16 = 2436559 / 720720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hl : (harmonic 16:ℝ) = 2436559 / 720720 := by rw [hh]; norm_num
  have he : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
  have l := em_lower.ge_of_tendsto (em_tendsto 1) 15
  have u := em_upper.le_of_tendsto (em_tendsto 0) 15
  norm_num [em, corr, hl, he] at l u
  constructor
  · linarith [log_two_lt_d9]
  · linarith [log_two_gt_d9]

end OrdinaryLieb.Radial
