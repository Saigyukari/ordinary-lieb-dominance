module
public import OrdinaryLieb.TrialWeights

/-! Normalized scaled return coefficients, trial coefficients and their
relative errors. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
open Finset Young Exchange
variable {n m h w : ℕ} {z : ℝ} {Λ : n.Partition}

def actual (Λ : n.Partition) (m : ℕ) :=
  (n.descFactorial m:ℝ)*R Λ m/(n:ℝ)^m

theorem actual_zero (Λ : n.Partition) : actual Λ 0 = 1 := by
  simp [actual,R_small Λ (Nat.zero_le n) (by decide : 0 ≤ 1)]

theorem actual_step (Λ : n.Partition) (hm : m < n) :
    actual Λ (m+1) = actual Λ m * (H Λ m / n) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hm)
  have ht := R_pos Λ hm.le
  rw [actual,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hm.le,pow_succ,actual,H,x,
    add_sub_cancel]
  field_simp

theorem actual_pos (Λ : n.Partition) (hm : m ≤ n) : 0 < actual Λ m := by
  induction m with
  | zero => rw [actual_zero]; norm_num
  | succ m ih =>
    rw [actual_step Λ hm]
    exact mul_pos (ih (prev hm)) (div_pos (H_pos Λ hm) (Nat.cast_pos.mpr (by omega)))

namespace Profile
variable {p : Profile}

def trial (p : Profile) (h n m : ℕ) := ∏ i ∈ range m, p.ratio h n i
def relative (p : Profile) (h : ℕ) (Λ : n.Partition) (m : ℕ) :=
  actual Λ m / p.trial h n m
def err (p : Profile) (h : ℕ) (Λ : n.Partition) (m : ℕ) :=
  H Λ m / n / p.ratio h n m - 1

@[simp] theorem trial_zero (p : Profile) (h n : ℕ) : p.trial h n 0 = 1 := by simp [trial]

theorem trial_step (p : Profile) (h n m : ℕ) :
    p.trial h n (m+1) = p.trial h n m * p.ratio h n m := prod_range_succ _ _

theorem Fits.trial_pos (s : Fits p n h w z) (a : Valid p) (t : Trial p) (m : ℕ) :
    0 < p.trial h n m := prod_pos fun i _ => s.ratio_pos a t i

@[simp] theorem relative_zero (p : Profile) (h : ℕ) (Λ : n.Partition) :
    p.relative h Λ 0 = 1 := by rw [relative,trial_zero,actual_zero,div_one]

theorem relative_step (p : Profile) (h : ℕ) (Λ : n.Partition) (hm : m < n) :
    p.relative h Λ (m+1) = p.relative h Λ m * (1+p.err h Λ m) := by
  rw [relative,actual_step Λ hm,trial_step,relative,err,add_sub_cancel,div_mul_div_comm]

theorem Fits.err_pos (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (Λ : n.Partition) (hm : m < n) :
    0 < 1+p.err h Λ m := by
  rw [err,add_sub_cancel]
  exact div_pos (div_pos (H_pos Λ hm) (s.n_pos a)) (s.ratio_pos a t m)

theorem err_zero (p : Profile) (h : ℕ) (Λ : n.Partition) (hn : 0 < n) :
    p.err h Λ 0 = 0 := by
  simp [err,ratio,r,P,H,x_zero Λ hn,div_self (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')]

theorem Fits.err_identity (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (Λ : n.Partition) (m : ℕ) :
    (n:ℝ)*p.ratio h n m*p.err h Λ m =
    (n-m:ℝ)*x Λ m-(n:ℝ)*p.P (scale h m) := by
  rw [err,mul_sub,mul_assoc (n:ℝ) (p.ratio h n m),
    mul_div_cancel₀ _ (s.ratio_pos a t m).ne',mul_div_cancel₀ _ (s.n_pos a).ne',
    mul_one,H,ratio_eq,mul_add (n:ℝ),mul_sub,mul_div_cancel₀ _ (s.n_pos a).ne']
  ring

theorem Fits.err_cap (s : Fits p n h w z) (a : Valid p) (t : Trial p)
    (hw : Window Λ h w) (hl : m < n) (hm : n ≤ 2*m) :
    1+p.err h Λ m ≤ 2.12 := by
  have hn := s.n_pos a
  have hf : 0.497 ≤ (m:ℝ)/n := by
    rw [le_div_iff₀ hn]
    linarith [show (n:ℝ) ≤ 2*m by exact_mod_cast hm]
  have hh : (h:ℝ)+w ≤ 2*h+(h:ℝ)*p.t := by linarith [s.width]
  have ht : ((h:ℝ)+w)^2/4 ≤ (h:ℝ)^2*p.cap := by
    unfold cap
    linarith only [pow_le_pow_left₀ (by positivity) hh 2]
  rw [err,add_sub_cancel,div_le_iff₀ (s.ratio_pos a t _),div_le_iff₀ hn]
  refine ((H_ceiling hw hl (by omega)).trans ht).trans ?_
  have he := mul_le_mul_of_nonneg_left (s.ratio_high a t hf) (sq_nonneg (h:ℝ))
  rw [s.size]
  linarith only [he]

end Profile
end OrdinaryLieb.Envelope
