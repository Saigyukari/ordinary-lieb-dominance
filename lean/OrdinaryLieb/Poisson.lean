module
public import OrdinaryLieb.Integration

/-! A finite exponential-moment comparison. No probability limit or
extension of the coefficients past n is needed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Finset Set Real
variable {n : ℕ} {p : ℕ → ℝ} {m u : ℝ}

def mgf (n : ℕ) (p : ℕ → ℝ) (u : ℝ) := ∑ i ∈ range (n+1), p i * u^i
def mgf' (n : ℕ) (p : ℕ → ℝ) (u : ℝ) :=
  ∑ i ∈ range (n+1), p i * (i*u^(i-1))

structure Tail (n : ℕ) (p : ℕ → ℝ) (m : ℝ) : Prop where
  pos : ∀ i, i ≤ n → 0 ≤ p i
  total : ∑ i ∈ range (n+1), p i = 1
  mean : 0 ≤ m
  step : ∀ i, i < n → p (i+1)*((i:ℝ)+1) ≤ m*p i

theorem mgf_deriv (n : ℕ) (p : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (mgf n p) (mgf' n p u) u := by
  have he := HasDerivAt.fun_sum (u := range (n+1))
    (fun i _ => (((hasDerivAt_id' u).fun_pow i).const_mul (p i)))
  simp only [mul_one] at he
  exact he

namespace Tail

theorem derivative (d : Tail n p m) (hu : 0 ≤ u) :
    mgf' n p u ≤ m*mgf n p u := by
  rw [mgf',mgf,sum_range_succ',sum_range_succ (f := fun i => p i*u^i)]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.cast_succ,Nat.add_sub_cancel]
  rw [mul_add,mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_)
    (mul_nonneg d.mean (mul_nonneg (d.pos n le_rfl) (pow_nonneg hu n)))
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (d.step i (mem_range.mp hi)) (pow_nonneg hu i)

def normalized (n : ℕ) (p : ℕ → ℝ) (m u : ℝ) := mgf n p u * exp (-(m*(u-1)))

theorem norm_deriv (n : ℕ) (p : ℕ → ℝ) (m u : ℝ) :
    HasDerivAt (normalized n p m) ((mgf' n p u-m*mgf n p u)*exp (-(m*(u-1)))) u := by
  have he := (mgf_deriv n p u).mul ((((hasDerivAt_id' u).sub_const 1).const_mul m).neg.exp)
  convert he using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

theorem estimate (d : Tail n p m) (hu : 1 ≤ u) :
    mgf n p u ≤ exp (m*(u-1)) := by
  have ha : AntitoneOn (normalized n p m) (Icc 1 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x _ => (norm_deriv n p m x).continuousAt.continuousWithinAt
    · exact fun x _ => (norm_deriv n p m x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(norm_deriv n p m x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (d.derivative (zero_le_one.trans (interior_subset hx).1))) (exp_pos _).le
  have he := ha (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have ht : normalized n p m 1 = 1 := by simp [normalized,mgf,d.total]
  rw [ht,normalized,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at he
  exact he

theorem half (d : Tail n p m) (hu : 1 ≤ u) :
    ∑ i ∈ range (n+1), (if 2*i ≤ n then 0 else p i) ≤
      exp (m*(u-1)-(n:ℝ)/2*log u) := by
  have h : 0 < u := zero_lt_one.trans_le hu
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans (sum_le_sum ?_) (d.estimate hu)
  intro i hi
  have hp := d.pos i (Nat.le_of_lt_succ (mem_range.mp hi))
  split
  · rw [zero_mul]; exact mul_nonneg hp (pow_nonneg h.le _)
  next hg =>
    have hl : (n:ℝ)/2 ≤ i := by
      have : n ≤ 2*i := by omega
      linarith only [show (n:ℝ) ≤ 2*i by exact_mod_cast this]
    refine mul_le_mul_of_nonneg_left ?_ hp
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl (log_nonneg hu))).trans_eq
      (by rw [exp_natCast_mul,exp_log h])

end Tail
end OrdinaryLieb.Tilt
