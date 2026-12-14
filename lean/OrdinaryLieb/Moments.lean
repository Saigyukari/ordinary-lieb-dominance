module
public import OrdinaryLieb.TiltDerivative

/-! Shift the index in the finite tilt. Keeping the terminal term gives
a one-sided integration by parts for the variance. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile Finset
variable {n h : ℕ} {s : ℝ} {b : ℕ → ℝ} {p : Profile}

def variance (n : ℕ) (b : ℕ → ℝ) (s : ℝ) :=
  av n b s (fun i => (i:ℝ)^2) - μ n b s ^ 2

theorem Law.av_le (a : Law n b) (q : Sample n s) {f g : ℕ → ℝ}
    (hf : ∀ i, i ≤ n → f i ≤ g i) : av n b s f ≤ av n b s g :=
  sum_le_sum fun _ hi => mul_le_mul_of_nonneg_left
    (hf _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    (a.prob_nonneg q (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem Law.av_const (a : Law n b) (q : Sample n s) (c : ℝ) :
    av n b s (fun _ => c) = c := by rw [av,← sum_mul,a.total q,one_mul]

theorem Law.mean_bounds (a : Law n b) (q : Sample n s) :
    0 ≤ μ n b s ∧ μ n b s ≤ n := by
  constructor
  · exact (a.av_const q 0).symm.le.trans (a.av_le q (fun i _ => Nat.cast_nonneg i))
  · exact (a.av_le q (f := count) (g := fun _ => n) (fun i hi => Nat.cast_le.mpr hi)).trans_eq
      (a.av_const q _)

theorem Law.av_quad (a : Law n b) (q : Sample n s) (f : ℕ → ℝ) (A B C : ℝ)
    (e : ∀ i : ℕ, f i = A*(i:ℝ)^2+B*i+C) :
    av n b s f = A*(variance n b s + μ n b s ^ 2)+B*μ n b s+C := by
  rw [variance,sub_add_cancel,μ]
  have he := a.av_const q C
  rw [← he] -- replace the constant on the right
  unfold av
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [e,count]; ring)

theorem Law.av_quad_le (a : Law n b) (q : Sample n s) (f : ℕ → ℝ) (A B C : ℝ)
    (e : ∀ i : ℕ, i ≤ n → f i ≤ A*(i:ℝ)^2+B*i+C) :
    av n b s f ≤ A*(variance n b s + μ n b s ^ 2)+B*μ n b s+C :=
  (a.av_le q e).trans_eq (a.av_quad q _ A B C (fun _ => rfl))

theorem prob_step (p : Profile) (n h : ℕ) (s : ℝ) (i : ℕ) :
    prob n (p.trial h n) s (i+1) * ((i:ℝ)+1) =
    rad n s * prob n (p.trial h n) s i * p.ratio h n i := by
  rw [prob,prob,term,term,trial_step,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv]
  have hi := inv_mul_cancel₀ (by positivity : (i:ℝ)+1 ≠ 0)
  linear_combination (p.trial h n i * p.ratio h n i * rad n s ^ i * rad n s *
    (i.factorial:ℝ)⁻¹ * (Z n (p.trial h n) s)⁻¹) * hi

theorem Law.shift (a : Law n (p.trial h n)) (q : Sample n s)
    (rn : 0 ≤ p.ratio h n n) (f : ℝ → ℝ) (hf : 0 ≤ f (n+1)) :
    av n (p.trial h n) s (fun i => (i:ℝ)*f i) ≤
    rad n s * av n (p.trial h n) s (fun i => p.ratio h n i * f ((i:ℝ)+1)) := by
  rw [av,av,sum_range_succ',sum_range_succ (f := fun i =>
    prob n (p.trial h n) s i * (p.ratio h n i * f ((i:ℝ)+1)))]
  rw [Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_add,mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum (fun i _ => ?_))
    (mul_nonneg q.rad (mul_nonneg (a.prob_nonneg q le_rfl) (mul_nonneg rn hf)))
  rw [Nat.cast_succ,← mul_assoc,prob_step]
  exact le_of_eq (by ring)

end OrdinaryLieb.Tilt
