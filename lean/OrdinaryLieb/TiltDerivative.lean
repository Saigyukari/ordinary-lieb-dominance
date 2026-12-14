module
public import OrdinaryLieb.Tilt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Differentiating the finite generating polynomial. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Real Finset
variable {n : ℕ} {s : ℝ} {b : ℕ → ℝ}

theorem factor_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => 1-x/n) (-(1/n)) s :=
  ((hasDerivAt_id' s).div_const _).const_sub _

theorem Sample.rad_deriv (h : Sample n s) :
    HasDerivAt (Tilt.rad n) (1/(1-s/n)^2) s := by
  have he := (hasDerivAt_id' s).div (factor_deriv n s) h.left.ne'
  have hr : 1*(1-s/n)-s*(-(1/n)) = 1 := by ring
  rw [hr] at he
  exact he

theorem Sample.term_cont (h : Sample n s) (b : ℕ → ℝ) (i : ℕ) :
    ContinuousAt (fun x => term n b x i) s :=
  (continuousAt_const.mul (h.rad_deriv.continuousAt.pow _)).div_const _

theorem Sample.Z_cont (h : Sample n s) (b : ℕ → ℝ) :
    ContinuousAt (Z n b) s := tendsto_finsetSum (range (n+1)) (fun i _ => h.term_cont b i)

theorem Law.F_cont (a : Law n b) (h : Sample n s) :
    ContinuousAt (F n b) s :=
  (continuousAt_const.mul ((factor_deriv n s).continuousAt.log h.left.ne')).add
    ((h.Z_cont b).log (a.Z_pos h).ne')

theorem Law.mean_cont (a : Law n b) (h : Sample n s) :
    ContinuousAt (μ n b) s := by
  exact tendsto_finsetSum (range (n+1)) (fun i _ =>
    (((h.term_cont b i).div (h.Z_cont b) (a.Z_pos h).ne').mul
      (continuousAt_const (y := count i))))

theorem Sample.term_deriv (h : Sample n s) (hs : 0 < s) (b : ℕ → ℝ) (i : ℕ) :
    HasDerivAt (fun x => term n b x i) (term n b s i*i/(s*(1-s/n))) s := by
  have he := ((h.rad_deriv.fun_pow i).const_mul (b i)).div_const (i.factorial:ℝ)
  convert he using 1 <;> try rfl
  have hf := h.left
  have hg := h.size
  have hu := sub_pos.mpr h.lt
  cases i with
  | zero => simp
  | succ i =>
    rw [term,pow_succ,Nat.succ_sub_one,Tilt.rad]
    field_simp

theorem Law.Z_deriv (a : Law n b) (h : Sample n s) (hs : 0 < s) :
    HasDerivAt (Z n b) (Z n b s*μ n b s/(s*(1-s/n))) s := by
  have he := HasDerivAt.fun_sum (u := range (n+1)) (fun i _ => h.term_deriv hs b i)
  have hf : Z n b s*μ n b s/(s*(1-s/n)) =
      ∑ i ∈ range (n+1), term n b s i*i/(s*(1-s/n)) := by
    rw [μ,av,mul_sum,sum_div]
    exact sum_congr rfl fun i _ => by rw [prob,← mul_assoc,mul_div_cancel₀ _ (a.Z_pos h).ne',count]
  rw [hf]
  exact he

theorem Law.F_deriv (a : Law n b) (h : Sample n s) (hs : 0 < s) :
    HasDerivAt (F n b) ((μ n b s/s-1)/(1-s/n)) s := by
  have he := (((factor_deriv n s).log h.left.ne').const_mul (n:ℝ)).add
    ((a.Z_deriv h hs).log (a.Z_pos h).ne')
  convert he using 1 <;> try rfl
  have := a.Z_pos h
  have := h.left
  have := h.size
  have := sub_pos.mpr h.lt
  field_simp
  ring

end OrdinaryLieb.Tilt
