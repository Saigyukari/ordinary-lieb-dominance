module
public import OrdinaryLieb.Growth
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Random numbers of spectators and Bernoulli deletion give the same
operator. Convergence of the infinite sum is included in the statement. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Growth
open Finset

def growProb (n : ℕ) (u : ℝ) (r : ℕ) : ℝ :=
  ((r+n).choose n : ℝ) * u^(n+1) * (1-u)^r

def keepProb (n : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  u^m * (1-u)^(n-m) * (n.choose m : ℝ)

variable {n k m N : ℕ} {u : ℝ} {μ : Multiset ℕ}

theorem grow_nonneg (hu : 0 ≤ u) (hu' : u ≤ 1) (n r : ℕ) : 0 ≤ growProb n u r := by
  have := sub_nonneg.mpr hu'
  unfold growProb
  positivity

theorem keep_nonneg (hu : 0 ≤ u) (hu' : u ≤ 1) (n m : ℕ) : 0 ≤ keepProb n u m := by
  have := sub_nonneg.mpr hu'
  unfold keepProb
  positivity

theorem ratio_choose (m n k : ℕ) : ratio m n k = (m.choose k : ℝ) / n.choose k := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  simp only [ratio, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_div_mul_left _ _ hf]

theorem ratio_weight (hk : k ≤ m) (hn : m ≤ n) :
    (n.choose m : ℝ) * ratio m n k = (n-k).choose (m-k) := by
  have hd : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hk.trans hn)).ne'
  rw [ratio_choose, ← mul_div_assoc, ← Nat.cast_mul, Nat.choose_mul hk, Nat.cast_mul,
    mul_div_cancel_left₀ _ hd]

theorem grow_moment (hk : k ≤ n) (hu : 0 < u) (hu' : u ≤ 1) :
    HasSum (fun r => growProb n u r * ratio n (r+n) k) (u^k) := by
  have hx : ‖1 - u‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu')]
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (n-k) hx).mul_left (u^(n+1))
  have he : u^(n+1) * (1 / (1 - (1-u))^(n-k+1)) = u^k := by
    rw [sub_sub_cancel, ← mul_div_assoc, mul_one, div_eq_iff (pow_ne_zero _ hu.ne'),
      ← pow_add, show k + (n-k+1) = n + 1 by omega]
  rw [he] at h
  refine h.congr_fun (fun r => ?_)
  have hr := ratio_weight hk (Nat.le_add_left n r)
  rw [show r + n - k = r + (n-k) by omega] at hr
  rw [← hr, growProb]
  ring

theorem grow_total (n : ℕ) (hu : 0 < u) (hu' : u ≤ 1) : HasSum (growProb n u) 1 := by
  simpa [ratio] using grow_moment (Nat.zero_le n) hu hu'

theorem keep_total (n : ℕ) (u : ℝ) :
    ∑ m ∈ range (n+1), keepProb n u m = 1 := by
  simp only [keepProb, ← add_pow, add_sub_cancel, one_pow]

theorem keep_moment (hk : k ≤ n) (u : ℝ) :
    ∑ m ∈ range (n+1), keepProb n u m * ratio m n k = u^k := by
  let f := fun m => keepProb n u m * ratio m n k
  have hz : ∑ m ∈ range k, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    simp only [f, ratio, Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hm),
      Nat.cast_zero, zero_div, mul_zero]
  have h := sum_range_add f k (n-k+1)
  rw [show k + (n-k+1) = n + 1 by omega, hz, zero_add] at h
  refine h.trans ?_
  conv_rhs => rw [← mul_one (u^k), ← keep_total (n-k) u, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hr := ratio_weight (Nat.le_add_right k i) (show k+i ≤ n by omega)
  rw [Nat.add_sub_cancel_left] at hr
  simp only [f, keepProb, mul_assoc, hr, Nat.sub_add_eq, pow_add]

theorem growth_identity (hμ : μ ∈ level n) (hu : 0 < u) (hu' : u ≤ 1) (f : Coeff) :
    HasSum (fun r => growProb n u r * adj n (r+n) (cut n f) μ) (Q u f μ) := by
  apply ((grow_moment (level_iff.mp hμ).1 hu hu').mul_right (f μ)).congr_fun
  intro r
  rw [round_trip f hμ, mul_assoc]

theorem lower_round_trip (hμ : μ ∈ level n) (m : ℕ) (f : Coeff) :
    cut m (adj m n f) μ = ratio m n μ.sum * f μ := by
  by_cases h : μ ∈ level m
  · simp only [adj, cut_inside _ h]
  have hlt : m < μ.sum := lt_of_not_ge fun he => h
    (level_iff.mpr ⟨he,(level_iff.mp hμ).2⟩)
  simp [cut,h,ratio,Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

theorem deletion_identity (hμ : μ ∈ level n) (u : ℝ) (f : Coeff) :
    (∑ m ∈ range (n+1), keepProb n u m * cut m (adj m n f) μ) = Q u f μ := by
  simp only [lower_round_trip hμ, ← mul_assoc, ← sum_mul, keep_moment (level_iff.mp hμ).1, Q]

end OrdinaryLieb.Growth
