module
public import OrdinaryLieb.NewtonPositive

/-! The reference test and the alternating test are linear on the same polynomial. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


abbrev LF := (ℝ → ℝ) →ₗ[ℝ] ℝ
def evalAt (b : ℕ) (z : ℝ) : LF :=
  (falling z b)⁻¹ • LinearMap.proj z
def baseline (b : ℕ) (x : ℝ) : LF := evalAt b (b+x)
def alternating (b : ℕ) := evalAt b (-1)
def weight (b : ℕ) (x : ℝ) (l : ℕ) :=
  ∏ i ∈ range l, (((b:ℝ)-i)/(x+1+i))

variable {x y : ℝ} {f : ℝ → ℝ}
theorem evalAt_apply (b : ℕ) (z : ℝ) (f : ℝ → ℝ) :
    evalAt b z f = f z / falling z b := by
  simp [evalAt,div_eq_inv_mul]
theorem weight_pos (hl : l ≤ b) (hx : 0 ≤ x) : 0 < weight b x l := by
  exact prod_pos fun i hi => div_pos
    (sub_pos.mpr (by exact_mod_cast (mem_range.mp hi).trans_le hl)) (by positivity)

theorem weight_le (hl : l ≤ b) (hx : 0 ≤ x) (he : x ≤ y) :
    weight b y l ≤ weight b x l := by
  have hp i (hi : i ∈ range l) : 0 < (b:ℝ)-i :=
    sub_pos.mpr (by exact_mod_cast (mem_range.mp hi).trans_le hl)
  exact prod_le_prod₀ (fun i hi => div_nonneg (hp i hi).le (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
    fun i hi => div_le_div_of_nonneg_left (hp i hi).le (by positivity) (by linarith)

theorem fall_base (b : ℕ) (hx : 0 ≤ x) : 0 < falling (b+x) b := by
  apply prod_pos
  intro i hi
  have he : (i:ℝ) < b := by exact_mod_cast mem_range.mp hi
  linarith

theorem fall_weight (hl : l ≤ b) (hx : 0 ≤ x) :
    (b.descFactorial l:ℝ) * falling (b+x) (b-l) / falling (b+x) b = weight b x l := by
  have hh := (fall_base b hx).ne'
  rw [fall_split _ (Nat.sub_le b l),Nat.sub_sub_self hl] at hh ⊢
  rw [mul_comm,mul_div_mul_left _ _ (left_ne_zero_of_mul hh),weight,prod_div_distrib,
    ← falling_nat hl]
  congr 1
  unfold falling
  rw [← prod_range_reflect _ l]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [Nat.cast_sub hl,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast;ring

theorem baseline_expand (h : Positive b f) (hx : 0 ≤ x) :
    baseline b x f = ∑ l ∈ range (b+1), weight b x l * read b l f := by
  rw [baseline,evalAt_apply,← h.expand (b+x),raw,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_div_right_comm,fall_weight (Nat.le_of_lt_succ (mem_range.mp hi)) hx]

theorem baseline_le (h : Positive b f) (hx : 0 ≤ x) (he : x ≤ y) :
    baseline b y f ≤ baseline b x f := by
  rw [baseline_expand h hx,baseline_expand h (hx.trans he)]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (weight_le (Nat.le_of_lt_succ (mem_range.mp hi)) hx he)
    (h.nonneg (Nat.le_of_lt_succ (mem_range.mp hi)))

end OrdinaryLieb.Spectral
