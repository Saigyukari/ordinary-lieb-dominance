module
public import OrdinaryLieb.Exclusion

/-! Squaring the ordered matching cost absorbs the falling product.
The last pair is handled separately if the order is even. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real
variable {n a : ℕ}

def matchCost (n a : ℕ) :=
  matchRatio n a ^ 2 * (n:ℝ)^(2*a)/(n.descFactorial (2*a):ℝ)

theorem match_nonneg (n a : ℕ) : 0 ≤ matchCost n a := by unfold matchCost; positivity

@[simp] theorem match_zero (n : ℕ) : matchCost n 0 = 1 := by simp [matchCost,matchRatio]

theorem match_step (ha : 2*(a+1) ≤ n) :
    matchRatio n (a+1)*n ≤ matchRatio n a*((n:ℝ)-2*a) := by
  have hp : 0 < (↑(n/2):ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 2*(↑(n/2):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hi : 0 ≤ ((n/2).descFactorial a:ℝ) := Nat.cast_nonneg _
  rw [matchRatio,matchRatio,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),pow_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hi (Nat.cast_nonneg (α := ℝ) a))]

theorem cost_step (ha : 2*(a+1) ≤ n) :
    matchCost n (a+1)*((n:ℝ)-2*a-1) ≤ matchCost n a*((n:ℝ)-2*a) := by
  have hl : 0 < (n:ℝ)-2*a-1 := by
    have : 2*((a:ℝ)+1) ≤ n := by exact_mod_cast ha
    linarith
  have ht : 0 < (n:ℝ)-2*a := by linarith
  have hd : 0 < (n.descFactorial (2*a):ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have he := pow_le_pow_left₀ (by unfold matchRatio; positivity) (match_step ha) 2
  have hm := mul_le_mul_of_nonneg_left he (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2*a))
  rw [matchCost,matchCost,show 2*(a+1) = 2*a+1+1 by omega,Nat.descFactorial_succ,
    Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
    ← sub_sub,pow_succ,pow_succ]
  field_simp
  rw [pow_succ (n:ℝ) (2*a+1),pow_succ (n:ℝ) (2*a)]
  linarith only [hm]

theorem match_sq (ha : 2*a ≤ n) :
    matchCost n a ^ 2*((n:ℝ)-2*a) ≤ n := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ht : 2*((a:ℝ)+1) ≤ n := by exact_mod_cast ha
    have h₁ : 0 ≤ (n:ℝ)-2*a-1 := by linarith
    have h₂ : 0 ≤ (n:ℝ)-2*a := by linarith
    have h₃ := pow_le_pow_left₀ (mul_nonneg (match_nonneg n (a+1)) h₁) (cost_step ha) 2
    rw [Nat.cast_succ]
    refine le_trans ?_ (ih (by omega))
    apply le_of_mul_le_mul_right _ (by linarith : 0 < (n:ℝ)-2*a)
    linarith only [h₃,sq_nonneg (matchCost n (a+1))]

theorem match_fraction {y : ℝ} (hn : 0 < (n:ℝ)) (hy : 0 < y)
    (ha : 2*(a:ℝ) ≤ (1-y)*n) : matchCost n a ≤ 1/√y := by
  have hh : (0:ℝ) < (n:ℝ)-2*a := by linarith [mul_pos hy hn]
  have ht : 2*a ≤ n := by exact_mod_cast (show 2*(a:ℝ) ≤ (n:ℝ) by linarith)
  rw [le_div_iff₀ (sqrt_pos_of_pos hy)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,sq_sqrt hy.le,one_pow]
  apply le_of_mul_le_mul_right _ hn
  linarith only [match_sq ht,mul_le_mul_of_nonneg_left ha (sq_nonneg (matchCost n a))]

theorem match_all (ha : 2*a ≤ n) (hn : 0 < n) : matchCost n a ≤ 2*√(n:ℝ) := by
  have hh : 2*(a:ℝ) ≤ (n:ℝ) := by exact_mod_cast ha
  rcases ha.eq_or_lt with he | he
  · cases a with
    | zero => omega
    | succ a =>
      have ht : (n:ℝ)-2*a = 2 := by
        have : 2*((a:ℝ)+1) = n := by exact_mod_cast he
        linarith
      have hh := cost_step ha
      rw [ht] at hh
      have hm := match_sq (show 2*a ≤ n by omega)
      rw [ht] at hm
      have hv : matchCost n a ≤ √(n:ℝ) :=
        le_sqrt_of_sq_le (by linarith [sq_nonneg (matchCost n a)])
      linarith
  · have hi : 1 ≤ (n:ℝ)-2*a := by
      have : 2*(a:ℝ)+1 ≤ n := by exact_mod_cast (show 2*a+1 ≤ n by omega)
      linarith
    have hm : matchCost n a ≤ √(n:ℝ) := le_sqrt_of_sq_le
      ((le_mul_of_one_le_right (sq_nonneg _) hi).trans (match_sq ha))
    linarith [sqrt_nonneg (n:ℝ)]

end OrdinaryLieb.Energy
