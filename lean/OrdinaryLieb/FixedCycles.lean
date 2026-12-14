module
public import OrdinaryLieb.CycleCost
public import OrdinaryLieb.ReturnBounds

/-! Three fixed samples. For a fixed lower bound on the unused fraction
the only varying factor is a! times a geometric progression. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real Young Tilt
variable {n a b L R m : ℕ} {C t y s f U J B : ℝ} {Λ : n.Partition}

def geometric (C t : ℝ) (a : ℕ) := C*(a.factorial:ℝ)*t^a

theorem geometric_step (C t : ℝ) (a : ℕ) :
    geometric C t (a+1) = geometric C t a * (((a:ℝ)+1)*t) := by
  rw [geometric,geometric,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  ring

theorem geometric_up (hc : 0 ≤ C) (ht : 0 ≤ t) (hab : a ≤ b) (he : 1 ≤ (a:ℝ)*t) :
    geometric C t a ≤ geometric C t b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [geometric_step]
    exact ih.trans (le_mul_of_one_le_right (by unfold geometric; positivity)
      (he.trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hab).trans (by linarith)) ht)))

theorem geometric_ends (hc : 0 ≤ C) (ht : 0 ≤ t) (hl : L ≤ a) (hr : a ≤ R)
    (hL : geometric C t L ≤ 1) (hR : geometric C t R ≤ 1) :
    geometric C t a ≤ 1 := by
  induction a,hl using Nat.le_induction with
  | base => exact hL
  | succ a _ ih =>
    rcases le_total 1 (((a:ℝ)+1)*t) with hi | hi
    · exact (geometric_up hc ht hr (by rwa [Nat.cast_succ])).trans hR
    · rw [geometric_step]
      exact (mul_le_of_le_one_right (by unfold geometric; positivity) hi).trans (ih (by omega))

theorem exp_cert (hb : 0 < B) (hf : f ≤ (m:ℝ)*LogBound.low B) : exp f ≤ B^m :=
  (exp_le_exp.mpr (hf.trans (mul_le_mul_of_nonneg_left
    (LogBound.low_log hb) (Nat.cast_nonneg m)))).trans_eq (by rw [exp_natCast_mul,exp_log hb])

theorem sqrt_cert (hy : 0 < y) (hj : 0 ≤ J) (he : 1 ≤ J^2*y) : 1/√y ≤ J := by
  rw [div_le_iff₀ (sqrt_pos_of_pos hy)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow,sq_sqrt hy.le]
  exact he

def FixedTest (s f y U J B : ℝ) (m L R : ℕ) : Prop :=
  let t := U/(2*rate^2*s^2)
  let C := (B^m-1)*J
  0 < s ∧ 0 < y ∧ 0 < U ∧ 0 ≤ J ∧ 1 ≤ J^2*y ∧ 1 ≤ B ∧
  f ≤ (m:ℝ)*LogBound.low B ∧ seriesTest (radius s y) U ∧
  geometric C t L ≤ 1 ∧ geometric C t R ≤ 1

theorem FixedTest.use (e : FixedTest s f y U J B m L R) (h : Bound Λ s f)
    (ha : 0 < a) (hl : L ≤ a) (hr : a ≤ R) (hy' : 2*(a:ℝ) ≤ (1-y)*n) :
    D (S Λ) a ≤ 1 := by
  obtain ⟨hs,hy,hu,hj,hj',hb,hf,hg,hL,hR⟩ := e
  have he := plain_bound (S Λ) ha h.1.size hs hy hy' (hg.bound n hg.1.le le_rfl)
    (h.2.trans (exp_cert (zero_lt_one.trans_le hb) hf))
  have hh := sub_nonneg.mpr (one_le_pow₀ (n := m) hb)
  have ht : 0 ≤ U/(2*rate^2*s^2) := by positivity
  have hi := geometric_ends (mul_nonneg hh hj) ht hl hr hL hR
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  refine he.trans (le_trans ?_ hi)
  unfold geometric
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_cert hy hj hj') hh) (Nat.cast_nonneg _))
    (pow_nonneg ht _)

local macro "check_fixed" : tactic =>
  `(tactic| norm_num [FixedTest,rate,radius,seriesTest,geometric,
    LogBound.low,LogBound.up,LogBound.P,LogBound.Q,Nat.factorial])

theorem fixed_one : FixedTest 33 1.2 0.988 2.734 1.007 1.823 2 1 1 := by check_fixed
theorem fixed_few : FixedTest 40 2.18 0.928 2.169 1.039 1.725 4 2 6 := by check_fixed
theorem fixed_mid : FixedTest 64.5 10.35 0.78 1.618 1.133 1.91 16 7 25 := by check_fixed

end OrdinaryLieb.Energy
