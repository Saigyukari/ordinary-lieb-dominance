module
public import OrdinaryLieb.WideComparison

/-! Write the endpoint products as quotients of falling factorials, also at a real reference height. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem fall_rise (x : ℝ) (q : ℕ) :
    falling (x+q) q = ∏ i ∈ range q, (x+1+i) := by
  rw [falling,← prod_range_reflect _ q]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast;ring

theorem weight_fall (b : ℕ) (x : ℝ) (l : ℕ) :
    weight b x l = falling b l / falling (x+l) l := by
  rw [weight,prod_div_distrib,fall_rise];rfl

theorem R_fall (b : ℕ) (x : ℝ) (q : ℕ) :
    R b x q = falling (x+3*b-1) q / falling (2*b-2) q * weight b x q := by
  unfold R ratio
  rw [prod_mul_distrib,prod_div_distrib];rfl

theorem V_fall (b q : ℕ) :
    V b q = falling (3*b-q-1) q / falling (2*b-2) q := by
  rw [V,prod_div_distrib];rfl

theorem fall_first (x : ℝ) (q : ℕ) :
    falling (x+1) (q+1) = (x+1)*falling x q := by
  rw [fall_split _ (show 1≤q+1 by omega),Nat.add_sub_cancel,Nat.cast_one,add_sub_cancel_right,
    falling_succ,falling_zero]
  push_cast;ring

theorem shift_fall (x : ℝ) (q : ℕ) :
    falling (x+1) q * (x+1-q) = (x+1)*falling x q := by rw [← falling_succ,fall_first]

theorem shift_two {X : ℝ} (h : (q:ℝ) < X+1) :
    falling (X+2) q = ((X+2)*(X+1)/((X+2-q)*(X+1-q)))*falling X q := by
  rw [div_mul_eq_mul_div,eq_div_iff (mul_pos (by linarith) (by linarith)).ne',
    ← mul_assoc,show X+2=X+1+1 by ring,shift_fall,mul_assoc,shift_fall,mul_assoc]

theorem weight_step (b q : ℕ) (x : ℝ) :
    weight (b+1) x (q+1) = ((b:ℝ)+1)/(x+q+1)*weight b x q := by
  rw [weight_fall,weight_fall,Nat.cast_succ,Nat.cast_succ,← add_assoc,fall_first,fall_first,
    mul_div_mul_comm]

theorem twoV (hb : 2 ≤ b) : V b b = (2*b-1)/(b-1:ℝ) := by
  have ha := nat2 hb
  have hp : 0 < falling (2*b-2) b := prod_pos fun i hi => denom_pos hb (mem_range.mp hi)
  rw [V_fall,show (3:ℝ)*b-b-1=2*b-2+1 by ring]
  rw [div_eq_div_iff hp.ne' (by linarith)]
  simpa only [show (2:ℝ)*b-1-b=b-1 by ring,show (2:ℝ)*b-2+1=2*b-1 by ring] using
    shift_fall (2*b-2) b

theorem oddV (hb : 2 ≤ b) : V b (b-1) = 2*(2*b-1)/(b+1:ℝ) := by
  have ha := nat2 hb
  have hp : 0 < falling (2*b-2) (b-1) :=
    prod_pos fun i hi => denom_pos hb ((mem_range.mp hi).trans_le (Nat.sub_le _ _))
  rw [V_fall,show (3:ℝ)*b-↑(b-1:ℕ)-1=2*b-2+2 by rw [Nat.cast_sub (by omega)];push_cast;ring,
    shift_two (by rw [Nat.cast_sub (by omega),Nat.cast_one];linarith),
    mul_div_cancel_right₀ _ hp.ne',Nat.cast_sub (by omega),Nat.cast_one]
  have ht : 0 < (2:ℝ)*b-2+2-(b-1) := by linarith
  have hu : 0 < (2:ℝ)*b-2+1-(b-1) := by linarith
  rw [div_eq_div_iff (mul_pos ht hu).ne' (by positivity)]
  ring

end OrdinaryLieb.Spectral
