module
public import OrdinaryLieb.ShiftReadout

/-! The exact amount spent at maximal shifts. Only the odd endpoint requires this calculation. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem fall_all_but_one (hb : b=q+1) : falling b q = b.factorial := by
  have hq : q ≤ b := by omega
  rw [falling_nat hq,← Nat.factorial_mul_descFactorial hq,show b-q=1 by omega,Nat.factorial_one,one_mul]

theorem normalized_max (hs : 2 ≤ b) (hb : b=q+1) :
    normalizedPoly b q (maxRecip b) = ((b.factorial:ℝ)/falling (2*b-2) q) • maxForm b q := by
  funext z
  rw [normalizedPoly,top_prod hs (by omega),prod_div_distrib,fall_all_but_one hb,show b-q=1 by omega,
    falling_succ,falling_zero,Nat.cast_zero,sub_zero,one_mul,Pi.smul_apply,smul_eq_mul,maxForm]
  have he : ∏ i ∈ range q, ((2:ℝ)*b-2-i+(z+1)) = falling (z+(2*b-1)) q := by
    refine prod_congr rfl fun i _ => ?_
    ring
  rw [he,← falling]
  ring

def maxRead (b q l : ℕ) :=
  ((b:ℝ)-l) * (falling q (q-l) * falling (2*b) l) / falling (2*b-2) q

theorem read_max (hs : 2 ≤ b) (hb : b=q+1) (hl : l ≤ q) :
    read b l (normalizedPoly b q (maxRecip b)) = maxRead b q l := by
  have hv : 0 < (b.factorial:ℝ) := by positivity
  rw [normalized_max hs hb,read,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    atZero_max hb hl,div_mul_eq_mul_div,← mul_div_assoc,inv_mul_cancel_left₀ hv.ne',maxRead]

theorem outlay_odd {L : Finset ℕ} (hs : 2 ≤ b) (hb : b=q+1) (hl : ∀ l ∈ L, l ≤ q) :
    outlay b q x t L = ∑ l ∈ L, t * weight b x l * maxRead b q l := by
  rw [outlay,spend_apply]
  exact sum_congr rfl fun l he => by rw [read_max hs hb (hl l he)]

variable {w : ℕ} {y : ℝ}

theorem odd_width (hb : b=q+1) (he : Even q) (hw : 1 < q-w)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4) (hy : 0 ≤ y) (hr : Easy b x t (q-2))
    (h₁ : (∑ l ∈ Ico 1 (1+w), charge b q l x t y) ≤
      R b x q - cap b x * ∑ l ∈ Ico 1 (1+w), t * weight b x l * maxRead b q l)
    (h₂ : 1 ≤ R b x q - (∑ l ∈ Ico 1 (1+w), t * weight b x l * maxRead b q l) +
      ∑ l ∈ Ico 1 (1+w), intercept b q l x t y) : Uniform b x := by
  refine exceptional_width (w:=w) (by omega) hb.le he (by omega) ht ht' hr ?_
  intro m μ a S hs hj hm
  have hl (l : ℕ) (hh : l ∈ Ico 1 (1+w)) : l ≤ q := by have := hm l hh;omega
  refine a.residual hs hj hm ht (by linarith) hy ?_ ?_ <;> rw [outlay_odd a.size hb hl] <;> assumption

end OrdinaryLieb.Spectral
