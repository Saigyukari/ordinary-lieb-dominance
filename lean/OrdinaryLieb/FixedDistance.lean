module
public import OrdinaryLieb.LowerEndpoint

/-! At fixed distance from the top the uniform contraction cost decreases with width. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def fee (b d j : ℕ) (x : ℝ) :=
  ∏ i ∈ range (j-d), factor (b-d) (b-d+(j-1)/2) i x

theorem fee_pos (hj : j ≤ b) (hx : 0 ≤ x) (d : ℕ) : 0 < fee b d j x := by
  refine prod_pos fun i hi => factor_pos ?_ (Nat.le_add_right ..) hx
  have := mem_range.mp hi
  omega

theorem fee_le (hj : j ≤ b) (hn : b ≤ n) (hx : 0 ≤ x) (d : ℕ) :
    fee n d j x ≤ fee b d j x := by
  have hi (i : ℕ) (he : i ∈ range (j-d)) : i < b-d := by
    have := mem_range.mp he
    omega
  have hle := Nat.sub_le_sub_right hn d
  refine prod_le_prod₀ (fun i he =>
    (factor_pos ((hi i he).trans_le hle) (Nat.le_add_right ..) hx).le) fun i he => ?_
  rw [factor_cross ((hi i he).trans_le hle) hx,factor_cross (hi i he) hx]
  exact cross_anti (payBase_pos (hi i he)) (sub_le_sub_right (Nat.cast_le.mpr hle) _) (by positivity) hx

theorem Bounds.fee_bound (a : Bounds b x μ) (hj : j ≤ b) (d : ℕ) :
    cost b (b-d) (b-j) μ ≤ fee b d j x := by
  rw [cost,show b-d-(b-j)=j-d by omega,upper,slack,show b-(b-j)=j by omega]
  refine prod_le_prod₀ (fun i he => (factor_pos (by have := mem_range.mp he; omega)
    (Nat.le_add_right ..) (Nat.cast_nonneg _)).le) fun i he => ?_
  exact factor_le (by have := mem_range.mp he; omega) (Nat.cast_nonneg _) (a.profile _) _

def unitWt (b d j : ℕ) (x : ℝ) := weight b x (b-j) / (b.choose (b-d) : ℝ)

theorem unitWt_pos (hx : 0 ≤ x) (b d j : ℕ) : 0 < unitWt b d j x :=
  div_pos (weight_pos (Nat.sub_le ..) hx) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le ..)))

theorem unitWt_step (hb : 2 ≤ b) (hd : d ≤ 1) (hj : j ≤ b)
    (hx : 0 ≤ x) (hh : x+d ≤ j) :
    unitWt b d j x ≤ unitWt (b+1) d j x := by
  have ha := nat2 hb
  have hk : 0 < x+(b-j:ℕ)+1 := by positivity
  have hw := weight_pos (Nat.sub_le b j) hx
  rw [unitWt,unitWt,show b+1-j=b-j+1 by omega,weight_step]
  rw [Nat.choose_symm (show d ≤ b by omega),Nat.choose_symm (show d ≤ b+1 by omega)]
  interval_cases d
  · simp only [Nat.choose_zero_right,Nat.cast_one,div_one]
    refine le_mul_of_one_le_left hw.le ((one_le_div hk).mpr ?_)
    rw [Nat.cast_sub hj];simp only [Nat.cast_zero] at hh; linarith
  simp only [Nat.choose_one_right,Nat.cast_succ]
  rw [div_mul_eq_mul_div,mul_comm ((b:ℝ)+1),mul_div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  apply div_le_div_of_nonneg_left hw.le hk
  rw [Nat.cast_sub hj];simp only [Nat.cast_one] at hh; linarith

theorem unitWt_le (hb : 2 ≤ b) (hd : d ≤ 1) (hj : j ≤ b) (hn : b ≤ n)
    (hx : 0 ≤ x) (hh : x+d ≤ j) :
    unitWt b d j x ≤ unitWt n d j x := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (unitWt_step (hb.trans hn) hd (hj.trans hn) hx hh)

end OrdinaryLieb.Spectral
