module
public import OrdinaryLieb.TailGrowth

/-! Propagate only the near-terminal ratios. The other endpoint has a uniform lower bound. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem from_end (hb : 10 ≤ b) (hd : 1 ≤ d) (hd' : d ≤ 3) (hx : 0 ≤ x) :
    ratio (b+1) x (b+1-d) ≤ ratio b x (b-d) := by
  have hv : (10:ℝ) ≤ b := by exact_mod_cast hb
  have hu : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : (d:ℝ) ≤ 3 := by exact_mod_cast hd'
  rw [ratio,ratio,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  refine mul_le_mul (div_le_div_iff₀ (by linarith) (by linarith) |>.mpr ?_)
    (div_le_div_iff₀ (by linarith) (by linarith) |>.mpr ?_)
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  · linarith
  linarith

theorem grow_end (hb : 10 ≤ b) (hd : 1 ≤ d) (hd' : d ≤ 3) (hx : 0 ≤ x)
    (h : 2*x ≤ b+10) : R b x (b-d) ≤ R (b+1) x (b+1-d) := by
  induction d,hd using Nat.le_induction with
  | base => rw [Nat.add_sub_cancel];exact grow_one hb hx h
  | succ d hd ih =>
    have he := ih (by omega)
    rw [show b-d=b-(d+1)+1 by omega,show b+1-d=b+1-(d+1)+1 by omega,R_succ,R_succ] at he
    apply le_of_mul_le_mul_right _ (ratio_pos (b:=b) (i:=b-(d+1)) (by omega) hx (by omega))
    exact he.trans (mul_le_mul_of_nonneg_left (from_end hb (by omega) hd' hx)
      (R_pos (by omega) hx (Nat.sub_le ..)).le)

theorem grow_tail (hb : 10 ≤ b) (hd : 1 ≤ d) (hd' : d ≤ 3) (hx : 0 ≤ x)
    (h : 2*x ≤ b+10) (hn : b ≤ n) : R b x (b-d) ≤ R n x (n-d) := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact ih.trans (grow_end (hb.trans hn) hd hd' hx
      (by linarith [show (b:ℝ) ≤ n by exact_mod_cast hn]))

theorem ratio_ref {y : ℝ} (hb : 2 ≤ b) (hx : 0 ≤ x) (hy : x ≤ y) (hi : i < b) :
    ratio b y i ≤ ratio b x i := by
  have he (k : ℝ) : ratio b k i = (k+3*b-1-i)/(k+1+i) * (((b:ℝ)-i)/(2*b-2-i)) := by
    rw [ratio];ring
  rw [he,he]
  have hk : (i:ℝ)+1 ≤ b := by exact_mod_cast hi
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith) (denom_pos hb hi).le)
  rw [div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 3*(b:ℝ)-2-2*i by linarith [nat2 hb])]

theorem R_ref {y : ℝ} (hb : 2 ≤ b) (hx : 0 ≤ x) (hy : x ≤ y) (hq : q ≤ b) :
    R b y q ≤ R b x q :=
  prod_le_prod₀ (fun _ hi => (ratio_pos hb (hx.trans hy) ((mem_range.mp hi).trans_le hq)).le)
    (fun _ hi => ratio_ref hb hx hy ((mem_range.mp hi).trans_le hq))

end OrdinaryLieb.Spectral
