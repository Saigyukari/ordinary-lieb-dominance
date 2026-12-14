module
public import OrdinaryLieb.RegularWidths

/-! Exact rational evaluation of the displayed scalar tests. No search over diagrams or matrices is used. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

def total (f : ℕ → ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => 0
  | w+1 => total f i w + f (i+w)
def product (f : ℕ → ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | w+1 => product f i w * f (i+w)

theorem cast_total (f : ℕ → ℚ) (i w : ℕ) :
    (total f i w : ℝ) = ∑ k ∈ Ico i (i+w), (f k : ℝ) := by
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [total,Rat.cast_add,ih,← Nat.add_assoc,sum_Ico_succ_top (by omega)]

theorem cast_prod (f : ℕ → ℚ) (i w : ℕ) :
    (product f i w : ℝ) = ∏ k ∈ Ico i (i+w), (f k : ℝ) := by
  induction w with
  | zero => simp [product]
  | succ w ih =>
    rw [product,Rat.cast_mul,ih,← Nat.add_assoc,prod_Ico_succ_top (by omega)]

theorem cast_range (f : ℕ → ℚ) (w : ℕ) :
    (product f 0 w : ℝ) = ∏ k ∈ range w, (f k : ℝ) := by
  simp [cast_prod]

def r (b : ℕ) (x : ℚ) (q : ℕ) :=
  product (fun i => (x+3*b-1-i)/((2:ℚ)*b-2-i)*(((b:ℚ)-i)/(x+1+i))) 0 q
def v (b q : ℕ) :=
  product (fun i => ((3:ℚ)*b-q-1-i)/(2*b-2-i)) 0 q
def a (b : ℕ) (x : ℚ) (l : ℕ) :=
  product (fun i => ((b:ℚ)-i)/(x+1+i)) 0 l
def f (q p i : ℕ) (x : ℚ) :=
  (((q:ℚ)-i+x)/((p:ℚ)-i+x)) * (((p:ℚ)-i)/((q:ℚ)-i))

theorem cast_r (b : ℕ) (x : ℚ) (q : ℕ) : (r b x q : ℝ) = R b x q := by
  rw [r,cast_range,R]
  simp [ratio]
theorem cast_v (b q : ℕ) : (v b q : ℝ) = V b q := by
  rw [v,cast_range,V]
  simp
theorem cast_a (b : ℕ) (x : ℚ) (l : ℕ) : (a b x l : ℝ) = weight b x l := by
  rw [a,cast_range,weight]
  simp
theorem cast_f (q p i : ℕ) (x : ℚ) : (f q p i x : ℝ) = factor q p i x := by
  simp [f,factor]

theorem endpoint (hr : 1 ≤ r b x q) : 1 ≤ R b x q := by
  simpa only [Rat.cast_one,cast_r] using (Rat.cast_le (K:=ℝ)).mpr hr

theorem easy (hr : 1 ≤ (1-t)*r b x q) : Easy b x t q := by
  unfold Easy
  simpa only [Rat.cast_one,Rat.cast_sub,Rat.cast_mul,cast_r] using (Rat.cast_le (K:=ℝ)).mpr hr

def binom (b q : ℕ) := b.descFactorial q / q.factorial

theorem binom_eq (b q : ℕ) : binom b q = b.choose q := (Nat.choose_eq_descFactorial_div_factorial b q).symm

end Checks

end OrdinaryLieb.Spectral
