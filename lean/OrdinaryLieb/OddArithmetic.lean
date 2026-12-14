module
public import OrdinaryLieb.PriceArithmetic
public import OrdinaryLieb.OddReadout

/-! Convert both inequalities for the retained odd row into exact rational sums. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d w : ℕ} {x t y : ℚ}


namespace Checks

def descent (u : ℚ) (n : ℕ) := product (fun i => u-i) 0 n
def coeff (b q l : ℕ) :=
  ((b:ℚ)-l) * (descent q (q-l) * descent (2*b) l) / descent (2*b-2) q
def debit (b q : ℕ) (x t : ℚ) (l : ℕ) := t * a b x l * coeff b q l
def c (b : ℕ) (x : ℚ) := (x+3*b-1)/(b+x+1)
def grad (b q : ℕ) (x t y : ℚ) (l : ℕ) := credit b q l x t y * k b q l y / g b q l x 0
def line (b q : ℕ) (x t y : ℚ) (l : ℕ) := credit b q l x t y * (1+y*k b q l y)

theorem cast_descent (u : ℚ) (n : ℕ) : (descent u n : ℝ) = falling u n := by
  rw [descent,cast_range]
  simp [falling]

theorem cast_debit (b q : ℕ) (x t : ℚ) (l : ℕ) :
    (debit b q x t l : ℝ) = t * weight b x l * maxRead b q l := by
  simp only [debit,coeff,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,
    Rat.cast_ofNat,cast_a,cast_descent,maxRead]

theorem cast_c (b : ℕ) (x : ℚ) : (c b x : ℝ) = cap b x := by simp [c,cap]

theorem cast_grad (hd : b-q ≤ q-l) (x t y : ℚ) :
    (grad b q x t y l : ℝ) = charge b q l x t y := by
  simp only [grad,Rat.cast_div,Rat.cast_mul,cast_credit hd,cast_k hd,cast_g hd,Rat.cast_zero,charge]

theorem cast_line (hd : b-q ≤ q-l) (x t y : ℚ) :
    (line b q x t y l : ℝ) = intercept b q l x t y := by
  simp only [line,Rat.cast_add,Rat.cast_mul,cast_credit hd,cast_k hd,Rat.cast_one,intercept]

theorem residual (hb : b=q+1) (he : Even q) (hw : 1 < q-w)
    (ht : 0 ≤ t) (ht' : t ≤ 3/4) (hy : 0 ≤ y) (hr : 1 ≤ (1-t)*r b x (q-2))
    (h₁ : total (grad b q x t y) 1 w ≤ r b x q - c b x * total (debit b q x t) 1 w)
    (h₂ : 1 ≤ r b x q - total (debit b q x t) 1 w + total (line b q x t y) 1 w) : Uniform b x := by
  have hd (l : ℕ) (hl : l ∈ Ico 1 (1+w)) : b-q ≤ q-l := by have := mem_Ico.mp hl;omega
  refine odd_width (w:=w) (y:=y) hb he hw (by exact_mod_cast ht)
    (by simpa using (Rat.cast_le (K:=ℝ)).mpr ht') (by exact_mod_cast hy) (easy hr) ?_ ?_
  · have h := cast_total_le (fun l hl => cast_grad (hd l hl) x t y) h₁
    simpa only [Rat.cast_sub,cast_r,Rat.cast_mul,cast_c,cast_total,cast_debit] using h
  have h := (Rat.cast_le (K:=ℝ)).mpr h₂
  rw [Rat.cast_one,Rat.cast_add,Rat.cast_sub,cast_r,cast_total,cast_total,
    sum_congr rfl (fun l hl => cast_line (hd l hl) x t y)] at h
  simpa only [cast_debit] using h

end Checks

end OrdinaryLieb.Spectral
