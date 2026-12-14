module
public import OrdinaryLieb.WidthPropagation

/-! Uniform lower bounds for the second Newton endpoint at general and half height. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem R_two (hb : 2 ≤ b) (hx : 0 ≤ x) :
    R b x 2 = (x+3*b-1)*(x+3*b-2)*b / (2*(2*b-3)*(x+1)*(x+2)) := by
  have ha := nat2 hb
  rw [R_succ,R_succ,R_zero,ratio,ratio]
  push_cast
  have h₁ : (0:ℝ) < 2*b-2 := by linarith
  have h₂ : (0:ℝ) < 2*b-2-1 := by linarith
  have h₃ : (0:ℝ) < 2*b-3 := by linarith
  simp only [sub_zero,add_zero]
  rw [one_mul,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h₁.ne' (by positivity))
      (mul_ne_zero h₂.ne' (by positivity))) (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) h₃.ne') (by positivity)) (by positivity))]
  ring

theorem four_lower (a : Bounds b x μ) : 4 ≤ R b x 2 := by
  have hb := nat2 a.size
  refine le_trans ?_ (R_ref a.size a.nonneg (show x ≤ (b:ℝ)-2 by linarith [a.le]) a.size)
  rw [R_two a.size (by linarith)]
  have ha : 0 < (b:ℝ)-2+1 := by linarith
  have hc : 0 < (2:ℝ)*b-3 := by linarith
  rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) hc) ha) (by linarith))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg (α:=ℝ) b),hb]

theorem ten_lower (a : Bounds b x μ) (hx : 2*(x+2) ≤ b) : 10 ≤ R b x 2 := by
  have hb : (4:ℝ) ≤ b := by linarith [a.nonneg]
  refine le_trans ?_ (R_ref a.size a.nonneg (show x ≤ (b:ℝ)/2-2 by linarith) a.size)
  rw [R_two a.size (by linarith)]
  have ha : 0 < (b:ℝ)/2-2+1 := by linarith
  have hc : 0 < (2:ℝ)*b-3 := by linarith
  rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) hc) ha) (by linarith))]
  have hd : (0:ℝ) ≤ b^3 := by positivity
  nlinarith only [hd,mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg (α:=ℝ) b),hb]

theorem easy_two (a : Bounds b x μ)
    (ht : t ≤ 3/4 ∨ t ≤ 9/10 ∧ 2*(x+2) ≤ b) : Easy b x t 2 := by
  unfold Easy
  rcases ht with ht|⟨ht,hx⟩
  · nlinarith [four_lower a]
  nlinarith [ten_lower a hx]

theorem endpoint_uniform (he : Even q) (hq : q ≤ b) (hs : b ≤ q+1)
    (hr : 1 ≤ R b x q) : Uniform b x :=
  fun _ _ a => no_marks a hq hs he hr

theorem endpoint_from (hb : 10 ≤ b) (hx : 0 ≤ x) (hh : 2*x ≤ b+10)
    (hr : 1 ≤ R b x (b-1)) (hn : b ≤ n) (he : Even (n-1)) : Uniform n x :=
  endpoint_uniform he (by omega) (by omega)
    (hr.trans (grow_tail hb (by decide) (by decide) hx hh hn))

end OrdinaryLieb.Spectral
