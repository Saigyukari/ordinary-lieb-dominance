module
public import OrdinaryLieb.MarkEntropy

/-! The top Newton coefficient supplies another entropy term, even after dividing by the alternating value. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def vRate (x : ℝ) := inc (1+x) 2 x
def vPart (x y : ℝ) := start x (1+x+y)

theorem v_deriv (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (vPart x) (log (bump (1+x+y) x)) y := by
  have hp : 0 < 1+x+y := by linarith
  rw [bump_eq hp]
  have h := (start_deriv hp (add_pos_of_pos_of_nonneg hp hx)).comp y
    ((hasDerivAt_id' y).const_add (1+x))
  rw [mul_one] at h; exact h

theorem V_reflect (q b : ℕ) :
    V b q = ∏ i ∈ range q, (((3:ℝ)*b-2*q+i)/(2*b-q-1+i)) := by
  rw [V,← prod_range_reflect _ q]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  congr 1 <;> ring

theorem Fractions.v_lower (a : Fractions b q l x r) :
    b * vRate x ≤ log (V b q) := by
  have hh : vRate x = vPart x ((q:ℝ)/b) - vPart x 0 := by
    rw [vRate,inc,vPart,vPart,a.qeq,add_zero,show (1:ℝ)+x+(1-x)=2 by ring]
  have hx := a.x0
  have hu := a.upper
  have hq : (q:ℝ) ≤ b := by exact_mod_cast hu
  have hp := a.pos
  have hb := a.size
  rw [hh,V_reflect q b]
  refine log_mesh_range (vPart x) (fun y => log (bump (1+x+y) x)) _ hp ?_
    (fun _ hy => v_deriv hx hy.1) ?_ ?_
  · intro i _
    have hi := Nat.cast_nonneg (α:=ℝ) i
    exact div_pos (by linarith) (by linarith)
  · intro i _
    have hi := Nat.cast_nonneg (α:=ℝ) i
    have hl : bump (1+x+i/b) x = (3*b-2*q+i)/(2*b-q+i) := by
      rw [bump_eq (by positivity),← mul_div_mul_left _ _ hp.ne']
      congr 1 <;> rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne'] <;> linarith [a.missing]
    rw [hl]
    exact log_le_log (div_pos (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
  intro t ht u hu he
  exact log_le_log (bump_pos (by linarith [hu.1]) hx)
    (bump_le (by linarith [ht.1]) (by linarith) hx)

end OrdinaryLieb.Spectral
