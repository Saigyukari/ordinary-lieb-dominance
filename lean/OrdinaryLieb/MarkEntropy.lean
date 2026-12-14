module
public import OrdinaryLieb.WideFractions

/-! The entropy of the binomial coefficient and the lower-mark reference weight. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def entropy (x : ℝ) := -ent x - ent (1-x)
def markRate (r : ℝ) := ent 0.37-ent (0.37+r)-ent (1-r)

theorem Fractions.choose_le (a : Fractions b q l x r) :
    log (b.choose q:ℝ) ≤ b * entropy x := by
  rcases a.x0.eq_or_lt with hx|hx
  · have hh := a.missing
    rw [← hx,mul_zero] at hh
    have he : b=q := by exact_mod_cast sub_eq_zero.mp hh
    rw [he,Nat.choose_self,← hx]
    simp [entropy,ent]
  have hp : 0 < 1-x := by linarith [a.x4]
  have h := single_le_sum (s:=range (b+1))
    (f:=fun j => (1-x)^j * x^(b-j) * (b.choose j:ℝ))
    (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le a.upper))
  rw [← add_pow,sub_add_cancel,one_pow] at h
  have hv : (0:ℝ) < b.choose q := Nat.cast_pos.mpr (Nat.choose_pos a.upper)
  have he := log_nonpos (by positivity) h
  rw [log_mul (by positivity) hv.ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_sub a.upper] at he
  unfold entropy ent
  linarith only [he,congrArg (· * log x) a.missing,congrArg (· * log (1-x)) a.missing]

theorem mark_deriv (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt markRate (log ((1-x)/(0.37+x))) x := by
  have hi := hasDerivAt_id' x
  have hl := (ent_deriv (show 0 < 0.37+x by linarith)).comp x (hi.const_add 0.37)
  have hr := (ent_deriv (sub_pos.mpr hu)).comp x (hi.const_sub 1)
  rw [log_div (by linarith) (by linarith)]
  convert (hl.const_sub (ent 0.37)).sub hr using 1
  · rfl
  ring

theorem Fractions.weight_lower (a : Fractions b q l x r) :
    b * markRate r ≤ log (weight b (wideRef b) l) := by
  have hl := a.order.2.1.le.trans a.upper
  have hu : (l:ℝ)/b < 1 := by rw [a.leq];linarith [a.r4]
  have ht := a.size
  have hp := a.pos
  have hz : markRate 0 = 0 := by norm_num [markRate,ent]
  rw [← sub_zero (markRate _),← hz,← a.leq]
  refine log_mesh_range markRate (fun y => log ((1-y)/(0.37+y))) _ hp ?_
    (fun _ h => mark_deriv h.1 (h.2.trans_lt hu)) ?_ ?_
  · intro i hi
    have ha : (i:ℝ) < b := by exact_mod_cast hi.trans_le hl
    have hr := ref_nonneg a.big
    exact div_pos (by linarith) (by positivity)
  · intro i hi
    have ha : (i:ℝ) < b := by exact_mod_cast hi.trans_le hl
    have hn := Nat.cast_nonneg (α:=ℝ) i
    rw [show (1-(i:ℝ)/b)/(0.37+i/b)=(b-i)/(0.37*b+i) by field_simp]
    apply log_le_log (div_pos (by linarith) (by linarith))
    unfold wideRef
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  intro v hv y hy he
  have h : y < 1 := hy.2.trans_lt hu
  exact log_le_log (div_pos (by linarith) (by linarith [hy.1]))
    (div_le_div₀ (by linarith) (by linarith) (by linarith [hv.1]) (by linarith))

end OrdinaryLieb.Spectral
