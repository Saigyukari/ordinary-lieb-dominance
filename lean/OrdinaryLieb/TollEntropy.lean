module
public import OrdinaryLieb.CrossPrimitive

/-! The two cost products are right sums on neighboring intervals. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def costRate (x r z : ℝ) :=
  arc ((1-r)/2) 0.37 (1-2*x) (1-x) + arc ((1-r)/2) z r (1-2*x)

theorem Fractions.toll_upper (a : Fractions b q l x r) (hi : i < q)
    (hy : 0 ≤ y) (hu : y ≤ b*u) :
    toll b q l y i ≤ cross (1-x-i/b) ((1-r)/2) u := by
  have hp := a.pos
  rw [toll,upper,factor_cross hi hy,← cross_scale hp (1-x-i/b)]
  have he : (b:ℝ)*(1-x-i/b) = payBase q i := by
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',payBase];linarith [a.missing]
  rw [he]
  exact cross_le (payBase_pos hi) (by positivity) hy a.slack_le hu

theorem Fractions.head_upper (a : Fractions b q l x r) :
    log (∏ i ∈ range (b-q), toll b q l (wideRef b) i) ≤
      b * arc ((1-r)/2) 0.37 (1-2*x) (1-x) := by
  have hr := ref_nonneg a.big
  have ht : b-q ≤ q := a.order.2.2.le.trans (Nat.sub_le _ _)
  have hu : ((b-q:ℕ):ℝ)/b < 1-x := by rw [a.deq];linarith [a.x4]
  have he := log_descending (f:=toll b q l (wideRef b)) a.pos (Nat.zero_le _) hu
    (show 0 ≤ (1-r)/2 by linarith [a.r4]) (show 0 ≤ (0.37:ℝ) by norm_num)
    (fun i h => toll_pos ((mem_Ico.mp h).2.trans_le ht) hr _ _)
    (fun i h => a.toll_upper ((mem_Ico.mp h).2.trans_le ht) hr (by unfold wideRef;linarith))
  rw [Nat.cast_zero,zero_div,sub_zero,a.deq,show 1-x-x = 1-2*x by ring,Nat.Ico_zero_eq_range] at he
  exact he

theorem Fractions.tail_upper (a : Fractions b q l x r) (hz : 0 ≤ z) :
    log (∏ i ∈ overlap b q l, toll b q l (b*z) i) ≤
      b * arc ((1-r)/2) z r (1-2*x) := by
  have hp := a.pos
  have hu : ((q-l:ℕ):ℝ)/b < 1-x := by rw [a.meq];linarith [a.r0]
  have he := log_descending (f:=toll b q l (b*z)) a.pos a.order.2.2.le hu
    (show 0 ≤ (1-r)/2 by linarith [a.r4]) hz
    (fun i h => toll_pos (in_range h) (by positivity) _ _)
    (fun i h => a.toll_upper (in_range h) (by positivity) le_rfl)
  rw [a.deq,a.meq,show 1-x-x = 1-2*x by ring,sub_sub_cancel] at he
  exact he

theorem Fractions.cost_upper (a : Fractions b q l x r) (hz : 0 ≤ z) :
    log (profileCost b q l (wideRef b) (b*z)) ≤ b * costRate x r z := by
  have hp := a.pos
  have ht : b-q ≤ q := a.order.2.2.le.trans (Nat.sub_le _ _)
  rw [profileCost,costRate,mul_add,log_mul
    (prod_pos fun i hi => toll_pos ((mem_range.mp hi).trans_le ht) (ref_nonneg a.big) _ _).ne'
    (prod_pos fun i hi => toll_pos (in_range hi) (by positivity) _ _).ne']
  exact add_le_add a.head_upper (a.tail_upper hz)

end OrdinaryLieb.Spectral
