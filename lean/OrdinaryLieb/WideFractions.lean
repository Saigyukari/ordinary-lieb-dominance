module
public import OrdinaryLieb.LastMesh

/-! Normalize the missing-column and lower-mark indices by the width. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

structure Fractions (b q l : ℕ) (x r : ℝ) extends Wide b q l where
  missing : (b:ℝ) - q = b*x
  lowerMark : (l:ℝ) = b*r

theorem Wide.frac (a : Wide b q l) :
    Fractions b q l ((b-q:ℝ)/b) ((l:ℝ)/b) := by
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr (by have := a.big;omega)
  exact ⟨a,(mul_div_cancel₀ _ hp.ne').symm,(mul_div_cancel₀ _ hp.ne').symm⟩

namespace Fractions
variable (a : Fractions b q l x r)
include a

theorem size : (68:ℝ) ≤ b := by exact_mod_cast a.big
theorem pos : (0:ℝ) < b := by linarith [a.size]
theorem x0 : 0 ≤ x := nonneg_of_mul_nonneg_right
  (a.missing ▸ (sub_nonneg.mpr (show (q:ℝ) ≤ b by exact_mod_cast a.upper))) a.pos

theorem x4 : x ≤ 0.04 := by
  apply le_of_mul_le_mul_left _ a.pos
  rw [← a.missing]
  have hv := a.lower
  unfold threshold at hv
  have ha : 24*b ≤ 25*q := by omega
  linarith [show (24:ℝ)*b ≤ 25*q by exact_mod_cast ha]

theorem r0 : 0.32 ≤ r := by
  apply le_of_mul_le_mul_left _ a.pos
  rw [← a.lowerMark]
  have he := a.mark
  unfold lowIndex at he
  have hb := a.big
  have ht : 8*b ≤ 25*l := by omega
  linarith only [show (8:ℝ)*b ≤ 25*l by exact_mod_cast ht]

theorem r4 : r ≤ 0.375 := by
  apply le_of_mul_le_mul_left _ a.pos
  rw [← a.lowerMark]
  have he := a.mark
  have ht := a.lower
  have hp := a.upper
  unfold lowIndex at he
  unfold threshold at ht
  have hm : 8*l ≤ 3*b := by omega
  linarith only [show (8:ℝ)*l ≤ 3*b by exact_mod_cast hm]

theorem qeq : (q:ℝ)/b = 1-x := by rw [div_eq_iff a.pos.ne'];linarith [a.missing]
theorem leq : (l:ℝ)/b = r := by rw [div_eq_iff a.pos.ne',mul_comm];exact a.lowerMark
theorem deq : ((b-q:ℕ):ℝ)/b = x := by rw [Nat.cast_sub a.upper,a.missing,mul_div_cancel_left₀ _ a.pos.ne']
theorem meq : ((q-l:ℕ):ℝ)/b = 1-x-r := by
  rw [Nat.cast_sub a.order.2.1.le,sub_div,a.qeq,a.leq]

theorem slack_le : (slack b l:ℝ) ≤ b*((1-r)/2) := by
  have he : 2*slack b l+l ≤ b := by
    have ht := a.upper
    have hu := a.order
    unfold slack;omega
  linarith only [a.lowerMark, show (2:ℝ)*slack b l + l ≤ b by exact_mod_cast he]

end Fractions

end OrdinaryLieb.Spectral
