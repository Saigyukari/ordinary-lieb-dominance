module
public import OrdinaryLieb.Margin1
public import OrdinaryLieb.Margin2
public import OrdinaryLieb.Margin3
public import OrdinaryLieb.Margin4

/-! A single centered quadratic certificate covers the whole box, including z = 0. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)
def quadratic (X R Z : ℝ) :=
   - 1.169426*X^2 - 0.129988*X*R - 0.31176*X*Z - 0.003472*X - 2.09652525*R^2 + 0.435156*R*Z + 0.014811*R + 0.174807*Z^2 - 0.003684*Z + 0.00725991

set_option maxHeartbeats 1000000 in
theorem margin_lower (h₁ : 0 ≤ x) (h₂ : x ≤ 0.04) (h₃ : 0.32 ≤ r) (h₄ : r ≤ 0.375)
    (h₅ : 0 ≤ z) (h₆ : z ≤ 0.37) :
    quadratic (x-0.02) (r-0.35) (z-0.1) ≤ margin x r z := by
  rw [margin_eq]
  have he := part1_le h₁ h₂ h₃ h₄ h₅ h₆
  unfold collected quadratic
  have ha := part2_le h₁ h₂ h₃ h₄ h₅ h₆
  have hb := part3_le h₁ h₂ h₃ h₄ h₅ h₆
  have hc := part4_le h₁ h₂ h₃ h₄ h₅ h₆
  unfold part1 at he
  unfold part2 at ha
  unfold part3 at hb
  unfold part4 at hc
  linarith only [he,ha,hb,hc]

theorem quadratic_positive (X R Z : ℝ) (hx : -0.02 ≤ X) (hx' : X ≤ 0.02)
    (hr : -0.03 ≤ R) (hr' : R ≤ 0.03) :
    0.003 ≤ quadratic X R Z := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  have h2 := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')
  unfold quadratic
  linarith only [h1,h2,hx',hr,sq_nonneg (X-R),sq_nonneg (0.4*Z-0.7794*X),
    sq_nonneg (0.4*Z+1.08789*R),sq_nonneg (Z - 0.003684/(2*0.014807))]

theorem entropy_gap : Gap := by
  intro x r z h₁ h₂ h₃ h₄ h₅ h₆
  exact le_trans (by norm_num : (0:ℝ) ≤ 0.003) ((quadratic_positive _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith)).trans
      (margin_lower h₁ h₂ h₃ h₄ h₅ h₆))

end OrdinaryLieb.Spectral
