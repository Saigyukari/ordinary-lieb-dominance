module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Elementary real inner product lemmas for comparing two observations.
The ambient space can be infinite dimensional. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Projector (P : H →ₗ[ℝ] H) : Prop where
  symm : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫
  idem : ∀ x, P (P x) = P x

namespace Projector
variable {P R : H →ₗ[ℝ] H} (hp : Projector P) (hr : Projector R)
include hp

theorem energy (x : H) : ⟪x,P x⟫ = ‖P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, hp.symm (P x), hp.idem, real_inner_comm]

theorem nonneg (x : H) : 0 ≤ ⟪x,P x⟫ := (hp.energy x).symm ▸ sq_nonneg _

theorem residual_left (x y : H) : ⟪P x,y - P y⟫ = 0 := by
  rw [inner_sub_right,hp.symm (P x),hp.idem,sub_self]

theorem residual_right (x y : H) : ⟪x - P x,P y⟫ = 0 := by
  rw [real_inner_comm,hp.residual_left]

theorem norm_split (x : H) : ‖x‖^2 = ‖P x‖^2 + ‖x - P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq (x - P x),inner_sub_right,hp.residual_right,sub_zero,
    inner_sub_left,← hp.symm x x,hp.energy,real_inner_self_eq_norm_sq]
  ring

include hr

theorem reverse (h : ∀ x, P (R x) = R x) (x : H) : R (P x) = R x := by
  have ht (y : H) : ⟪y,R (P x)⟫ = ⟪y,R x⟫ := by
    rw [hr.symm,hr.symm y x,hp.symm,h]
  have he := ht (R (P x) - R x)
  rw [← sub_eq_zero,← inner_sub_right,real_inner_self_eq_norm_sq] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem difference (h : ∀ x, P (R x) = R x) : Projector (P - R) where
  symm x y := by simp only [LinearMap.sub_apply,inner_sub_right,inner_sub_left,hp.symm,hr.symm]
  idem x := by
    simp only [LinearMap.sub_apply,map_sub,hp.idem,hr.idem,h,hp.reverse hr h,sub_self,sub_zero]

theorem lower (h : ∀ x, P (R x) = R x) (x : H) : ⟪x,R x⟫ ≤ ⟪x,P x⟫ := by
  have ha := (hp.difference hr h).nonneg x
  rwa [LinearMap.sub_apply,inner_sub_right,sub_nonneg] at ha

end Projector

/-- A symmetric W with 0 ≤ W ≤ cI satisfies W² ≤ cW. -/
theorem square_bound (W : H →ₗ[ℝ] H) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ x y, ⟪x,W y⟫ = ⟪W x,y⟫)
    (hp : ∀ x, 0 ≤ ⟪x,W x⟫) (hb : ∀ x, ⟪x,W x⟫ ≤ c * ‖x‖^2) (x : H) :
    ‖W x‖^2 ≤ c * ⟪x,W x⟫ := by
  have ht (r : ℝ) : 0 ≤ r ^ 2 * ⟪x,W x⟫ - 2*r * ‖W x‖^2 + c * ‖W x‖^2 := by
    have h := hp (r • x - W x)
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,hs x (W x),real_inner_self_eq_norm_sq] at h
    linarith [hb (W x)]
  rcases hc.eq_or_lt with rfl | h
  · have hv := hb x
    linarith [ht 1]
  apply le_of_mul_le_mul_left _ h
  linarith [ht c]

end ScaleFlow
