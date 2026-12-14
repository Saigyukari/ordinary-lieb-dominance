module
public import LiebFurther.ScaleThinning

/-! Test exact composition at all scales by testing one interior scale.
The one-scale test must hold for every observable. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open scoped RealInnerProductSpace
open Finset
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : Layers ι H} {u : ℝ}

theorem inner_ext {x y : H} (he : ∀ z, ⟪z,x⟫ = ⟪z,y⟫) : x = y := by
  have h := he (x-y)
  rw [← sub_eq_zero,← inner_sub_right,real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

theorem Projector.reduce {E : H →ₗ[ℝ] H} (hp : Projector E)
    {M : H →ₗ[ℝ] H} (hs : ∀ x y, ⟪x,M y⟫ = ⟪M x,y⟫)
    (hi : ∀ x, E x = x → E (M x) = M x) (x : H) : E (M x) = M (E x) := by
  apply inner_ext
  intro z
  rw [hp.symm,hs,← hi (E z) (hp.idem z),← hp.symm (M (E z))]
  rw [← hs (E z),← hp.symm z,hi (E x) (hp.idem x)]

namespace Layers

theorem layer_ext {x y : H} (L : Layers ι H) (he : ∀ b, L.part b x = L.part b y) : x = y := by
  rw [← L.resolve x,← L.resolve y]
  exact sum_congr rfl fun b _ => he b

/-- One spectrum separates different support sizes. -/
theorem no_mixing (M : H →ₗ[ℝ] H) (hu : 0 < u) (hu' : u < 1)
    (he : ∀ x, M (L.flow u x) = L.flow u (M x)) {b t : Finset ι}
    (h : b.card ≠ t.card) (x : H) : L.part b (M (L.part t x)) = 0 := by
  have hh := congrArg (L.part b) (he (L.part t x))
  simp only [flow,diag_part,part_diag,map_smul] at hh
  have hne : u ^ t.card - u ^ b.card ≠ 0 :=
    sub_ne_zero.mpr (fun eq => h ((pow_right_strictAnti₀ hu hu').injective eq.symm))
  exact (smul_eq_zero.mp (by rw [sub_smul,hh,sub_self] :
    (u ^ t.card - u ^ b.card) • L.part b (M (L.part t x)) = 0)).resolve_left hne

theorem all_scales (M : H →ₗ[ℝ] H) (hu : 0 < u) (hu' : u < 1)
    (he : ∀ x, M (L.flow u x) = L.flow u (M x)) (v : ℝ) (x : H) :
    M (L.flow v x) = L.flow v (M x) := by
  have h (t : Finset ι) : M (L.flow v (L.part t x)) = L.flow v (M (L.part t x)) := by
    apply L.layer_ext
    intro b
    simp only [flow,diag_part,map_smul,part_diag]
    by_cases hb : b.card = t.card
    · rw [hb]
    rw [no_mixing M hu hu' he hb,smul_zero,smul_zero]
  rw [← L.resolve x]
  simp only [map_sum]
  exact sum_congr rfl fun t _ => h t

end Layers

namespace Observation
variable [DecidableEq ι] (O : Observation L)

theorem missing_test (u : ℝ) {x : H} (hx : O.E x = x) :
    ⟪x,O.growth (u*u) x - O.growth u (O.growth u x)⟫ = 0 ↔
    O.E (L.flow u x) = L.flow u x := by
  rw [growth,growth,O.diagonal_defect (toss_product u u) hx,missing,LinearMap.sub_apply,
    big,LinearMap.comp_apply,toss_flow,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm]

theorem composition_iff (hu : 0 < u) (hu' : u < 1) :
    (∀ x, O.E x = x → ⟪x,O.growth (u*u) x - O.growth u (O.growth u x)⟫ = 0) ↔
    (∀ v w : ℝ, ∀ x, O.E x = x → O.growth (v*w) x = O.growth v (O.growth w x)) := by
  constructor
  · intro ht v w x hx
    have he := O.E_proj.reduce (L.flow_symm u) (fun z hz => (O.missing_test u hz).mp (ht z hz))
    have hw := Layers.all_scales O.E hu hu' he w x
    rw [hx] at hw
    rw [growth_eq,growth_eq,growth_eq,hw,L.flow_mul]
  intro ht x hx
  rw [ht u u x hx,sub_self,inner_zero_right]

theorem agreement_implies_composition (hu : 0 < u) (hu' : u < 1)
    (h : ∀ x, O.E x = x → ⟪x,O.gap u x⟫ = 0) (v w : ℝ) (x : H) (hx : O.E x = x) :
    O.growth (v*w) x = O.growth v (O.growth w x) := by
  have hc := (O.conditional_test hu hu' hx).mp (h x hx)
  have hw := O.complete_data hc (toss w)
  rw [toss_flow] at hw
  have he : O.E (L.flow w x) = L.flow w x := by rw [hw,O.small_visible]
  rw [growth_eq,growth_eq,growth_eq,he,L.flow_mul]

end Observation
end ScaleFlow
