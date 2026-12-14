module
public import LiebFurther.ScaleClosure

/-! A two-dimensional real Hilbert space suffices for sharp examples.
The real axis has support s and the imaginary axis full support. -/

@[expose] public section
noncomputable section
namespace ScaleFlow.Plane
open scoped RealInnerProductSpace
open Finset Complex

def axis : ℂ →ₗ[ℝ] ℂ := reLm.smulRight 1
def other : ℂ →ₗ[ℝ] ℂ := imLm.smulRight I
def mid : ℂ →ₗ[ℝ] ℂ := ((1/2:ℝ) • (reLm + imLm)).smulRight (1+I)

theorem axis_apply (z : ℂ) : axis z = (z.re : ℂ) := by simp [axis,real_smul]
theorem other_apply (z : ℂ) : other z = (z.im : ℂ)*I := by simp [other,real_smul]
theorem mid_apply (z : ℂ) : mid z = (((z.re + z.im)/2:ℝ):ℂ)*(1+I) := by
  simp [mid,real_smul]
  ring

theorem zero_projector : Projector (0 : ℂ →ₗ[ℝ] ℂ) where
  symm x y := by simp
  idem x := by simp

theorem axis_projector : Projector axis where
  symm x y := by simp [axis_apply,Complex.mul_re]
  idem x := by simp [axis_apply]

theorem other_projector : Projector other where
  symm x y := by simp [other_apply,Complex.mul_re]
  idem x := by simp [other_apply]

theorem mid_projector : Projector mid where
  symm x y := by
    have e (a b : ℂ) : ⟪a,b⟫ = b.re * a.re + b.im * a.im := by simp [Complex.mul_re]
    rw [e,e,mid_apply,mid_apply]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  idem x := by simp [mid_apply,Complex.mul_re,Complex.mul_im]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι} (hs : s ≠ univ)

def two (s b : Finset ι) : ℂ →ₗ[ℝ] ℂ :=
  if b = s then axis else if b = univ then other else 0

def space (hs : s ≠ univ) : Layers ι ℂ where
  part := two s
  proj b := by
    unfold two
    split_ifs
    · exact axis_projector
    · exact other_projector
    · exact zero_projector
  disjoint := by
    intro b t h x
    unfold two
    split_ifs <;> simp_all [axis_apply,other_apply]
  resolve x := by
    have h (b : Finset ι) : two s b x =
        (if b = s then axis x else 0) + (if b = univ then other x else 0) := by
      by_cases hb : b = s
      · subst b; simp [two,hs]
      by_cases ht : b = univ <;> simp [hb,ht,two,Ne.symm hs]
    simp_rw [h]
    simp [sum_add_distrib,axis_apply,other_apply]

theorem space_flow (u : ℝ) (x : ℂ) :
    (space hs).flow u x = u^s.card • axis x + u^(Fintype.card ι) • other x := by
  rw [Layers.flow,Layers.diag_apply]
  have h (b : Finset ι) : u^b.card • (space hs).part b x =
      (if b = s then u^s.card • axis x else 0) +
      (if b = univ then u^(Fintype.card ι) • other x else 0) := by
    by_cases hb : b = s
    · subst b; simp [space,two,hs]
    by_cases ht : b = univ <;> simp [space,two,hb,ht,Ne.symm hs]
  simp_rw [h]
  simp [sum_add_distrib]

def onlyTop (hs : s ≠ univ) {P : ℂ →ₗ[ℝ] ℂ} (hp : Projector P) : Observation (space hs) where
  R b := if b = univ then P else 0
  proj b := by split; exact hp; exact zero_projector
  local_data b x := by
    split
    next hb => rw [hb,Layers.full_all]
    simp
  available b x := by
    by_cases hb : b = univ <;> simp [hb,hp.idem]

variable {P : ℂ →ₗ[ℝ] ℂ} (hp : Projector P)

theorem visible : (onlyTop hs hp).Visible s.card := by
  intro t x
  have ht : (space hs).low s.card t x = 0 := by
    rw [Layers.low,Layers.diag_apply]
    apply sum_eq_zero
    intro b _
    by_cases hb : b.card < s.card
    · have hn := hb.trans_le (card_le_univ s)
      have hne : b ≠ univ := fun e => by simp [e] at hn
      simp [space,two,show b ≠ s from fun e => by simp [e] at hb,hne]
    simp [hb]
  rw [ht,map_zero]

theorem onlyTop_shrink (u : ℝ) (x : ℂ) :
    (onlyTop hs hp).shrink u x = u^(Fintype.card ι) • P x := by
  rw [Observation.shrink,Observation.small,mix_apply,sum_eq_single_of_mem univ (mem_univ _)]
  · simp [onlyTop,toss_top]
  intro b _ hb
  simp [onlyTop,hb]

theorem onlyTop_growth (u : ℝ) (x : ℂ) :
    (onlyTop hs hp).growth u x =
    P (u^s.card • axis x + u^(Fintype.card ι) • other x) := by
  rw [Observation.growth_eq,space_flow]
  simp [Observation.E,onlyTop]

theorem onlyTop_E (x : ℂ) : (onlyTop hs hp).E x = P x := by
  simp [Observation.E,onlyTop]

def z : ℂ := 1+I

theorem mid_z : mid z = z := by simp [z,mid_apply]

theorem mid_eigen (u : ℝ) : (onlyTop hs mid_projector).growth u z =
    ((u^s.card + u^(Fintype.card ι))/2) • z := by
  rw [onlyTop_growth]
  simp [z,mid_apply,axis_apply,other_apply,real_smul,-Complex.ofReal_pow,mul_add]

theorem mid_vector (u v : ℝ) :
    (onlyTop hs mid_projector).growth (u*v) z -
    (onlyTop hs mid_projector).growth u ((onlyTop hs mid_projector).growth v z) =
    ((u^s.card-u^(Fintype.card ι)) * (v^s.card-v^(Fintype.card ι))/4) • z := by
  rw [mid_eigen,mid_eigen,map_smul,mid_eigen,smul_smul,← sub_smul,mul_pow,mul_pow]
  congr 1
  ring

theorem mixed_exact {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ‖(onlyTop hs mid_projector).growth (u*v) z -
      (onlyTop hs mid_projector).growth u ((onlyTop hs mid_projector).growth v z)‖ =
    (u^s.card-u^(Fintype.card ι)) * (v^s.card-v^(Fintype.card ι))/4 * ‖z‖ := by
  have h := div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hu hu' (card_le_univ s)))
    (sub_nonneg.mpr (pow_le_pow_of_le_one hv hv' (card_le_univ s)))) (by norm_num : (0:ℝ) ≤ 4)
  rw [mid_vector,norm_smul,Real.norm_eq_abs,abs_of_nonneg h]

theorem mid_gap (u : ℝ) :
    (onlyTop hs mid_projector).gap u z = ((u^s.card-u^(Fintype.card ι))/2) • z := by
  change (onlyTop hs mid_projector).growth u z - (onlyTop hs mid_projector).shrink u z = _
  rw [mid_eigen,onlyTop_shrink,mid_z,← sub_smul]
  congr 1
  ring

theorem defect_exact (u : ℝ) :
    ⟪z,(onlyTop hs mid_projector).growth (u*u) z -
      (onlyTop hs mid_projector).growth u ((onlyTop hs mid_projector).growth u z)⟫ =
      (u^s.card-u^(Fintype.card ι)) * ⟪z,(onlyTop hs mid_projector).gap u z⟫ -
        ‖(onlyTop hs mid_projector).gap u z‖^2 := by
  rw [mid_vector,mid_gap,← real_inner_self_eq_norm_sq,real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right]
  ring

theorem axis_growth (u : ℝ) (x : ℂ) :
    (onlyTop hs axis_projector).growth u x = u^s.card • axis x := by
  rw [onlyTop_growth,map_add,map_smul,map_smul,axis_projector.idem]
  simp [axis_apply,other_apply]

theorem axis_composes (u v : ℝ) (x : ℂ) :
    (onlyTop hs axis_projector).growth (u*v) x =
    (onlyTop hs axis_projector).growth u ((onlyTop hs axis_projector).growth v x) := by
  rw [axis_growth,axis_growth,axis_growth,map_smul,axis_projector.idem,smul_smul,mul_pow]

theorem axis_disagrees {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (onlyTop hs axis_projector).growth u 1 ≠ (onlyTop hs axis_projector).shrink u 1 := by
  have hlt : s.card < Fintype.card ι := by
    rw [← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,hs⟩)
  rw [axis_growth,onlyTop_shrink]
  simpa [axis_apply,real_smul,-Complex.ofReal_pow] using ((pow_right_strictAnti₀ hu hu') hlt).ne'

end ScaleFlow.Plane
