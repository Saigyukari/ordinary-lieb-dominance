module
public import LiebFurther.ScaleProjection
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

/-! A support decomposition is an orthogonal decomposition indexed by
subsets of a finite label set. The dimension of a component is arbitrary.
Some of the components may vanish. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open scoped RealInnerProductSpace
open Finset

structure Layers (ι H : Type*) [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  part : Finset ι → H →ₗ[ℝ] H
  proj : ∀ b, Projector (part b)
  disjoint : ∀ {b t}, b ≠ t → ∀ x, part b (part t x) = 0
  resolve : ∀ x, ∑ b, part b x = x

namespace Layers
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (L : Layers ι H)

def diag (c : Finset ι → ℝ) : H →ₗ[ℝ] H := ∑ b, c b • L.part b

theorem diag_apply (c : Finset ι → ℝ) (x : H) :
    L.diag c x = ∑ b, c b • L.part b x := by
  simp only [diag,LinearMap.sum_apply,LinearMap.smul_apply]

theorem diag_symm (c : Finset ι → ℝ) (x y : H) :
    ⟪x,L.diag c y⟫ = ⟪L.diag c x,y⟫ := by
  simp only [diag_apply,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right]
  exact sum_congr rfl fun b _ => by rw [(L.proj b).symm]

theorem diag_const (a : ℝ) (x : H) : L.diag (fun _ => a) x = a • x := by
  rw [diag_apply,← Finset.smul_sum,L.resolve]

theorem part_diag (c : Finset ι → ℝ) (b : Finset ι) (x : H) :
    L.part b (L.diag c x) = c b • L.part b x := by
  rw [diag_apply,map_sum,sum_eq_single_of_mem b (mem_univ _),map_smul,(L.proj b).idem]
  intro t _ ht
  rw [map_smul,L.disjoint (Ne.symm ht),smul_zero]

theorem diag_part (c : Finset ι → ℝ) (b : Finset ι) (x : H) :
    L.diag c (L.part b x) = c b • L.part b x := by
  rw [diag_apply,sum_eq_single_of_mem b (mem_univ _),(L.proj b).idem]
  intro t _ ht
  rw [L.disjoint ht,smul_zero]

theorem diag_comp (c d : Finset ι → ℝ) (x : H) :
    L.diag c (L.diag d x) = L.diag (fun b => c b * d b) x := by
  rw [diag_apply,diag_apply L (fun b => c b * d b)]
  simp_rw [part_diag,smul_smul]

theorem diag_energy (c : Finset ι → ℝ) (x : H) :
    ⟪x,L.diag c x⟫ = ∑ b, c b * ‖L.part b x‖^2 := by
  rw [diag_apply,inner_sum]
  exact sum_congr rfl fun b _ => by rw [real_inner_smul_right,(L.proj b).energy]

theorem diag_le (c : Finset ι → ℝ) {a : ℝ} (hc : ∀ b, c b ≤ a) (x : H) :
    ⟪x,L.diag c x⟫ ≤ a * ‖x‖^2 := by
  have he : ⟪x,L.diag (fun _ => a) x⟫ = a * ‖x‖^2 := by
    rw [diag_const,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [← he,diag_energy,diag_energy]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hc b) (sq_nonneg _)

section
variable [DecidableEq ι]

/-- Retain all variables depending only on the labels of s. -/
def full (s : Finset ι) := L.diag fun b => if b ⊆ s then 1 else 0

/-- Retain the same variables up to but excluding support size d. -/
def low (d : ℕ) (s : Finset ι) := L.diag fun b => if b ⊆ s ∧ b.card < d then 1 else 0

theorem full_proj (s : Finset ι) : Projector (L.full s) where
  symm := L.diag_symm _
  idem x := by
    rw [full,diag_comp]
    congr 2
    funext b
    split <;> simp

theorem low_proj (d : ℕ) (s : Finset ι) : Projector (L.low d s) where
  symm := L.diag_symm _
  idem x := by
    rw [low,diag_comp]
    congr 2
    funext b
    split <;> simp

theorem full_inter (s t : Finset ι) (x : H) : L.full s (L.full t x) = L.full (s ∩ t) x := by
  rw [full,full,full,diag_comp]
  congr 2
  funext b
  simp only [subset_inter_iff]
  split_ifs <;> simp_all

theorem full_all (x : H) : L.full univ x = x := by
  simp [full,diag_apply,L.resolve]

end

def flow (u : ℝ) := L.diag fun b => u ^ b.card

theorem flow_symm (u : ℝ) (x y : H) : ⟪x,L.flow u y⟫ = ⟪L.flow u x,y⟫ :=
  L.diag_symm _ _ _

theorem flow_mul (u v : ℝ) (x : H) : L.flow u (L.flow v x) = L.flow (u*v) x := by
  simp only [flow,diag_comp,mul_pow]

end Layers
end ScaleFlow
