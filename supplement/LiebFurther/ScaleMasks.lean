module
public import LiebFurther.ScaleSupport

/-! An arbitrary law of retained labels. The only spectral information
needed is the chance of containing a prescribed set. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open scoped RealInnerProductSpace
open Finset
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def mix (p : Finset ι → ℝ) (P : Finset ι → H →ₗ[ℝ] H) := ∑ s, p s • P s

theorem mix_apply (p : Finset ι → ℝ) (P : Finset ι → H →ₗ[ℝ] H) (x : H) :
    mix p P x = ∑ s, p s • P s x := by
  simp only [mix,LinearMap.sum_apply,LinearMap.smul_apply]

theorem mix_symm (p : Finset ι → ℝ) (P : Finset ι → H →ₗ[ℝ] H)
    (h : ∀ s, Projector (P s)) (x y : H) : ⟪x,mix p P y⟫ = ⟪mix p P x,y⟫ := by
  rw [mix_apply,mix_apply,inner_sum,sum_inner]
  exact sum_congr rfl fun s _ => by rw [real_inner_smul_left,real_inner_smul_right,(h s).symm]

theorem mix_quad (p : Finset ι → ℝ) (P : Finset ι → H →ₗ[ℝ] H) (x : H) :
    ⟪x,mix p P x⟫ = ∑ s, p s * ⟪x,P s x⟫ := by
  simp only [mix_apply,inner_sum,real_inner_smul_right]

variable [DecidableEq ι]

def cover (p : Finset ι → ℝ) (b : Finset ι) := ∑ s, if b ⊆ s then p s else 0

def proper (p : Finset ι → ℝ) (s : Finset ι) := if s = univ then 0 else p s

theorem cover_proper (p : Finset ι → ℝ) (b : Finset ι) :
    cover (proper p) b = cover p b - p univ := by
  rw [eq_sub_iff_add_eq,cover,cover,← sum_erase_add _ _ (mem_univ univ),
    ← sum_erase_add _ (fun s => if b ⊆ s then p s else 0) (mem_univ univ)]
  simp only [subset_univ,ite_true,proper,add_zero]
  congr 1
  exact sum_congr rfl fun s hs => by rw [ite_eq_right (mem_erase.mp hs).1]

namespace Layers
variable (L : Layers ι H)

theorem mix_full (p : Finset ι → ℝ) : mix p L.full = L.diag (cover p) := by
  apply LinearMap.ext
  intro x
  simp only [mix_apply,full,diag_apply,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [cover,Finset.sum_smul]

theorem mix_high (p : Finset ι → ℝ) (d : ℕ) :
    mix p (fun s => L.full s - L.low d s) =
    L.diag (fun b => if b.card < d then 0 else cover p b) := by
  apply LinearMap.ext
  intro x
  simp only [mix_apply,LinearMap.sub_apply,low,full,diag_apply,← sum_sub_distrib,
    Finset.smul_sum,smul_sub,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hb : b.card < d <;> simp [hb,cover,Finset.sum_smul]

theorem mix_high_le {p : Finset ι → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ c) (x : H) :
    ⟪x,mix (proper p) (fun s => L.full s - L.low d s) x⟫ ≤ c * ‖x‖^2 := by
  rw [mix_high]
  apply L.diag_le
  intro b
  split
  · exact hc
  next h' => rw [cover_proper]; exact h b (le_of_not_gt h')

end Layers
end ScaleFlow
