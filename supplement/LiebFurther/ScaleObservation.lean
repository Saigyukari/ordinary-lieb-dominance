module
public import LiebFurther.ScaleMasks

/-! Compare first observing the full retained variables with keeping
only the observations available on the retained labels. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open scoped RealInnerProductSpace
open Finset
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

structure Observation (L : Layers ι H) where
  R : Finset ι → H →ₗ[ℝ] H
  proj : ∀ s, Projector (R s)
  local_data : ∀ s x, L.full s (R s x) = R s x
  available : ∀ s x, R univ (R s x) = R s x

namespace Observation
variable {L : Layers ι H} (O : Observation L)

/-- All the components on fewer than d retained labels are visible. -/
def Visible (d : ℕ) := ∀ s x, O.R s (L.low d s x) = L.low d s x

def E := O.R univ

def big (p : Finset ι → ℝ) := O.E.comp (mix p L.full)
def small (p : Finset ι → ℝ) := mix p O.R
def diff (p : Finset ι → ℝ) := O.big p - O.small p
def missing (p : Finset ι → ℝ) := mix p L.full - O.big p

theorem E_proj : Projector O.E := O.proj _

theorem small_visible (p : Finset ι → ℝ) (x : H) :
    O.E (O.small p x) = O.small p x := by
  rw [small,mix_apply,map_sum]
  exact sum_congr rfl fun s _ => by rw [map_smul]; exact congrArg (p s • ·) (O.available s x)

theorem diff_visible (p : Finset ι → ℝ) (x : H) : O.E (O.diff p x) = O.diff p x := by
  rw [diff,LinearMap.sub_apply,map_sub,O.small_visible,big,LinearMap.comp_apply,O.E_proj.idem]

def remainder (s : Finset ι) := L.full s - O.R s

theorem remainder_proj (s : Finset ι) : Projector (O.remainder s) :=
  (L.full_proj _).difference (O.proj _) (O.local_data s)

theorem diff_energy (p : Finset ι → ℝ) {x : H} (hx : O.E x = x) :
    ⟪x,O.diff p x⟫ = ∑ s, p s * ‖L.full s x - O.R s x‖^2 := by
  rw [diff,LinearMap.sub_apply,big,small,LinearMap.comp_apply,inner_sub_right,O.E_proj.symm,
    hx,mix_quad,mix_quad,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sub,← inner_sub_right]
  exact congrArg (p s * ·) ((O.remainder_proj s).energy x)

theorem diff_pos {p : Finset ι → ℝ} (hp : ∀ s, 0 ≤ p s) {x : H} (hx : O.E x = x) :
    0 ≤ ⟪x,O.diff p x⟫ := by
  rw [O.diff_energy p hx]
  exact sum_nonneg fun s _ => mul_nonneg (hp s) (sq_nonneg _)

/-- One full-support distribution suffices to test exact agreement. -/
theorem diff_zero_iff {p : Finset ι → ℝ} (hp : ∀ s, 0 < p s) {x : H} (hx : O.E x = x) :
    ⟪x,O.diff p x⟫ = 0 ↔ ∀ s, L.full s x = O.R s x := by
  rw [O.diff_energy p hx]
  constructor
  · intro he s
    have h := (sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (hp s).le (sq_nonneg _))).mp he
      s (mem_univ _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h).resolve_left (hp s).ne')))
  intro he
  simp [he]

theorem complete_data {x : H} (hc : ∀ s, L.full s x = O.R s x) (p : Finset ι → ℝ) :
    mix p L.full x = O.small p x := by
  simp only [small,mix_apply,hc]

theorem complete_agreement {x : H} (hc : ∀ s, L.full s x = O.R s x) (p : Finset ι → ℝ) :
    O.big p x = O.small p x := by
  rw [big,LinearMap.comp_apply,O.complete_data hc,O.small_visible]

theorem remainder_le {d : ℕ} (hd : O.Visible d) (s : Finset ι) (x : H) :
    ⟪x,O.remainder s x⟫ ≤ ⟪x,(L.full s - L.low d s) x⟫ := by
  simp only [remainder,LinearMap.sub_apply,inner_sub_right]
  exact sub_le_sub le_rfl ((O.proj _).lower (L.low_proj _ _) (hd s) x)

end Observation
end ScaleFlow
