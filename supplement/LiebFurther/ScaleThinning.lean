module
public import LiebFurther.ScaleSharp
public import LiebFurther.Thinning

/-! Independent label retention, including the two boundary times. -/

@[expose] public section
noncomputable section
namespace ScaleFlow
open scoped RealInnerProductSpace
open Finset OrdinaryLieb.Noise
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {L : Layers ι H} {u v : ℝ}

def toss (u : ℝ) : Finset ι → ℝ := thin u univ

theorem toss_rate (u : ℝ) (b : Finset ι) : cover (toss u) b = u^b.card := by
  simpa only [cover,toss,ite_eq_left (subset_univ b)] using inclusion u univ b

theorem toss_pos (hu : 0 < u) (hu' : u < 1) (s : Finset ι) : 0 < toss u s := by
  rw [toss,thin,ite_eq_left (subset_univ s)]
  exact mul_pos (pow_pos hu _) (pow_pos (sub_pos.mpr hu') _)

theorem toss_top (u : ℝ) : toss u (univ : Finset ι) = u^(Fintype.card ι) := by
  rw [toss,thin_self,card_univ]

theorem toss_product (u v : ℝ) (b : Finset ι) :
    cover (toss (u*v)) b = cover (toss u) b * cover (toss v) b := by
  rw [toss_rate,toss_rate,toss_rate,mul_pow]

theorem toss_high (hu : 0 ≤ u) (hu' : u ≤ 1) {d : ℕ} (b : Finset ι) (hb : d ≤ b.card) :
    cover (toss u) b - toss u (univ : Finset ι) ≤ u^d - u^(Fintype.card ι) := by
  rw [toss_top,toss_rate]
  exact sub_le_sub (pow_le_pow_of_le_one hu hu' hb) le_rfl

theorem toss_flow (L : Layers ι H) (u : ℝ) : mix (toss u) L.full = L.flow u := by
  rw [L.mix_full]
  exact congrArg L.diag (funext (toss_rate u))

namespace Observation
variable (O : Observation L) {d : ℕ} {x : H}

def growth (u : ℝ) := O.big (toss u)
def shrink (u : ℝ) := O.small (toss u)
def gap (u : ℝ) := O.diff (toss u)

theorem growth_eq (u : ℝ) (x : H) : O.growth u x = O.E (L.flow u x) := by
  rw [growth,big,LinearMap.comp_apply,toss_flow]

theorem conditional_test (hu : 0 < u) (hu' : u < 1) (hx : O.E x = x) :
    ⟪x,O.gap u x⟫ = 0 ↔ ∀ s, L.full s x = O.R s x :=
  O.diff_zero_iff (toss_pos hu hu') hx

theorem bernoulli_defect (hd : O.Visible d) (hn : d ≤ Fintype.card ι)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : O.E x = x) :
    0 ≤ ⟪x,O.growth (u*u) x - O.growth u (O.growth u x)⟫ ∧
    ⟪x,O.growth (u*u) x - O.growth u (O.growth u x)⟫ ≤
      (u^d - u^(Fintype.card ι)) * ⟪x,O.gap u x⟫ - ‖O.gap u x‖^2 :=
  O.defect_bound (toss_product u u) hd (thin_nonneg hu hu' univ)
    (sub_nonneg.mpr (pow_le_pow_of_le_one hu hu' hn)) (toss_high hu hu') hx

theorem bernoulli_mixed (hd : O.Visible d) (hn : d ≤ Fintype.card ι)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hx : O.E x = x) :
    ‖O.growth (u*v) x - O.growth u (O.growth v x)‖ ≤
    (u^d - u^(Fintype.card ι)) * (v^d - v^(Fintype.card ι)) / 4 * ‖x‖ :=
  O.mixed_norm (toss_product u v) hd (thin_nonneg hu hu' univ) (thin_nonneg hv hv' univ)
    (sub_nonneg.mpr (pow_le_pow_of_le_one hu hu' hn))
    (sub_nonneg.mpr (pow_le_pow_of_le_one hv hv' hn)) (toss_high hu hu') (toss_high hv hv') hx

end Observation
end ScaleFlow
