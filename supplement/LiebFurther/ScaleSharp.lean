module
public import LiebFurther.ScaleDefect

/-! A uniform estimate for the error of inserting an intermediate
observation. Both scalar factors in the bound can be sharp at once. -/

@[expose] public section
noncomputable section
namespace ScaleFlow.Observation
open scoped RealInnerProductSpace
open Finset
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {L : Layers ι H} (O : Observation L)
  {x y : H} {a c : ℝ} {d : ℕ} {p q r : Finset ι → ℝ}

theorem missing_uniform (hd : O.Visible d) (hp : ∀ s, 0 ≤ p s) (hc : 0 ≤ c)
    (hb : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ c) (hx : O.E x = x) :
    ‖O.missing p x‖ ≤ c / 2 * ‖x‖ := by
  have hm := O.missing_bound hd hp hc hb hx
  have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (O.diff p x)) hc
  have h' := mul_le_mul_of_nonneg_left (le_abs_self ⟪x,O.diff p x⟫) hc
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hc (by norm_num)) (norm_nonneg _))).mp
  nlinarith only [hm,h,h',sq_nonneg (‖O.diff p x‖ - c/2 * ‖x‖)]

theorem mixed_bound (hf : ∀ b, cover r b = cover p b * cover q b)
    (hd : O.Visible d) (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ a)
    (hk : ∀ b : Finset ι, d ≤ b.card → cover q b - q univ ≤ c)
    (hx : O.E x = x) (hy : O.E y = y) :
    |⟪x,O.big r y - O.big p (O.big q y)⟫| ≤ a*c/4 * ‖x‖ * ‖y‖ := by
  rw [O.composition hf hx]
  apply (abs_real_inner_le_norm ..).trans
  have ht := mul_le_mul (O.missing_uniform hd hp ha hb hx) (O.missing_uniform hd hq hc hk hy)
    (norm_nonneg _) (mul_nonneg (div_nonneg ha (by norm_num)) (norm_nonneg _))
  exact ht.trans_eq (by ring)

theorem big_visible (p : Finset ι → ℝ) (x : H) : O.E (O.big p x) = O.big p x :=
  O.E_proj.idem _

theorem mixed_norm (hf : ∀ b, cover r b = cover p b * cover q b)
    (hd : O.Visible d) (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ a)
    (hk : ∀ b : Finset ι, d ≤ b.card → cover q b - q univ ≤ c) (hy : O.E y = y) :
    ‖O.big r y - O.big p (O.big q y)‖ ≤ a*c/4 * ‖y‖ := by
  let z := O.big r y - O.big p (O.big q y)
  have hz : O.E z = z := by rw [show z = _ from rfl,map_sub,O.big_visible,O.big_visible]
  change ‖z‖ ≤ _
  by_cases he : z = 0
  · rw [he,norm_zero]
    positivity
  have ht : |⟪z,z⟫| ≤ a*c/4 * ‖z‖ * ‖y‖ := O.mixed_bound hf hd hp hq ha hc hb hk hz hy
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,mul_right_comm] at ht
  exact le_of_mul_le_mul_right ht (norm_pos_iff.mpr he)

end ScaleFlow.Observation
