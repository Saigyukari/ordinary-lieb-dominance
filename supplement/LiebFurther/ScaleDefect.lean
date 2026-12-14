module
public import LiebFurther.ScaleObservation

/-! A sharp comparison between two errors. The first concerns two
different experiments at the same scale. The second concerns the failure
of two compressed scales to compose. -/

@[expose] public section
noncomputable section
namespace ScaleFlow.Observation
open scoped RealInnerProductSpace
open Finset
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {L : Layers ι H} (O : Observation L)
  {x y : H} {c : ℝ} {d : ℕ} {p q r : Finset ι → ℝ}

/-- Retaining all labels gives zero residual on observed inputs.
Omitting this term is what makes the bound sharp. -/
def W (p : Finset ι → ℝ) := mix (proper p) O.remainder

theorem W_eval (p : Finset ι → ℝ) (hx : O.E x = x) :
    O.W p x = mix p L.full x - O.small p x := by
  rw [W,small,mix_apply,mix_apply,mix_apply,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = univ
  · subst s
    change O.R univ x = x at hx
    simp [proper,hx,L.full_all]
  rw [proper,ite_eq_right hs,remainder,LinearMap.sub_apply,smul_sub]

theorem W_form (p : Finset ι → ℝ) (hx : O.E x = x) :
    ⟪x,O.W p x⟫ = ⟪x,O.diff p x⟫ := by
  rw [O.W_eval p hx,diff,big,LinearMap.sub_apply,LinearMap.comp_apply,inner_sub_right,
    inner_sub_right,O.E_proj.symm,hx]

theorem W_parts (p : Finset ι → ℝ) (hx : O.E x = x) :
    ‖O.W p x‖^2 = ‖O.diff p x‖^2 + ‖O.missing p x‖^2 := by
  have he : O.E (O.W p x) = O.diff p x := by
    rw [O.W_eval p hx,map_sub,O.small_visible]
    rfl
  rw [O.E_proj.norm_split (O.W p x),he]
  have hm : O.W p x - O.diff p x = O.missing p x := by
    rw [O.W_eval p hx,diff,missing,LinearMap.sub_apply,LinearMap.sub_apply,sub_sub_sub_cancel_right]
  rw [hm]

theorem W_bounds (hd : O.Visible d) (hp : ∀ s, 0 ≤ p s) (hc : 0 ≤ c)
    (hb : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ c) (z : H) :
    0 ≤ ⟪z,O.W p z⟫ ∧ ⟪z,O.W p z⟫ ≤ c * ‖z‖^2 := by
  have hn (s) : 0 ≤ proper p s := by unfold proper; split; exact le_rfl; exact hp s
  rw [W,mix_quad]
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (hn s) ((O.remainder_proj s).nonneg _)
  apply le_trans _ (L.mix_high_le hc hb z)
  rw [mix_quad]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (O.remainder_le hd s z) (hn s)

theorem missing_bound (hd : O.Visible d) (hp : ∀ s, 0 ≤ p s) (hc : 0 ≤ c)
    (hb : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ c) (hx : O.E x = x) :
    ‖O.missing p x‖^2 + ‖O.diff p x‖^2 ≤ c * ⟪x,O.diff p x⟫ := by
  have h := O.W_bounds hd hp hc hb
  rw [add_comm,← O.W_parts p hx,← O.W_form p hx]
  exact square_bound (O.W p) hc (mix_symm _ _ O.remainder_proj)
    (fun z => (h z).1) (fun z => (h z).2) x

/-- The two-step discrepancy is a Gram kernel. -/
theorem composition (hf : ∀ b, cover r b = cover p b * cover q b)
    (hx : O.E x = x) (y : H) :
    ⟪x,O.big r y - O.big p (O.big q y)⟫ = ⟪O.missing p x,O.missing q y⟫ := by
  have he : mix r L.full y = mix p L.full (mix q L.full y) := by
    rw [L.mix_full,L.mix_full,L.mix_full,L.diag_comp]
    exact congrArg (fun f => L.diag f y) (funext hf)
  simp only [missing,big,LinearMap.comp_apply,LinearMap.sub_apply]
  rw [he, inner_sub_right,O.E_proj.symm x, O.E_proj.symm x,hx,
    ← inner_sub_right,← map_sub,mix_symm _ _ L.full_proj,inner_sub_left,
    O.E_proj.residual_left,sub_zero]

theorem diagonal_defect (hf : ∀ b, cover r b = cover p b * cover p b)
    (hx : O.E x = x) :
    ⟪x,O.big r x - O.big p (O.big p x)⟫ = ‖O.missing p x‖^2 := by
  rw [O.composition hf hx,real_inner_self_eq_norm_sq]

theorem defect_bound (hf : ∀ b, cover r b = cover p b * cover p b)
    (hd : O.Visible d) (hp : ∀ s, 0 ≤ p s) (hc : 0 ≤ c)
    (hb : ∀ b : Finset ι, d ≤ b.card → cover p b - p univ ≤ c) (hx : O.E x = x) :
    0 ≤ ⟪x,O.big r x - O.big p (O.big p x)⟫ ∧
    ⟪x,O.big r x - O.big p (O.big p x)⟫ ≤ c * ⟪x,O.diff p x⟫ - ‖O.diff p x‖^2 := by
  rw [O.diagonal_defect hf hx,le_sub_iff_add_le]
  exact ⟨sq_nonneg _,O.missing_bound hd hp hc hb hx⟩

end ScaleFlow.Observation
