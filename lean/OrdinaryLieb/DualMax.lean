module
public import OrdinaryLieb.DualGram

/-! The dual maximum is attained, including for singular input Grams. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset Matrix ComplexConjugate Gauss
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : κ → ι → ℂ}

def objective (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) :=
  (∑ i, φ (test a W i))-26/5*(trace W).re

theorem obj_zero (a : κ → ι → ℂ) : objective a 0 = 0 := by
  simp [objective,test,φ]

theorem obj_cont (a : κ → ι → ℂ) : Continuous (objective a) := by
  have := φ_cont
  unfold objective test dotProduct mulVec trace
  fun_prop

theorem cost_bound (ha : ∀ i, energy (a i) = 1) (M : Matrix ι ι ℂ)
    (hm : 0 ≤ objective a (M*Mᴴ)) : cost M ≤ (Fintype.card κ:ℝ)*(Fintype.card κ+1) := by
  let n := (Fintype.card κ:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h1 : 1 ≤ n+1 := by linarith
  have h2 : 0 < n+1 := by linarith
  have hc : 0 ≤ cost M := sum_nonneg (fun _ _ => energy_nonneg _)
  have h : (∑ i, φ (test a (M*Mᴴ) i)) ≤ ∑ _i : κ, (cost M/(n+1)+(n+1)) := by
    apply sum_le_sum
    intro i _
    rw [test_gram]
    exact (φ_small (energy_nonneg _) h1).trans
      (add_le_add_left (div_le_div_of_nonneg_right (noise_le ha M i) h2.le) _)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have he : n*(cost M/(n+1)) ≤ cost M := by
    rw [← mul_div_assoc,div_le_iff₀ h2]
    linarith
  rw [objective,gram_trace,Complex.ofReal_re] at hm
  unfold n at *
  linarith only [hc,h,hm,he]

theorem entry_bound (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖^2 ≤ cost M :=
  (single_le_sum (f:=fun k => ‖M i k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun k => energy (M k)) (fun _ _ => energy_nonneg _) (mem_univ i))

theorem dual_max [DecidableEq ι] (ha : ∀ i, energy (a i) = 1) :
    ∃ W : Matrix ι ι ℂ, W.PosSemidef ∧
      ∀ C : Matrix ι ι ℂ, C.PosSemidef → objective a C ≤ objective a W := by
  let R := (Fintype.card κ:ℝ)*(Fintype.card κ+1)
  let box := {B : ι → ι → ℂ | ∀ i j, B i j ∈ Metric.closedBall 0 (√R)}
  let F := fun B : ι → ι → ℂ => objective a (Matrix.of B*(Matrix.of B)ᴴ)
  have hbox : IsCompact box := isCompact_pi_infinite (s:=fun _ : ι =>
    {b : ι → ℂ | ∀ j, b j ∈ Metric.closedBall 0 (√R)}) fun _ =>
      isCompact_pi_infinite (s:=fun _ : ι => Metric.closedBall (0:ℂ) (√R))
        fun _ => isCompact_closedBall _ _
  have hz : 0 ∈ box := by
    intro i j
    simp
  have hc : Continuous F := by
    apply (obj_cont a).comp
    fun_prop
  obtain ⟨B,-,hB⟩ := hbox.exists_isMaxOn ⟨0,hz⟩ hc.continuousOn
  refine ⟨Matrix.of B*(Matrix.of B)ᴴ,posSemidef_self_mul_conjTranspose _,?_⟩
  intro C hC
  rcases le_total (objective a C) 0 with h|h
  · exact h.trans (by simpa [F,obj_zero] using hB hz)
  obtain ⟨M,rfl⟩ := factor_psd hC
  apply hB (a:=fun i => M i)
  intro i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((entry_bound M i j).trans (cost_bound ha M h))

end OrdinaryLieb.Cap
