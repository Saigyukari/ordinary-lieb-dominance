module
public import OrdinaryLieb.DualScalar

/-! Gram factors for the dual and basic trace calculations. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset Matrix ComplexConjugate Gauss
open scoped ComplexOrder MatrixOrder

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]

theorem factor_psd [DecidableEq ι] {W : Matrix ι ι ℂ} (hw : W.PosSemidef) :
    ∃ M : Matrix ι ι ℂ, W = M*Mᴴ := by
  refine ⟨CFC.sqrt W,?_⟩
  rw [← star_eq_conjTranspose,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq]
  exact (CFC.sqrt_mul_sqrt_self W hw.nonneg).symm

def test (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (i : κ) :=
  (a i ⬝ᵥ (W *ᵥ star (a i))).re

theorem aa_star (x : ι → ℂ) : x ⬝ᵥ star x = (energy x:ℂ) := corr_self x

omit [Fintype ι] in
theorem gram_entry (M : ι → η → ℂ) (i j : ι) :
    (Matrix.of M*(Matrix.of M)ᴴ) i j = corr (M i) (M j) := rfl

omit [Fintype ι] in
theorem gram_diag (M : Matrix ι η ℂ) (i : ι) :
    (M*Mᴴ) i i = (energy (M i):ℂ) := corr_self (M i)

theorem gram_trace (M : Matrix ι η ℂ) : trace (M*Mᴴ) = (cost M:ℂ) := by
  simp [trace,cost,gram_diag]

omit [Fintype κ] in
theorem test_gram (a : κ → ι → ℂ) (M : Matrix ι η ℂ) (i : κ) :
    test a (M*Mᴴ) i = noise a M i := by
  rw [test,← mulVec_mulVec,dotProduct_mulVec,← star_vecMul,aa_star]
  rfl

omit [Fintype κ] in
theorem test_psd [DecidableEq ι] (a : κ → ι → ℂ) {W : Matrix ι ι ℂ}
    (hw : W.PosSemidef) (i : κ) : 0 ≤ test a W i := by
  obtain ⟨M,rfl⟩ := factor_psd hw
  rw [test_gram]
  exact energy_nonneg _

omit [Fintype κ] in
theorem test_add (a : κ → ι → ℂ) (W C : Matrix ι ι ℂ) (i : κ) :
    test a (W+C) i = test a W i+test a C i := by
  simp [test,add_mulVec,dotProduct_add]

omit [Fintype κ] in
theorem test_smul (a : κ → ι → ℂ) (W : Matrix ι ι ℂ) (s : ℝ) (i : κ) :
    test a (s • W) i = s*test a W i := by
  simp [test,smul_mulVec,dotProduct_smul]

omit [Fintype κ] in
theorem test_rank_one (a : κ → ι → ℂ) (y : ι → ℂ) (i : κ) :
    test a (vecMulVec y (star y)) i = ‖lin (a i) y‖^2 := by
  rw [test,vecMulVec_mulVec,dotProduct_smul]
  have he : star y ⬝ᵥ star (a i) = conj (a i ⬝ᵥ y) := by simp [dotProduct,map_sum,mul_comm]
  rw [he]
  change (lin (a i) y * conj (lin (a i) y)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem lin_bound (a b : ι → ℂ) : ‖lin a b‖^2 ≤ energy a*energy b := by
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖b i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans_eq (by simp)

omit [Fintype κ] in
theorem noise_le {a : κ → ι → ℂ} (ha : ∀ i, energy (a i) = 1)
    (M : Matrix ι η ℂ) (i : κ) : noise a M i ≤ cost M := by
  unfold noise cost energy
  rw [sum_comm (f:=fun j k => ‖M j k‖^2)]
  apply sum_le_sum
  intro k _
  exact (lin_bound (a i) (fun j => M j k)).trans_eq (by rw [ha,one_mul];rfl)

end OrdinaryLieb.Cap
