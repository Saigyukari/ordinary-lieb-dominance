module
public import OrdinaryLieb.Basic

/-! Diagonal congruence, reduction to correlation matrices, and the
degenerate case. Bounds include singular correlation matrices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}

structure Correlation (A : Matrix ι ι ℂ) : Prop where
  psd : A.PosSemidef
  unit : ∀ i, A i i = 1

omit [Fintype ι] [DecidableEq ι] in
theorem gram_entry_le (ha : A.PosSemidef) (i j : ι) :
    Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
  have h := (ha.submatrix ![i,j]).det_nonneg
  rw [Matrix.det_fin_two] at h
  change 0 ≤ A i i * A j j - A i j * A j i at h
  rw [← ha.isHermitian.apply j i, Complex.star_def, Complex.mul_conj] at h
  have h' := (Complex.le_def.mp (sub_nonneg.mp h)).1
  have hx := (Complex.nonneg_iff.mp (ha.diag_nonneg (i := i))).2
  simpa only [Complex.ofReal_re, Complex.mul_re, ← hx, zero_mul, sub_zero] using h'

omit [Fintype ι] [DecidableEq ι] in
theorem Correlation.entry_le_one (h : Correlation A) (i j : ι) : ‖A i j‖ ≤ 1 := by
  have h' := gram_entry_le h.psd i j
  rw [h.unit i, h.unit j, Complex.one_re, one_mul, Complex.normSq_eq_norm_sq] at h'
  nlinarith

omit [DecidableEq ι] in
theorem word_zero_diag (ha : A.PosSemidef) {j : ι} (hj : A j j = 0) (σ : Perm ι) :
    word A σ = 0 := by
  apply Finset.prod_eq_zero (mem_univ j)
  apply Complex.normSq_eq_zero.mp
  apply le_antisymm _ (Complex.normSq_nonneg _)
  simpa [hj] using gram_entry_le ha (σ j) j

theorem equal_zero_diag (ha : A.PosSemidef) {j : ι} (hj : A j j = 0) :
    immanant ρ A = A.permanent := by
  simp [immanant, permanent_eq_sum, word_zero_diag ha hj]

/-- Sandwich by a complex diagonal and its adjoint, allowing local phases. -/
def rescale (d : ι → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  vecMulVec d (star d) ⊙ A

omit [Fintype ι] [DecidableEq ι] in
theorem rescale_psd (d : ι → ℂ) (ha : A.PosSemidef) : (rescale d A).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).hadamard ha

omit [DecidableEq ι] in
theorem word_rescale (d : ι → ℂ) (A : Matrix ι ι ℂ) (σ : Perm ι) :
    word (rescale d A) σ = (Complex.normSq (∏ i, d i) : ℂ) * word A σ := by
  unfold word
  simp only [rescale, hadamard_apply, vecMulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
    prod_mul_distrib, ← map_prod, Equiv.prod_comp σ d, Complex.mul_conj]

theorem immanant_rescale (d : ι → ℂ) (A : Matrix ι ι ℂ) :
    immanant ρ (rescale d A) = (Complex.normSq (∏ i, d i) : ℂ) * immanant ρ A := by
  simp only [immanant, word_rescale, mul_sum, mul_left_comm (score ρ _)]

theorem permanent_rescale (d : ι → ℂ) (A : Matrix ι ι ℂ) :
    (rescale d A).permanent = (Complex.normSq (∏ i, d i) : ℂ) * A.permanent := by
  simp only [permanent_eq_sum, word_rescale, mul_sum]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_correlation (ha : A.PosSemidef) (hd : ∀ i, A i i ≠ 0) :
    ∃ (B : Matrix ι ι ℂ) (d : ι → ℂ), Correlation B ∧ A = rescale d B := by
  let d : ι → ℂ := fun i => (Real.sqrt (A i i).re : ℂ)
  have dsq (i : ι) : d i * conj (d i) = A i i := by
    have hh := Complex.nonneg_iff.mp (ha.diag_nonneg (i := i))
    rw [Complex.mul_conj]
    dsimp only [d]
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt hh.1]
    exact Complex.ext rfl hh.2
  have dn (i : ι) : d i ≠ 0 := fun hi => hd i (by rw [← dsq, hi, zero_mul])
  refine ⟨rescale (fun i => (d i)⁻¹) A, d, ⟨rescale_psd _ ha, ?_⟩, ?_⟩
  · intro i
    simp only [rescale, hadamard_apply, vecMulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      map_inv₀, ← mul_inv, dsq, inv_mul_cancel₀ (hd i)]
  · apply Matrix.ext
    intro i j
    simp only [rescale, hadamard_apply, vecMulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      map_inv₀, ← mul_inv, ← mul_assoc]
    rw [mul_inv_cancel₀ (mul_ne_zero (dn i) ((map_ne_zero (starRingEnd ℂ)).mpr (dn j))), one_mul]

theorem dominates_iff_correlation :
    Dominates ρ ↔ ∀ B : Matrix ι ι ℂ, Correlation B → immanant ρ B ≤ B.permanent := by
  refine ⟨fun h B hb => h B hb.psd, fun h A ha => ?_⟩
  by_cases hd : ∀ i, A i i ≠ 0
  · obtain ⟨B,d,hb,rfl⟩ := exists_correlation ha hd
    rw [immanant_rescale, permanent_rescale]
    exact mul_le_mul_of_nonneg_left (h B hb) (Complex.zero_le_real.mpr (Complex.normSq_nonneg _))
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  exact (equal_zero_diag ρ ha hi).le

theorem dominates_rankOne [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]
    (v : ι → ℂ) :
    immanant ρ (vecMulVec v (star v)) ≤ (vecMulVec v (star v)).permanent := by
  apply gap_nonneg_of_word_nonneg _ _ _ (Matrix.posSemidef_vecMulVec_self_star _)
  intro σ
  simp only [word, vecMulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def, prod_mul_distrib,
    ← map_prod, Equiv.prod_comp σ v, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end OrdinaryLieb
