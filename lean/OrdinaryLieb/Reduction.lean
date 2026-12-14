module
public import OrdinaryLieb.Correlation
public import OrdinaryLieb.CycleEstimate

/-! A sufficient criterion for a *specified* representation in arbitrary
dimension. The two input estimates are separate. One concerns the matrix
and the other only the character. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}

theorem permanent_im_zero (ha : A.IsHermitian) : A.permanent.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [permanent_eq_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
  intro σ
  rw [word, map_prod]
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  change conj (A (σ i) i) = A (σ⁻¹ (σ i)) (σ i)
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
  exact ha.apply i (σ i)

theorem permanent_nonneg (ha : A.PosSemidef) : 0 ≤ A.permanent := by
  have h := (orbitGram_psd ha univ).dotProduct_mulVec_nonneg (fun _ => (1 : ℂ))
  have e (g : Perm ι) : ∑ h : Perm ι, orbitGram A univ g h = A.permanent := by
    rw [permanent_eq_sum]
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => (orbitGram_word A g x).symm)
  simp only [dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one, e,
    sum_const, card_univ, nsmul_eq_mul] at h
  rw [Complex.nonneg_iff, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] at h
  have hn : (0 : ℝ) < Fintype.card (Perm ι) := by exact_mod_cast Fintype.card_pos
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right h.1 hn,
    (permanent_im_zero ha.isHermitian).symm⟩

theorem permanent_mono {B : Matrix ι ι ℂ} (ha : A.PosSemidef) (h : (B - A).PosSemidef) :
    A.permanent ≤ B.permanent := by
  have hq := (orbitGram_mono ha h univ).dotProduct_mulVec_nonneg (fun _ => (1 : ℂ))
  have e (M : Matrix ι ι ℂ) (g : Perm ι) :
      ∑ t : Perm ι, orbitGram M univ g t = M.permanent := by
    rw [permanent_eq_sum]
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => (orbitGram_word M g x).symm)
  simp only [dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one, Matrix.sub_apply,
    sum_sub_distrib, e, sum_const, card_univ, nsmul_eq_mul] at hq
  rw [← mul_sub, Complex.nonneg_iff, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] at hq
  have hn : (0 : ℝ) < Fintype.card (Perm ι) := by exact_mod_cast Fintype.card_pos
  have hb : B.PosSemidef := by simpa using h.add ha
  apply Complex.le_def.mpr
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hq.1 hn),
    (permanent_im_zero ha.isHermitian).trans (permanent_im_zero hb.isHermitian).symm⟩

namespace Energy

def completeDiag (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A + diagonal (fun i => 1 - A i i)

def offEnergy (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, Complex.normSq (A i j)

theorem offEnergy_nonneg (A : Matrix ι ι ℂ) : 0 ≤ offEnergy A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype ι] in
theorem completeDiag_psd (h : ∀ i, A i i ≤ 1) : (completeDiag A - A).PosSemidef := by
  rw [completeDiag, add_sub_cancel_left]
  exact posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (h i)

omit [Fintype ι] in
theorem completeDiag_corr (ha : A.PosSemidef) (h : ∀ i, A i i ≤ 1) :
    Correlation (completeDiag A) := by
  refine ⟨?_,fun i => ?_⟩
  · simpa using (completeDiag_psd h).add ha
  · simp [completeDiag]

/-- These are matrix-only hypotheses on the scaled Gram. -/
structure Scaled (A : Matrix ι ι ℂ) : Prop where
  diagonal : ∀ i, A i i ≤ 1
  matching : Matching (completeDiag A) (offEnergy A)
  gaussian : Real.exp (lower (Fintype.card ι) (offEnergy A)) ≤ A.permanent.re

variable [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]

/-- The branch of the hand proof where neither row comparison suffices. -/
theorem scaled_dominance (ha : A.PosSemidef) (hn : 0 < Fintype.card ι)
    (h : Scaled A) {b : ℕ} (hc : Coefficients (Fintype.card ι) b (D ρ)) :
    immanant ρ A ≤ A.permanent := by
  have hmon := immanant_mono ρ ha (completeDiag_psd h.diagonal)
  apply Complex.le_def.mpr
  refine ⟨?_, (Complex.nonneg_iff.mp (immanant_nonneg ρ ha)).2.symm.trans
    (permanent_im_zero ha.isHermitian).symm⟩
  exact (Complex.le_def.mp hmon).1.trans ((immanant_le_poly ρ h.matching).trans
    ((hc.all hn (offEnergy_nonneg A)).trans h.gaussian))

theorem dominance_of_scaling (hn : 0 < Fintype.card ι)
    (hs : ∀ B : Matrix ι ι ℂ, Correlation B →
      ∃ d : ι → ℂ, (∀ i, d i ≠ 0) ∧ Scaled (rescale d B))
    {b : ℕ} (hc : Coefficients (Fintype.card ι) b (D ρ)) : Dominates ρ := by
  apply (dominates_iff_correlation ρ).mpr
  intro B hB
  obtain ⟨d,hd,h⟩ := hs B hB
  have hp := scaled_dominance ρ (rescale_psd d hB.psd) hn h hc
  rw [immanant_rescale, permanent_rescale, Complex.le_def, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hp
  have hd' : 0 < Complex.normSq (∏ i, d i) := Complex.normSq_pos.mpr (prod_ne_zero_iff.mpr (fun i _ => hd i))
  exact Complex.le_def.mpr ⟨le_of_mul_le_mul_left hp.1 hd',
    (Complex.nonneg_iff.mp (immanant_nonneg ρ hB.psd)).2.symm.trans
      (permanent_im_zero hB.psd.isHermitian).symm⟩

end Energy
end OrdinaryLieb
