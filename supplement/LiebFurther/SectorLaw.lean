module
public import LiebFurther.Conditioning

/-! The law of the observed symmetry sector. Its chi-squared divergence
from Plancherel, the exact purity loss and the sharp dilution exponent. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open Equiv Finset Exchange Growth ComplexConjugate
open scoped Classical ComplexOrder

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- Likelihood ratio with respect to Plancherel. -/
def likelihood (A : Matrix (Fin n) (Fin n) ℂ) (μ : n.Partition) :=
  (value (X μ) A).re

def sectorLaw (A : Matrix (Fin n) (Fin n) ℂ) (μ : n.Partition) := pl μ * likelihood A μ

def chiSquare (A : Matrix (Fin n) (Fin n) ℂ) :=
  ∑ μ, pl μ * (likelihood A μ - 1) ^ 2

theorem likelihood_cast (ha : A.PosSemidef) (μ : n.Partition) :
    (likelihood A μ : ℂ) = value (X μ) A := by
  apply Complex.ext
  · rfl
  exact (Complex.nonneg_iff.mp (simple_value_nonneg (simple μ) ha)).2

theorem likelihood_nonneg (ha : A.PosSemidef) (μ : n.Partition) : 0 ≤ likelihood A μ :=
  (Complex.nonneg_iff.mp (simple_value_nonneg (simple μ) ha)).1

theorem likelihood_le (ha : A.PosSemidef) (μ : n.Partition) :
    likelihood A μ ≤ A.permanent.re :=
  Complex.re_le_re (specht_dominance μ ha)

theorem sectorLaw_nonneg (ha : A.PosSemidef) (μ : n.Partition) : 0 ≤ sectorLaw A μ :=
  mul_nonneg (pl_pos μ).le (likelihood_nonneg ha μ)

theorem word_coefficient (μ : n.Partition) :
    coefficientEval (X μ) (word A) = value (X μ) A := by
  simp [coefficientEval, value, mul_comm]

theorem wordMean_one (ha : Correlation A) : classMean (word A) 1 = 1 := by
  simp [classMean_one, word, ha.unit]

theorem sectorLaw_total (ha : Correlation A) : ∑ μ, sectorLaw A μ = 1 := by
  apply Complex.ofReal_injective
  have he := wordMean_one ha
  rw [classMean_fourier] at he
  simp only [sectorLaw, Complex.ofReal_sum, Complex.ofReal_mul, likelihood_cast ha.psd,
    Complex.ofReal_one]
  have e (μ : n.Partition) : characterRatio (X μ) 1 = 1 := by
    rw [X_char,ratio_rep,score_one]
  simpa only [word_coefficient, e, mul_one] using he

theorem likelihood_second (ha : Correlation A) :
    ∑ μ, pl μ * likelihood A μ ^ 2 = 1 + chiSquare A := by
  have e (μ : n.Partition) : pl μ * likelihood A μ ^ 2 =
      pl μ * (likelihood A μ - 1)^2 + 2 * sectorLaw A μ - pl μ := by
    unfold sectorLaw
    ring
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sectorLaw_total ha, pl_total]
  unfold chiSquare
  ring

theorem chiSquare_le_permanent (ha : Correlation A) :
    chiSquare A ≤ A.permanent.re - 1 := by
  rw [le_sub_iff_add_le', ← likelihood_second ha]
  calc
    _ ≤ ∑ μ, sectorLaw A μ * A.permanent.re := by
      refine sum_le_sum fun μ _ => ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (likelihood_le ha.psd μ) (sectorLaw_nonneg ha.psd μ)
    _ = _ := by rw [← sum_mul, sectorLaw_total ha, one_mul]

theorem likelihood_norm (ha : A.PosSemidef) (μ : n.Partition) :
    Complex.normSq (coefficientEval (X μ) (word A)) = likelihood A μ ^ 2 := by
  rw [word_coefficient, ← likelihood_cast ha μ, Complex.normSq_ofReal, sq]

theorem chiSquare_formula (ha : Correlation A) :
    chiSquare A = ∑ g ∈ univ.erase (1 : SG n), Complex.normSq (classMean (word A) g) := by
  have he := classMean_energy (word A)
  simp_rw [likelihood_norm ha.psd] at he
  rw [likelihood_second ha, ← add_sum_erase _ _ (mem_univ 1), wordMean_one ha, map_one] at he
  exact (add_left_cancel he).symm

/-- The full state carries exactly this much extra squared length beyond
what is visible in the law of the sector observation. -/
theorem purity_loss (ha : Correlation A) :
    (Fintype.card (SG n) : ℝ) * (gramState A * gramState A).trace.re =
      ∑ g, Complex.normSq (word A g - classMean (word A) g) + (1 + chiSquare A) := by
  have he := loss_identity (word A)
  simp_rw [likelihood_norm ha.psd] at he
  rw [likelihood_second ha] at he
  rw [← he]
  have ht := congrArg Complex.re (path_overlap (word A) (word A))
  simpa only [gramState, word_inverse ha.psd.isHermitian, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] using ht

theorem corr_dilute (ha : Correlation A) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Correlation (dilute u A) :=
  ⟨dilute_psd ha.psd hu hu', fun i => by simp [dilute, ha.unit]⟩

theorem chiSquare_dilute (ha : Correlation A) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    chiSquare (dilute u A) = ∑ g ∈ univ.erase (1 : SG n),
      u ^ (2*g.supportFinset.card) * Complex.normSq (classMean (word A) g) := by
  rw [chiSquare_formula (corr_dilute ha hu hu')]
  have h : word (dilute u A) = atten u (word A) := funext fun g => word_dilute A g u
  rw [h,classMean_atten]
  simp only [atten, Complex.normSq_mul, ← Complex.ofReal_pow, Complex.normSq_ofReal, pow_mul, sq,
    mul_pow]

theorem chiSquare_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ chiSquare A :=
  sum_nonneg fun μ _ => mul_nonneg (pl_pos μ).le (sq_nonneg _)

/-- The identity is the only permutation moving fewer than two labels. -/
theorem chiSquare_contraction (ha : Correlation A) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    chiSquare (dilute u A) ≤ u ^ 4 * chiSquare A := by
  rw [chiSquare_dilute ha hu hu',chiSquare_formula ha,mul_sum]
  refine sum_le_sum fun g hg => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  have hk := Perm.two_le_card_supportFinset_of_ne_one (mem_erase.mp hg).1
  exact pow_le_pow_of_le_one hu hu' (by omega)

theorem chiSquare_dilute_bound (ha : Correlation A) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    chiSquare (dilute u A) ≤ u ^ 4 * (A.permanent.re - 1) :=
  (chiSquare_contraction ha hu hu').trans
    (mul_le_mul_of_nonneg_left (chiSquare_le_permanent ha) (by positivity))
end OrdinaryLieb.Young
