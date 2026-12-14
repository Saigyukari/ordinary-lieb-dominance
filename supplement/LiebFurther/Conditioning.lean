module
public import OrdinaryLieb

/-! What a symmetry-sector observation retains. We work with arbitrary
complex functions before imposing the constraints of a Gram matrix. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open Equiv Finset Exchange Growth ComplexConjugate
open scoped Classical ComplexOrder

variable {n : ℕ} (f : SG n → ℂ)

/-- Average over relabellings of the permutation. -/
def classMean (x : SG n) : ℂ :=
  (Fintype.card (SG n) : ℂ)⁻¹ * ∑ r : SG n, f (r*x*r⁻¹)

theorem classMean_one : classMean f 1 = f 1 := by
  simp [classMean, nsmul_eq_mul]

theorem classMean_fourier (x : SG n) :
    classMean f x = ∑ μ : n.Partition, (pl μ:ℂ) *
      coefficientEval (X μ) f * characterRatio (X μ) x := by
  have hn : (Fintype.card (SG n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [pl_weight]
  rw [shape_sum (fun χ => weight χ * coefficientEval χ f * characterRatio χ x)]
  simp only [coefficientEval, mul_sum, sum_mul]
  apply mul_left_cancel₀ hn
  rw [sum_comm, classMean, mul_inv_cancel_left₀ hn, mul_sum]
  have e (g : SG n) :
      (Fintype.card (SG n) : ℂ) *
        (∑ χ ∈ table (SG n), weight χ * (f g * characterRatio χ g) * characterRatio χ x) =
      ∑ r : SG n, if g = r*x*r⁻¹ then f g else 0 := by
    simp_rw [mul_left_comm (weight _) (f g), mul_assoc (f g), mul_assoc (weight _)]
    rw [← mul_sum, mul_left_comm, weighted_pair, mul_sum]
    simp [mul_ite]
  simp_rw [e]
  rw [sum_comm]
  simp

theorem coefficientEval_mean (μ : n.Partition) :
    coefficientEval (X μ) (classMean f) = coefficientEval (X μ) f := by
  have hn : (Fintype.card (SG n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e (r : SG n) :
      ∑ x, f (r*x*r⁻¹) * characterRatio (X μ) x = coefficientEval (X μ) f := by
    refine Fintype.sum_equiv (MulAut.conj r).toEquiv _ _ fun x => ?_
    change _ = f (r*x*r⁻¹) * characterRatio (X μ) (r*x*r⁻¹)
    rw [X_char,ratio_rep,ratio_rep,score_conj]
  simp only [coefficientEval, classMean, mul_assoc (Fintype.card (SG n):ℂ)⁻¹, sum_mul]
  rw [← mul_sum, sum_comm]
  simp_rw [e]
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hn]
  rfl

theorem classMean_idem : classMean (classMean f) = classMean f := by
  funext x
  rw [classMean_fourier, classMean_fourier f]
  simp_rw [coefficientEval_mean]

theorem classMean_atten (u : ℝ) :
    classMean (atten u f) = atten u (classMean f) := by
  funext x
  simp only [atten, classMean, Perm.card_supportFinset_conj, ← mul_sum, mul_left_comm]

theorem ratio_real (μ : n.Partition) (x : SG n) :
    conj (characterRatio (X μ) x) = characterRatio (X μ) x := by
  rw [X_char,ratio_rep,← tr_U_score,Complex.conj_ofReal]

theorem pair_classMean (g : SG n → ℂ) :
    ∑ x, f x * conj (classMean g x) =
    ∑ μ : n.Partition, (pl μ:ℂ) * (coefficientEval (X μ) f * conj (coefficientEval (X μ) g)) := by
  simp only [classMean_fourier g, map_sum, map_mul, ratio_real, Complex.conj_ofReal, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro μ _
  simp only [coefficientEval, sum_mul, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem class_parseval :
    ∑ x, (f x * conj (classMean f x)).re =
      ∑ μ : n.Partition, pl μ * Complex.normSq (coefficientEval (X μ) f) := by
  rw [← Complex.re_sum, pair_classMean]
  simp [Complex.re_sum, Complex.mul_conj]

theorem classMean_energy :
    ∑ x, Complex.normSq (classMean f x) =
    ∑ μ : n.Partition, pl μ * Complex.normSq (coefficientEval (X μ) f) := by
  simpa only [classMean_idem, coefficientEval_mean, Complex.mul_conj, Complex.ofReal_re]
    using class_parseval (classMean f)

/-- Exact squared length discarded by averaging over conjugacy classes. -/
theorem loss_identity :
    ∑ x, Complex.normSq (f x) = ∑ x, Complex.normSq (f x - classMean f x) +
    ∑ μ : n.Partition, pl μ * Complex.normSq (coefficientEval (X μ) f) := by
  simp only [Complex.normSq_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    class_parseval, classMean_energy]
  ring
end OrdinaryLieb.Young
