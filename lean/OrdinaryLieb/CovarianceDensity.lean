module
public import OrdinaryLieb.CovarianceDet

/-! Exact change from the standard complex Gaussian to a nondegenerate
covariance. The original Gram matrix may have arbitrary rank. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset MeasureTheory Matrix ComplexConjugate Gauss Filter TauCeti.Probability
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C M : Matrix ι ι ℂ}

theorem inverse_cost (hc : C.PosDef) (hm : C = M*Mᴴ) (g : ι → ℂ) :
    (star (M *ᵥ g) ⬝ᵥ (C⁻¹ *ᵥ (M *ᵥ g))).re = energy g := by
  have he : Mᴴ*C⁻¹*M = 1 := by
    rw [Matrix.mul_assoc,mul_eq_one_comm, Matrix.mul_assoc,← hm]
    exact Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hc.isUnit)
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,he,one_mulVec,
    Walk.dot_sq,Complex.ofReal_re]
  rfl

def logRatio (C : Matrix ι ι ℂ) (z : ι → ℂ) :=
  log C.det.re + (star z ⬝ᵥ (C⁻¹ *ᵥ z)).re - energy z

theorem density_ratio (hc : C.PosDef) (z : ι → ℂ) :
    properComplexGaussianPDFReal 0 C z * exp (logRatio C z) = density z := by
  have hh := det_positive hc
  rw [properComplexGaussianPDFReal_of_posDef _ _ hc,sub_zero,logRatio,div_mul_eq_mul_div,
    ← exp_add,show -(star z ⬝ᵥ C⁻¹ *ᵥ z).re +
      (log C.det.re+(star z ⬝ᵥ C⁻¹ *ᵥ z).re-energy z) = log C.det.re-energy z by ring,
    sub_eq_add_neg,exp_add,exp_log hh,density]
  field_simp

theorem ratio_integral (hc : C.PosDef) (f : (ι → ℂ) → ℝ) :
    (∫ z, exp (logRatio C z)*f z ∂properComplexGaussianMeasure 0 C) = ∫ g, f g ∂law ι := by
  rw [gaussian_integral,properComplexGaussianMeasure_eq_withDensity _ hc,
    integral_withDensity_eq_integral_toReal_smul (measurable_properComplexGaussianPDF _ _)
      (Eventually.of_forall fun _ => lt_top_iff_ne_top.mpr (properComplexGaussianPDF_ne_top _ _ _))]
  simp_rw [toReal_properComplexGaussianPDF,smul_eq_mul,← mul_assoc,density_ratio hc]

def toll (C M : Matrix ι ι ℂ) (g : ι → ℂ) :=
  log C.det.re+energy g-energy (M *ᵥ g)

theorem changed_law (hc : C.PosDef) (hm : C = M*Mᴴ) {f : (ι → ℂ) → ℝ} (hf : Continuous f) :
    (∫ g, exp (toll C M g)*f (M *ᵥ g) ∂law ι) = ∫ g, f g ∂law ι := by
  have hM : MeasurePreserving (fun g => M *ᵥ g) (law ι) (properComplexGaussianMeasure 0 C) :=
    ⟨by unfold mulVec dotProduct;fun_prop,hm.symm ▸ map_mulVec_pi_properComplexGaussianScalar M⟩
  have h : Continuous (fun z => exp (logRatio C z)*f z) := by
    unfold logRatio energy mulVec dotProduct
    fun_prop
  rw [← ratio_integral hc f,← transfer hM h.aestronglyMeasurable]
  simp only [toll,logRatio,inverse_cost hc hm]

end OrdinaryLieb.Cap
