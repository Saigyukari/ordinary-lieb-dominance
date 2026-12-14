module
public import OrdinaryLieb.Euler
public import Mathlib.Probability.Distributions.Exponential

/-! Exponential radial law of a standard complex normal. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real ProbabilityTheory MeasureTheory Set Filter Topology

def ν := expMeasure 1

instance : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure one_pos

theorem ν_density : ν = volume.withDensity (exponentialPDF 1) := rfl

theorem pdf_meas : Measurable (exponentialPDF 1) := by
  change Measurable (fun x => ENNReal.ofReal (exponentialPDFReal 1 x))
  exact (measurable_exponentialPDFReal 1).ennreal_ofReal

theorem pdf_fin : ∀ᵐ x : ℝ ∂volume, exponentialPDF 1 x < ⊤ := by
  exact Eventually.of_forall (fun x => by rw [exponentialPDF_eq]; exact ENNReal.ofReal_lt_top)

theorem pdf_eq (f : ℝ → ℝ) :
    (fun x => (exponentialPDF 1 x).toReal • f x) =
      (Ici 0).indicator (fun x => exp (-x) * f x) := by
  funext x
  by_cases h : 0 ≤ x
  · simp [indicator, exponentialPDF_eq,h, ENNReal.toReal_ofReal (exp_pos (-x)).le]
  · simp [indicator, exponentialPDF_eq,h]

theorem ν_int (f : ℝ → ℝ) : (∫ x, f x ∂ν) = ∫ x in Ioi 0, exp (-x) * f x := by
  rw [ν_density, integral_withDensity_eq_integral_toReal_smul pdf_meas pdf_fin,
    pdf_eq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

theorem ν_integrable {f : ℝ → ℝ} :
    Integrable f ν ↔ IntegrableOn (fun x => exp (-x)*f x) (Ioi 0) := by
  rw [ν_density, integrable_withDensity_iff_integrable_smul₀' pdf_meas.aemeasurable pdf_fin,
    pdf_eq, integrable_indicator_iff measurableSet_Ici, integrableOn_congr_set_ae Ioi_ae_eq_Ici]

theorem pos_ae : ∀ᵐ x ∂ν, 0 < x := by
  rw [ν_density, ae_withDensity_iff pdf_meas]
  filter_upwards [Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a:=0)] with x hx h
  have hp : 0 ≤ x := le_of_not_gt (fun hn => h (exponentialPDF_of_neg hn))
  exact (show x ∈ Ioi 0 from hx.mpr (show x ∈ Ici 0 from hp))

theorem pow_int (k : ℕ) : (∫ x, x^k ∂ν) = (k.factorial:ℝ) := by
  rw [ν_int, ← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
  simp

theorem pow_ok (k : ℕ) : Integrable (fun x => x^k) ν := by
  rw [ν_integrable]
  simpa using GammaIntegral_convergent (s := (k:ℝ)+1) (by positivity)

theorem log_int : (∫ x, log x ∂ν) = -eulerMascheroniConstant := by
  rw [ν_int,eulerMascheroniConstant_eq_neg_integral_log,neg_neg]
  simp_rw [mul_comm (exp _)]

theorem log_ok : Integrable log ν := by
  by_contra hn
  have h := log_int
  rw [integral_undef hn] at h
  linarith [euler_bounds.1]

theorem pow_log_ok (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => x^k * log (t+x)) ν := by
  refine ((pow_ok k).const_mul t |>.add (pow_ok (k+1)) |>.add log_ok.abs).mono' (by fun_prop) ?_
  filter_upwards [pos_ae] with x hx
  have h1 := Real.log_le_sub_one_of_pos (show 0 < t+x by positivity)
  have h2 := Real.log_le_log hx (le_add_of_nonneg_left ht)
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply, Pi.add_apply, pow_succ]
  change -(t*x^k+x^k*x+|log x|) ≤ _ ∧ _ ≤ t*x^k+x^k*x+|log x|
  constructor
  · by_cases he : 1 ≤ x
    · have := Real.log_nonneg (show 1 ≤ t+x by linarith)
      exact le_trans (by exact neg_nonpos.mpr (by positivity)) (by positivity)
    have hl : x^k ≤ 1 := pow_le_one₀ hx.le (le_of_not_ge he)
    have hh := mul_le_mul_of_nonneg_left (show -|log x| ≤ log (t+x) from
      (neg_abs_le _).trans h2) (pow_nonneg hx.le k)
    nlinarith [mul_le_mul_of_nonneg_right hl (abs_nonneg (log x)), mul_nonneg ht (pow_nonneg hx.le k),
      mul_nonneg (pow_nonneg hx.le k) hx.le]
  · nlinarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg hx.le k), pow_nonneg hx.le k,
      abs_nonneg (log x)]

end OrdinaryLieb.Radial
