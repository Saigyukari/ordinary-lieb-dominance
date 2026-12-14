module
public import OrdinaryLieb.SiteIntegral

/-! A translation identity for the standard Gaussian, with explicit control
of the integrability of the change of density. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Filter TauCeti.Probability
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

def density (g : ι → ℂ) := exp (-energy g) / Real.pi^Fintype.card ι

theorem gaussian_integral (f : (ι → ℂ) → ℝ) :
    (∫ g, f g ∂law ι) = ∫ g, density g*f g := by
  classical
  unfold law
  rw [← properComplexGaussianMeasure_zero_one_eq_pi,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    integral_withDensity_eq_integral_toReal_smul (measurable_properComplexGaussianPDF _ _)
      (Eventually.of_forall (fun _ => lt_top_iff_ne_top.mpr (properComplexGaussianPDF_ne_top _ _ _)))]
  simp [toReal_properComplexGaussianPDF,properComplexGaussianPDFReal_one,density,energy]

theorem gaussian_ok {f : (ι → ℂ) → ℝ} :
    Integrable f (law ι) ↔ Integrable (fun g => density g*f g) := by
  classical
  unfold law
  rw [← properComplexGaussianMeasure_zero_one_eq_pi,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_properComplexGaussianPDF _ _).aemeasurable
      (Eventually.of_forall (fun _ => lt_top_iff_ne_top.mpr (properComplexGaussianPDF_ne_top _ _ _)))]
  simp [toReal_properComplexGaussianPDF,properComplexGaussianPDFReal_one,density,energy]

def translate (f : (ι → ℂ) → ℝ) (u g : ι → ℂ) :=
  exp (energy g-energy (g+u))*f (g+u)

theorem density_translate (f : (ι → ℂ) → ℝ) (u g : ι → ℂ) :
    density g*translate f u g = density (g+u)*f (g+u) := by
  unfold density translate
  rw [← mul_assoc,div_mul_eq_mul_div,← exp_add]
  ring_nf

theorem translate_int (f : (ι → ℂ) → ℝ) (u : ι → ℂ) :
    (∫ g, translate f u g ∂law ι) = ∫ g, f g ∂law ι := by
  rw [gaussian_integral,gaussian_integral f]
  simp_rw [density_translate]
  exact integral_add_right_eq_self (fun g => density g*f g) u

theorem translate_ok {f : (ι → ℂ) → ℝ} (hf : Integrable f (law ι)) (u : ι → ℂ) :
    Integrable (translate f u) (law ι) := by
  rw [gaussian_ok]
  simp_rw [density_translate]
  exact (gaussian_ok.mp hf).comp_add_right u

variable {η : Type*} [Fintype η] {f : (ι → ℂ) → ℝ} {A : (η → ℂ) → ι → ℂ}

theorem translate_prod_ok (hcont : Continuous f) (hf : Integrable f (law ι))
    (hpos : ∀ g, 0 ≤ f g) (hA : Continuous A) :
    Integrable (fun w => translate f (A w.2) w.1) ((law ι).prod (law η)) := by
  rw [integrable_prod_iff' (by unfold translate energy;fun_prop)]
  constructor
  · exact Eventually.of_forall (fun v => translate_ok hf (A v))
  apply (integrable_const (∫ g, f g ∂law ι)).congr
  refine Eventually.of_forall fun v => ?_
  dsimp only
  rw [← translate_int f (A v)]
  apply integral_congr_ae
  exact Eventually.of_forall fun g =>
    (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hpos _))).symm

theorem translate_prod (hcont : Continuous f) (hf : Integrable f (law ι))
    (hpos : ∀ g, 0 ≤ f g) (hA : Continuous A) :
    (∫ w, translate f (A w.2) w.1 ∂(law ι).prod (law η)) = ∫ g, f g ∂law ι := by
  rw [integral_prod_symm _ (translate_prod_ok hcont hf hpos hA)]
  simp_rw [translate_int]
  simp

theorem lin_ne_zero {a : ι → ℂ} (ha : 0 < energy a) : ∀ᵐ g ∂law ι, lin a g ≠ 0 := by
  have h : MeasurePreserving (lin a) (law ι)
      (γ.map (fun z => (√(energy a):ℂ)*z)) := ⟨by fun_prop,lin_law a⟩
  apply h.quasiMeasurePreserving.ae (p := fun z => z ≠ 0)
  rw [ae_map_iff (by fun_prop) (by measurability)]
  filter_upwards [gamma_zero] with z hz
  exact mul_ne_zero (by exact_mod_cast (sqrt_pos_of_pos ha).ne') hz

theorem shift_ne_zero {a : ι → ℂ} (ha : energy a = 1) (b : η → ℂ) :
    ∀ᵐ w ∂(law ι).prod (law η), lin a w.1 + lin b w.2 ≠ 0 := by
  have hn : 0 < energy (Sum.elim a b) := by
    have h : energy (Sum.elim a b) = energy a+energy b := by simp [energy,Fintype.sum_sum_type]
    rw [h,ha]
    linarith [energy_nonneg b]
  have h := (join_law ι η).quasiMeasurePreserving.ae (lin_ne_zero hn)
  simpa [lin,Fintype.sum_sum_type] using h

end OrdinaryLieb.Gauss
