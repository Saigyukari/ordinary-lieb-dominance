module
public import OrdinaryLieb.GaussianLaw

/-! Integrability and normalizations of logarithms, including at zero offset. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Filter

theorem transfer {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} (h : MeasurePreserving f μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

theorem log_two_aux {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    (log (t+x))^2 ≤ (t+x)^2+16*x^(-(1/2):ℝ) := by
  have he : 0 ≤ x^(-(1/2):ℝ) := by positivity
  rcases le_total 0 (log (t+x)) with h|h
  · exact (pow_le_pow_left₀ h ((log_le_sub_one_of_pos (by positivity :
      0 < t+x)).trans (by linarith)) 2).trans (le_add_of_nonneg_right (by positivity))
  have hu := log_le_sub_one_of_pos (rpow_pos_of_pos hx (-(1/4):ℝ))
  rw [log_rpow hx] at hu
  have hl : -log (t+x) ≤ 4*x^(-(1/4):ℝ) := by
    linarith [log_le_log hx (show x ≤ t+x by linarith)]
  have hb := pow_le_pow_left₀ (neg_nonneg.mpr h) hl 2
  rw [neg_sq,mul_pow,← Real.rpow_mul_natCast hx.le] at hb
  norm_num at hb
  linarith [sq_nonneg (t+x)]

theorem log_two {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x => log (t+x)) 2 Radial.ν := by
  rw [memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; fun_prop)]
  have ha : Integrable (fun x => x^(-(1/2):ℝ)) Radial.ν := by
    rw [Radial.ν_integrable]
    convert GammaIntegral_convergent (by norm_num : (0:ℝ)<1/2) using 1
    norm_num
  have hb : Integrable (fun x => (t+x)^2) Radial.ν := by
    simp_rw [add_sq]
    have hm : Integrable (fun x => x) Radial.ν := by simpa using Radial.pow_ok 1
    exact ((integrable_const _).add (hm.const_mul _)).add (Radial.pow_ok 2)
  refine (hb.add (ha.const_mul 16)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [Radial.pos_ae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact log_two_aux hx ht

theorem log_gamma {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun z => log (t+‖z‖^2)) 2 γ :=
  (log_two ht).comp_measurePreserving radial_law

theorem gamma_pos : ∀ᵐ z ∂γ, 0 < ‖z‖^2 :=
  radial_law.quasiMeasurePreserving.ae Radial.pos_ae

theorem gamma_zero : ∀ᵐ z ∂γ, z ≠ 0 := by
  filter_upwards [gamma_pos] with z hz
  intro h
  simp [h] at hz

theorem log_gamma_mean (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, (‖z‖^2)^k*log (t+‖z‖^2) ∂γ) = k.factorial*Radial.L k t := by
  rw [transfer radial_law (Radial.pow_log_ok k ht).aestronglyMeasurable, Radial.L]
  exact (mul_div_cancel₀ _ (by positivity : (k.factorial:ℝ) ≠ 0)).symm

theorem power_mean (k : ℕ) : (∫ z, (‖z‖^2)^k ∂γ) = (k.factorial:ℝ) := by
  rw [transfer radial_law (Radial.pow_ok k).aestronglyMeasurable, Radial.pow_int]

theorem scaled_log {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (fun z : ℂ => log (t+‖(√b:ℂ)*z‖^2)) =ᵐ[γ]
      fun z => log b + log (t/b+‖z‖^2) := by
  filter_upwards [gamma_pos] with z hz
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hb.le,
    ← log_mul hb.ne' (by positivity),mul_add,mul_div_cancel₀ _ hb.ne']

theorem scaled_log_mean {b : ℝ} (hb : 0 < b) :
    (∫ z, log (‖(√b:ℂ)*z‖^2) ∂γ) = log b - eulerMascheroniConstant := by
  have hl := log_gamma (le_refl (0:ℝ))
  have h := scaled_log hb (le_refl 0)
  have hm := log_gamma_mean 0 (le_refl 0)
  simp only [zero_div,zero_add, pow_zero, one_mul,Nat.factorial_zero,Nat.cast_one] at h hm hl
  rw [integral_congr_ae h,integral_add (integrable_const _)
    (hl.integrable (by norm_num)),hm,Radial.L_origin]
  simp [sub_eq_add_neg]

end OrdinaryLieb.Gauss
