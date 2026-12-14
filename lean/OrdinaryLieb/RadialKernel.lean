module
public import OrdinaryLieb.LogMoment
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Laplace transform of the occupation increment. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real MeasureTheory Set Filter

theorem transform (k : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ x, x^k * exp (-(t+x)*u) ∂ν) =
      exp (-t*u) * (k.factorial:ℝ)/(1+u)^(k+1) := by
  rw [ν_int]
  have H := integral_comp_mul_left_Ioi
    (fun x => exp (-x) * x^k) 0 (show 0 < 1+u by positivity)
  rw [mul_zero,smul_eq_mul, ← ν_int (fun x => x^k),pow_int] at H
  calc
    _ = ∫ x in Ioi (0:ℝ), (exp (-t*u) / (1+u)^k) *
        (exp (-((1+u)*x)) * ((1+u)*x)^k) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [mul_pow,mul_left_comm (exp (-x)), ← exp_add]
      rw [show -x + -(t+x)*u = -t*u + -((1+u)*x) by ring, exp_add]
      field_simp
    _ = _ := by
      rw [integral_const_mul,H,pow_succ]
      field_simp

theorem D_transform (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    D k t = ∫ u in Ioi 0, exp (-t*u)/(1+u)^(k+2) := by
  let f := fun x u : ℝ => x^(k+1) * exp (-(t+x)*u)
  have he (x : ℝ) (hx : 0 < x) :
      (∫ u in Ioi 0, f x u) = x^(k+1)/(t+x) := by
    unfold f
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(t+x)<0)]
    rw [mul_zero, exp_zero,neg_div_neg_eq, mul_one_div]
  have hi : Integrable (Function.uncurry f) (ν.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff (by unfold f Function.uncurry; fun_prop)]
    constructor
    · filter_upwards [pos_ae] with x hx
      exact (integrableOn_exp_mul_Ioi (by linarith : -(t+x)<0) 0).const_mul (x^(k+1))
    · apply (pow_div_ok k ht).congr
      filter_upwards [pos_ae] with x hx
      rw [← he x hx]
      apply integral_congr_ae
      exact Eventually.of_forall fun u => (Real.norm_of_nonneg
        (by unfold Function.uncurry f; positivity : 0 ≤ Function.uncurry f (x,u))).symm
  have hx : (∫ x, x^(k+1)/(t+x) ∂ν) = ∫ x, (∫ u in Ioi 0, f x u) ∂ν := by
    apply integral_congr_ae
    filter_upwards [pos_ae] with x h
    exact (he x h).symm
  unfold D
  rw [hx,integral_integral_swap hi, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have h : 0 < u := hu
  dsimp only [f]
  rw [transform _ _ h]
  have : 0 < ((k+1).factorial:ℝ) := by positivity
  field_simp

def kernel (p t u : ℝ) := exp (-t*u/(p-u))

theorem unit_D (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    D k t = ∫ u in Ioo (0:ℝ) 1, (1-u)^k * kernel 1 t u := by
  let g := fun u : ℝ => u/(1+u)
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt g (1/(1+u)^2) (Ioi 0) u := by
    intro u hu
    have h : 0 < u := hu
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 1) (by positivity) using 1
    ring
  have hin : InjOn g (Ioi 0) := by
    intro x hx y hy he
    have : (0:ℝ) < x := hx
    have : (0:ℝ) < y := hy
    unfold g at he
    field_simp at he
    linarith
  have hset : g '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      have : 0 < u := hu
      unfold g
      exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
    · intro hx
      have h1 := hx.1
      have h2 := sub_pos.mpr hx.2
      refine ⟨x/(1-x),by exact div_pos h1 h2,?_⟩
      unfold g
      field_simp
      ring
  rw [D_transform _ ht, ← hset,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have : 0 < u := hu
  dsimp only [kernel,g]
  rw [abs_of_nonneg (by positivity),smul_eq_mul,show 1-u/(1+u)=1/(1+u) by field_simp; ring,
    show -t*(u/(1+u))/(1/(1+u)) = -t*u by field_simp,div_pow,pow_add,one_pow]
  field_simp

end OrdinaryLieb.Radial
