module
public import OrdinaryLieb.Reciprocal

/-! Lift a scalar radial test through the actual affine Gram product. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Filter

variable {ι κ : Type*} [Fintype ι] {a : κ → ι → ℂ} {q : κ → ℝ}
  {u : ι → ℂ} {W : ℂ → ℝ}

theorem affine_factor {r : ℝ} (hr : 0 ≤ r) (a b z : ℂ) :
    factor r (a+b*z) = (1-r)+‖(√r:ℂ)*a+(√r:ℂ)*b*z‖^2 := by
  rw [mul_assoc,← mul_add,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hr]
  rfl

theorem radial_lift (hu : energy u = 1) (a : κ → ι → ℂ) {q : κ → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset κ)
    (hw : PhaseTest γ (fun z => z) W) (hw' : Moments γ W) :
    0 ≤ ∫ g, block a q s g * W (lin u g) ∂law ι := by
  rw [← integral_zero (μ:=law ι) (G:=ℝ)]
  apply resample hu (integrable_zero _ _ _) ((block_ok _ _ _).mul (hw'.comp (unit_law hu))).int
  intro g
  let A j := (√(q j):ℂ)*(lin (a j) g-lin u g*corr (a j) u)
  let B j := (√(q j):ℂ)*corr (a j) u
  have he (i : κ) (z : ℂ) :
      factor (q i) (lin (a i) (refresh u g z)) = (1-q i) + ‖A i+B i*z‖^2 := by
    rw [lin_refresh,show lin (a i) g+(z-lin u g)*corr (a i) u =
      (lin (a i) g-lin u g*corr (a i) u)+corr (a i) u*z by ring,affine_factor (hq i).1]
  simp only [Pi.zero_apply,integral_zero,refresh_self hu,block,he]
  exact hw.products s A B (fun j => 1-q j) (fun j _ => sub_nonneg.mpr (hq j).2)

def recipTest (r : ℝ) (z : ℂ) := (factor r z)⁻¹ - V r + ell r*(factor r z-1)

theorem factor_ok (r : ℝ) : Moments γ (factor r) :=
  (Moments.const (1-r)).add ((scalar.norm.pow 2).cmul r)

theorem recipTest_ok {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) : Moments γ (recipTest r) :=
  ((recip_moments hr hu).sub (Moments.const _)).add
    (((factor_ok r).sub (Moments.const _)).cmul _)

theorem recipTest_bound {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    PhaseTest γ (fun z => z) (recipTest r) := by
  refine ⟨scalar,Weight.of_two (recipTest_ok hr hu).two,?_,fun k => ?_⟩
  · exact circular_scalar (f:=fun x => (weight r x)⁻¹ - V r + ell r*(weight r x-1))
  have h := ((mean_recip hr hu k).sub ((Radial.Mean.pow k).mul (V r))).add
    (((mean_weight r k).sub (Radial.Mean.pow k)).mul (ell r))
  have hh := h.congr (v := fun x => x^k*((weight r x)⁻¹ - V r + ell r*(weight r x-1)))
    (fun x _ => by ring)
  have he := (transfer radial_law hh.ok.aestronglyMeasurable).trans hh.eq
  apply le_trans _ he.ge
  linarith only [reciprocal_le hr hu k]

theorem reciprocal_block [DecidableEq κ] (hu : energy u = 1) (a : κ → ι → ℂ)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset κ) {j : κ}
    (hj : j ∉ s) (he : a j = u) (hr : q j < 1) :
    ((V (q j)+ell (q j))*avg a q s - ell (q j)*avg a q (insert j s)) ≤
      ∫ g, (factor (q j) (lin u g))⁻¹ * block a q s g ∂law ι := by
  have h0 := (hq j).1
  have h := radial_lift hu a hq s (recipTest_bound h0 hr) (recipTest_ok h0 hr)
  have hl := ((inv_factor_ok u h0 hr).mul (block_ok a q s)).int
  have hp := ((block_ok a q s).cmul (V (q j)+ell (q j))).sub
    ((block_ok a q (insert j s)).cmul (ell (q j)))
  have ht (g : ι → ℂ) :
      block a q s g * recipTest (q j) (lin u g) =
      (factor (q j) (lin u g))⁻¹ * block a q s g -
        ((V (q j)+ell (q j))*block a q s g-ell (q j)*block a q (insert j s) g) := by
    unfold recipTest block
    rw [prod_insert hj,he]
    ring
  simp_rw [ht] at h
  rw [integral_sub hl hp.int,integral_sub ((block_ok a q s).cmul _).int
    ((block_ok a q (insert j s)).cmul _).int,integral_const_mul,integral_const_mul] at h
  exact sub_nonneg.mp h

end OrdinaryLieb.Gauss
