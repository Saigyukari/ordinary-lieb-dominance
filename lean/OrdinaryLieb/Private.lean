module
public import OrdinaryLieb.Ensemble

/-! Independent private modes realize label retention exactly. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset ComplexConjugate Filter

theorem affine_int (a b : ℂ) :
    (∫ z, ‖a+b*z‖^2 ∂γ) = ‖a‖^2+‖b‖^2 := by
  have hi := ((Moments.const a).add (lin_moments (fun _ : Unit => b))).norm.pow 2
  have h := transfer (measurePreserving_piUnique (fun _ : Unit => γ)).symm
    hi.int.aestronglyMeasurable
  rw [shifted_power] at h
  simpa [lin,energy,MeasurableEquiv.piUnique] using h

theorem factor_int (r : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (a : ℂ) :
    (∫ z, factor r ((√q:ℂ)*a+(√(1-q):ℂ)*z) ∂γ) = factor (r*q) a := by
  unfold factor
  have hi := (Moments.const ((√q:ℂ)*a)).add (scalar.cmul (√(1-q):ℂ))
  rw [integral_add (integrable_const _) ((hi.norm.pow 2).cmul r).int,integral_const_mul,
    affine_int,integral_const,probReal_univ,one_smul,norm_mul,mul_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt hq.1,sq_sqrt (sub_nonneg.mpr hq.2)]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def padded (a : κ → ι → ℂ) (q : κ → ℝ) (i : κ) : ι ⊕ κ → ℂ :=
  Sum.elim (fun j => (√(q i):ℂ)*a i j) (fun l => if i = l then (√(1-q i):ℂ) else 0)

theorem padded_lin (a : κ → ι → ℂ) (q : κ → ℝ) (i : κ) (g : ι → ℂ) (v : κ → ℂ) :
    lin (padded a q i) (Sum.elim g v) =
      (√(q i):ℂ)*lin (a i) g+(√(1-q i):ℂ)*v i := by
  simp [lin,padded,Fintype.sum_sum_type,ite_mul,mul_assoc,mul_sum]

theorem padded_corr (a : κ → ι → ℂ) (q : κ → ℝ) {i j : κ} (hne : i ≠ j) :
    corr (padded a q i) (padded a q j) =
      (√(q i):ℂ)*(√(q j):ℂ)*corr (a i) (a j) := by
  unfold corr padded
  rw [Fintype.sum_sum_type]
  simp [ite_mul,Ne.symm hne,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem padded_energy {a : κ → ι → ℂ} {q : κ → ℝ}
    (ha : ∀ i, energy (a i) = 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (i : κ) :
    energy (padded a q i) = 1 := by
  have h := ha i
  unfold energy at *
  simp [padded,Fintype.sum_sum_type,apply_ite norm,ite_pow,mul_pow,
    ← mul_sum, h,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hq i).1,
    sq_sqrt (sub_nonneg.mpr (hq i).2)]

omit [Fintype ι] in
theorem private_integrals (s : Finset κ) (f : κ → ℂ → ℝ) :
    (∫ v, ∏ i ∈ s, f i (v i) ∂law κ) = ∏ i ∈ s, ∫ z, f i z ∂γ := by
  have h := integral_fintype_prod_eq_prod (μ:=fun _ : κ => γ)
    (fun i z => if i ∈ s then f i z else 1)
  simp_rw [Fintype.prod_ite_mem] at h
  rw [h,← Fintype.prod_ite_mem s (fun i => ∫ z, f i z ∂γ)]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp_all

theorem avg_pad (a : κ → ι → ℂ) {q : κ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (r : κ → ℝ) (s : Finset κ) :
    avg (padded a q) r s = avg a (fun i => r i*q i) s := by
  have hi := (block_ok (padded a q) r s).int
  have h := (join_law ι κ).integrable_comp hi.aestronglyMeasurable |>.mpr hi
  unfold avg
  rw [← transfer (join_law ι κ) hi.aestronglyMeasurable]
  dsimp only [Function.comp_def] at h
  rw [integral_prod _ h]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only [block]
  simp_rw [padded_lin]
  rw [private_integrals s (fun i z => factor (r i) ((√(q i):ℂ)*lin (a i) g +
    (√(1-q i):ℂ)*z))]
  exact prod_congr rfl fun i _ => factor_int _ (hq i) _

end OrdinaryLieb.Gauss
