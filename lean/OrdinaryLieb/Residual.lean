module
public import OrdinaryLieb.Fock
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! A pointwise completion of squares for a product of affine factors. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock
open MeasureTheory Finset ComplexConjugate Polynomial
open Gauss

theorem norm_cast (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z*conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem completion {d : ℝ} (hd : 0 ≤ d) (l x b f : ℂ) :
    let p := d+‖l‖^2
    p*‖x+(conj l*b/(p:ℂ))*f‖^2+(‖b‖^2*d/p)*‖f‖^2 ≤ d*‖x‖^2+‖l*x+b*f‖^2 := by
  intro p
  by_cases hp : p = 0
  · rw [hp,zero_mul,div_zero,zero_mul,add_zero]
    positivity
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  apply le_of_eq
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,norm_cast,map_add,
    map_div₀,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  have he : (p:ℂ) = (d:ℂ)+l*conj l := by
    rw [← norm_cast,← Complex.ofReal_add]
  field_simp
  rw [he]
  ring

def affine (a b : ℂ) : Poly := C a+C b*X
def factorP (d : ℝ) (a b z : ℂ) := ‖a+b*z‖^2+d
def variance (d : ℝ) (a b z : ℂ) := ‖b‖^2 * d / factorP d a b z

variable {κ : Type*} [DecidableEq κ]

def combine (a b : κ → ℂ) (s : Finset κ) := ∏ i ∈ s, affine (a i) (b i)
def mass (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) (z : ℂ) :=
  ∏ i ∈ s, factorP (d i) (a i) (b i) z
def pool (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) (A z : ℂ) :=
  ∑ t ∈ s.powerset, (∏ j ∈ s\t, d j) * ‖residual (combine a b t) A z‖^2

omit [DecidableEq κ] in
theorem eval_combine (a b : κ → ℂ) (s : Finset κ) (z : ℂ) :
    (combine a b s).eval z = ∏ i ∈ s, (a i+b i*z) := by
  simp [combine,affine,Polynomial.eval_prod]

theorem sum_mass (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) (z : ℂ) :
    mass a b d s z = ∑ t ∈ s.powerset,
      (∏ j ∈ s\t, d j) * ‖(combine a b t).eval z‖^2 := by
  unfold mass factorP
  rw [prod_add]
  apply sum_congr rfl
  intro t _
  rw [eval_combine,norm_prod,prod_pow,mul_comm]

theorem factor_step (a b A z : ℂ) (f : Poly) :
    residual (affine a b * f) A z =
      (a+b*z)*residual f A z + b*f.eval z := by
  simp [affine,residual,derivative_mul]
  ring

theorem pool_insert (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) {i : κ} (hi : i ∉ s)
    (hd : ∀ j, 0 ≤ d j) (A z : ℂ) :
    let l := a i+b i*z
    let p := factorP (d i) (a i) (b i) z
    p * pool a b d s (A-conj l*b i/(p:ℂ)) z +
      variance (d i) (a i) (b i) z * mass a b d s z ≤ pool a b d (insert i s) A z := by
  intro l p
  unfold pool
  rw [sum_mass,sum_powerset_insert hi,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have hj : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  have hh : i ∉ s\t := fun h => hi (mem_sdiff.mp h).1
  have hf := completion (hd i) l (residual (combine a b t) A z) (b i) ((combine a b t).eval z)
  dsimp only at hf
  rw [show d i+‖l‖^2 = p by unfold p factorP l;ring] at hf
  have hr : residual (combine a b t) (A-conj l*b i/(p:ℂ)) z =
      residual (combine a b t) A z+conj l*b i/(p:ℂ)*(combine a b t).eval z := by
    unfold residual
    ring
  rw [insert_sdiff_of_notMem _ hj,insert_sdiff_insert,sdiff_insert_of_notMem hi,
    prod_insert hh,show combine a b (insert i t) = affine (a i) (b i)*combine a b t by
      unfold combine;rw [prod_insert hj],factor_step,hr]
  change p*_+(‖b i‖^2*d i/p)*_ ≤ _ + _ * ‖l*_+_‖^2
  linarith only [mul_le_mul_of_nonneg_left hf
    (prod_nonneg (s:=s\t) (fun j _ => hd j))]

theorem pool_bound (a b : κ → ℂ) (d : κ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (s : Finset κ) (A z : ℂ) :
    ∑ i ∈ s, variance (d i) (a i) (b i) z * mass a b d (s.erase i) z ≤
      pool a b d s A z := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [pool,combine,residual]
  | @insert i s hi ih =>
    apply le_trans _ (pool_insert a b d s hi hd A z)
    rw [sum_insert hi,erase_insert hi,add_comm]
    apply add_le_add_left
    have he (j : κ) (hj : j ∈ s) :
        mass a b d ((insert i s).erase j) z =
          factorP (d i) (a i) (b i) z * mass a b d (s.erase j) z := by
      have hne : i ≠ j := by rintro rfl;exact hi hj
      unfold mass
      rw [erase_insert_of_ne hne,prod_insert (fun h => hi (mem_of_mem_erase h))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih _)
      (add_nonneg (sq_nonneg _) (hd i)))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl (fun j hj => by rw [he _ hj,mul_left_comm];rfl))


theorem pool_ok (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) (c : ℝ) :
    Moments γ (fun z => pool a b d s (c*conj z) z) :=
  Moments.sum _ (fun t _ => (residual_ok (combine a b t) c).cmul (∏ j ∈ s\t, d j))

theorem pool_eq (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) (c : ℝ) :
    (∫ z, pool a b d s (c*conj z) z ∂γ) =
      ∫ z, profile c z * mass a b d s z ∂γ := by
  simp_rw [pool,sum_mass,mul_sum]
  rw [integral_finsetSum _ (fun t _ => (residual_ok _ c).int.const_mul _),
    integral_finsetSum _ (fun t _ => ((profile_ok c).mul
      (((eval_ok _).norm.pow 2).cmul _)).int)]
  apply sum_congr rfl
  intro t _
  rw [integral_const_mul,residual_integral,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun z => mul_left_comm _ _ _))

omit [DecidableEq κ] in
theorem mass_ok (a b : κ → ℂ) (d : κ → ℝ) (s : Finset κ) :
    Moments γ (mass a b d s) :=
  Moments.prod s fun i _ =>
    ((((Moments.const (a i)).add (scalar.cmul (b i))).norm.pow 2).add (Moments.const _))

theorem pool_ineq (a b : κ → ℂ) (d : κ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (s : Finset κ) (c : ℝ) :
    (∫ z, ∑ i ∈ s, variance (d i) (a i) (b i) z * mass a b d (s.erase i) z ∂γ) ≤
    ∫ z, profile c z * mass a b d s z ∂γ := by
  rw [← pool_eq]
  apply integral_mono_of_nonneg _ (pool_ok _ _ _ _ _).int
  · exact Filter.Eventually.of_forall fun z => pool_bound a b d hd s _ z
  refine Filter.Eventually.of_forall fun z => sum_nonneg fun i _ => ?_
  unfold variance
  exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (hd i))
    (add_nonneg (sq_nonneg _) (hd i)))
    (prod_nonneg fun j _ => add_nonneg (sq_nonneg _) (hd j))

end OrdinaryLieb.Fock
