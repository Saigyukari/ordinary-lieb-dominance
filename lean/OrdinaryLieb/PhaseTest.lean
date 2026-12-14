module
public import OrdinaryLieb.Splitter
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! A radial inequality valid at each occupation extends to any product
of positive offsets plus squares of complex affine forms. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Finset Polynomial

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {Z : α → ℂ} {W : α → ℝ} [IsProbabilityMeasure μ]

structure PhaseTest (μ : Measure α) (Z : α → ℂ) (W : α → ℝ) : Prop where
  coord : Moments μ Z
  ok : Weight μ W
  rot : Circular μ Z W
  bound : ∀ k : ℕ, 0 ≤ ∫ z, (‖Z z‖^2)^k * W z ∂μ

theorem PhaseTest.poly (h : PhaseTest μ Z W) (P : Polynomial ℂ) :
    0 ≤ ∫ z, ‖P.eval (Z z)‖^2 * W z ∂μ := by
  have he (z : ℂ) : P.eval z = series (range (P.natDegree+1)) P.coeff z :=
    Polynomial.eval_eq_sum_range _
  simp_rw [he,phase_integral h.coord h.ok h.rot]
  exact sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (h.bound k)

theorem poly_moments (h : Moments μ Z) (P : Polynomial ℂ) :
    Moments μ (fun z => P.eval (Z z)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact Moments.sum _ (fun i _ => (h.pow i).cmul _)

theorem PhaseTest.products (h : PhaseTest μ Z W)
    (s : Finset ι) (a b : ι → ℂ) (d : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) :
    0 ≤ ∫ z, (∏ i ∈ s, (d i+‖a i + b i * Z z‖^2))*W z ∂μ := by
  classical
  let F := fun i : ι => C (a i)+C (b i)*X
  let P := fun t : Finset ι => ∏ i ∈ s \ t, F i
  have he (z : α) : (∏ i ∈ s, (d i+‖a i + b i * Z z‖^2))*W z =
      ∑ t ∈ s.powerset, (∏ i ∈ t, d i) * (‖(P t).eval (Z z)‖^2 * W z) := by
    rw [prod_add,sum_mul]
    apply sum_congr rfl
    intro t _
    simp [P,F,Polynomial.eval_prod,norm_prod,prod_pow,mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum]
  · refine sum_nonneg fun t ht => ?_
    rw [integral_const_mul]
    exact mul_nonneg (prod_nonneg (fun i hi => hd i (mem_powerset.mp ht hi))) (h.poly _)
  intro t _
  exact (h.ok.int ((poly_moments h.coord (P t)).norm.pow 2)).const_mul _

end OrdinaryLieb.Gauss
