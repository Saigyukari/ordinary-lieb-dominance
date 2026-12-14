module
public import OrdinaryLieb.Occupation

/-! Norms of one and two creations, and of two annihilations. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock
open Gauss MeasureTheory Polynomial Finset ComplexConjugate

def massAt (f : Poly) (d : ℕ) := ∫ z, ‖(X^d*f).eval z‖^2 ∂γ
def ampAt (f : Poly) (j : ℕ) := ‖f.coeff j‖^2*(j.factorial:ℝ)

theorem massAt_nn (f : Poly) (d : ℕ) : 0 ≤ massAt f d :=
  integral_nonneg fun _ => sq_nonneg _

theorem massAt_sum (f : Poly) (d : ℕ) : massAt f d =
    ∑ j ∈ range (f.natDegree+1), ‖f.coeff j‖^2*((j+d).factorial:ℝ) := by
  have h := phase_integral scalar (Weight.of_two (((scalar.norm.pow 2).pow d).two))
    (circular_scalar (f:=fun t => t^d)) (range (f.natDegree+1)) f.coeff
  have he (z : ℂ) : series (range (f.natDegree+1)) f.coeff z = f.eval z :=
    (Polynomial.eval_eq_sum_range _).symm
  have hm (j : ℕ) : (∫ z, (‖z‖^2)^j*(‖z‖^2)^d ∂γ) = ((j+d).factorial:ℝ) := by
    simp_rw [← pow_add,power_mean]
  simp_rw [he,hm] at h
  rw [← h]
  unfold massAt
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [eval_mul,eval_pow,eval_X,norm_mul,norm_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm d,
    mul_comm]

theorem massAt_zero (f : Poly) :
    massAt f 0 = ∑ j ∈ range (f.natDegree+1), ampAt f j := by simp [massAt_sum,ampAt]
theorem massAt_one (f : Poly) :
    massAt f 1 = ∑ j ∈ range (f.natDegree+1), (j+1:ℝ)*ampAt f j := by
  rw [massAt_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.factorial_succ,ampAt]
  push_cast
  ring
theorem massAt_two (f : Poly) :
    massAt f 2 = ∑ j ∈ range (f.natDegree+1), (j+1:ℝ)*(j+2:ℝ)*ampAt f j := by
  rw [massAt_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.factorial_succ,Nat.factorial_succ,ampAt]
  push_cast
  ring

theorem form_power (f g : Poly) :
    form f (X^2*g) = form f.derivative.derivative g := by
  rw [form_swap,sq,mul_assoc,form_X,form_X,← form_swap]

theorem form_self (f : Poly) : form f f = (massAt f 0:ℂ) := by
  simp [massAt,form_diag]

theorem form_base (f : Poly) : form f (X*f.derivative) = (massAt f.derivative 0:ℂ) := by
  rw [form_swap,form_X,form_self,Complex.conj_ofReal]

theorem form_twice (f : Poly) :
    massAt f 2 = 2*massAt f 0+4*massAt f.derivative 0+massAt f.derivative.derivative 0 := by
  apply Complex.ofReal_injective
  have h : (massAt f 2:ℂ) = form (X^2*f) (X^2*f) := (form_diag _).symm
  rw [h,form_swap,form_power]
  have he : (X^2*f).derivative.derivative =
      (f+f) + ((X*f.derivative+X*f.derivative)+(X*f.derivative+X*f.derivative)) +
        X^2*f.derivative.derivative := by
    simp [sq,derivative_mul]
    ring
  rw [he]
  simp only [form_add_left,form_X,form_self,Complex.conj_ofReal,map_add,
    ← form_swap f (X^2*_)]
  rw [form_power,form_self]
  push_cast
  ring

theorem massAt_annihilate (f : Poly) :
    massAt f.derivative.derivative 0 =
      ∑ j ∈ range (f.natDegree+1), (j:ℝ)*(j-1:ℝ)*ampAt f j := by
  have h : massAt f 1 = massAt f 0+massAt f.derivative 0 := by
    simpa [massAt,mul_pow] using number f
  rw [show massAt f.derivative.derivative 0 = massAt f 2-4*massAt f 1+2*massAt f 0
    by linarith only [h,form_twice f]]
  rw [massAt_two,massAt_one,massAt_zero,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem column {m x : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (hx : 0 ≤ x) (f : Poly) :
    0 ≤ 5*((P m)^2*head (shift m) x*massAt f 0 +
        (Q m)^2*(massAt f 2 - θ (shift m) x * massAt f.derivative.derivative 0)) -
      8*(P m*(x+1)*massAt f 0+Q m*massAt f 1)+3*massAt f 0 := by
  rw [massAt_zero,massAt_one,massAt_two,massAt_annihilate]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro j _
  have h := occupation hm hu hx (Nat.cast_nonneg (α:=ℝ) j)
  unfold tail at h
  linarith only [mul_nonneg h (show 0 ≤ ampAt f j by unfold ampAt;positivity)]

end OrdinaryLieb.Fock
