module
public import OrdinaryLieb.Private
public import Mathlib.Algebra.Polynomial.Derivative

/-! Creation and annihilation in one standard complex coordinate. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock
open MeasureTheory Finset ComplexConjugate Polynomial TauCeti.Probability
open Gauss
abbrev Poly := Polynomial ℂ

theorem eval_ok (p : Poly) : Moments γ (fun z => p.eval z) := poly_moments scalar p

def form (p q : Poly) := ∫ z, p.eval z * conj (q.eval z) ∂γ

theorem form_ok (p q : Poly) :
    Integrable (fun z => p.eval z * conj (q.eval z)) γ :=
  ((eval_ok p).mul (eval_ok q).star).int

theorem form_add_left (p q r : Poly) : form (p+q) r = form p r + form q r := by
  unfold form
  simp_rw [eval_add,add_mul,integral_add (form_ok p r) (form_ok q r)]

theorem form_add_right (p q r : Poly) : form p (q+r) = form p q + form p r := by
  unfold form
  simp_rw [eval_add,map_add,mul_add,integral_add (form_ok p q) (form_ok p r)]

theorem form_swap (p q : Poly) : form p q = conj (form q p) := by
  unfold form
  rw [← integral_conj]
  simp [mul_comm]

theorem form_diag (p : Poly) : form p p = ((∫ z, ‖p.eval z‖^2 ∂γ : ℝ):ℂ) := by
  unfold form
  rw [← integral_complex_ofReal]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem form_monomial (a b : ℂ) (i j : ℕ) :
    form (C a * X^i) (C b * X^j) =
      a * conj b * (if i = j then (i.factorial:ℂ) else 0) := by
  unfold form
  simp_rw [eval_mul,eval_C,eval_pow,eval_X,map_mul,map_pow]
  rw [← integral_pow_mul_conj_pow_properComplexGaussianScalar i j,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by dsimp only;ring

theorem form_X (p q : Poly) : form (X*p) q = form p (derivative q) := by
  induction p using Polynomial.induction_on' with
  | add p q h1 h2 => rw [mul_add,form_add_left,form_add_left,h1,h2]
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add p q h1 h2 => rw [map_add,form_add_right,form_add_right,h1,h2]
    | monomial j b =>
      rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,derivative_C_mul_X_pow,
        show (X * (C a * X^i):Poly) = C a * X^(i+1) by rw [pow_succ];ring,
        form_monomial,form_monomial]
      cases j with
      | zero => simp
      | succ j =>
        simp [Nat.factorial_succ]
        split <;> simp_all
        ring

theorem number (p : Poly) :
    (∫ z, ‖z‖^2 * ‖p.eval z‖^2 ∂γ) =
      (∫ z, ‖p.eval z‖^2 ∂γ)+(∫ z, ‖p.derivative.eval z‖^2 ∂γ) := by
  have h := form_X p (X*p)
  rw [derivative_mul,derivative_X,one_mul,form_add_right,form_swap p (X*_), form_X p.derivative p,
    form_diag,form_diag,form_diag] at h
  simp [mul_pow] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add]
  exact h

theorem diagonal_cross (p : Poly) :
    (∫ z, (z*p.derivative.eval z * conj (p.eval z)).re ∂γ) =
      ∫ z, ‖p.derivative.eval z‖^2 ∂γ := by
  have h := form_X p.derivative p
  rw [form_diag] at h
  have hl := congrArg Complex.re h
  rw [Complex.ofReal_re] at hl
  change (∫ z, RCLike.re (z*p.derivative.eval z * conj (p.eval z)) ∂γ) = _
  have hi := form_ok (X*p.derivative) p
  simp only [eval_mul,eval_X] at hi
  rw [integral_re hi]
  simpa [form] using hl

def residual (p : Poly) (A z : ℂ) := p.derivative.eval z - A*p.eval z

def profile (c : ℝ) (z : ℂ) := (1-c)^2*‖z‖^2-(1-2*c)

theorem residual_ok (p : Poly) (c : ℝ) :
    Moments γ (fun z => ‖residual p ((c:ℂ)*conj z) z‖^2) :=
  (((eval_ok p.derivative).sub ((scalar.star.cmul (c:ℂ)).mul (eval_ok p))).norm.pow 2)

theorem profile_ok (c : ℝ) : Moments γ (profile c) :=
  ((scalar.norm.pow 2).cmul ((1-c)^2)).sub (Moments.const _)

theorem residual_expand (a b z : ℂ) (c : ℝ) :
    ‖a-(c:ℂ)*conj z*b‖^2 =
      (‖a‖^2+c^2*(‖z‖^2*‖b‖^2))-2*c*(z*a*conj b).re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,norm_mul,Complex.norm_conj]
  rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [show a*((c:ℂ)*z*conj b)=(c:ℂ)*(z*a*conj b) by ring,Complex.re_ofReal_mul]
  simp [mul_pow]
  ring

theorem residual_integral (p : Poly) (c : ℝ) :
    (∫ z, ‖residual p ((c:ℂ)*conj z) z‖^2 ∂γ) =
      ∫ z, profile c z * ‖p.eval z‖^2 ∂γ := by
  have h1 := (eval_ok p.derivative).norm.pow 2
  have h2 := (eval_ok p).norm.pow 2
  have h3 := (scalar.norm.pow 2).mul h2
  have h4 := ((scalar.mul (eval_ok p.derivative)).mul (eval_ok p).star).real
  simp_rw [residual,residual_expand,profile,sub_mul _ (1-2*c),mul_assoc ((1-c)^2)]
  rw [integral_sub (h1.add (h3.cmul (c^2))).int (h4.cmul (2*c)).int,
    integral_add h1.int (h3.cmul (c^2)).int,integral_const_mul,integral_const_mul,
    diagonal_cross,integral_sub (h3.cmul _).int (h2.cmul _).int,
    integral_const_mul,integral_const_mul,number]
  ring

end OrdinaryLieb.Fock
