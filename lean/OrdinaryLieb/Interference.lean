module
public import OrdinaryLieb.TwoForm

/-! An asymmetric Cauchy bound between occupations differing by two. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock
open Gauss MeasureTheory Polynomial Finset ComplexConjugate

theorem square {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F G : α → ℂ} (hF : Moments μ F) (hG : Moments μ G) (p q : ℝ) :
    (∫ z, ‖(p:ℂ)*F z-(q:ℂ)*G z‖^2 ∂μ) =
      p^2*(∫ z, ‖F z‖^2 ∂μ)+q^2*(∫ z, ‖G z‖^2 ∂μ)-
      2*p*q*(∫ z, F z * conj (G z) ∂μ).re := by
  have he (a b : ℂ) : ‖(p:ℂ)*a-(q:ℂ)*b‖^2 =
      (p^2*‖a‖^2+q^2*‖b‖^2)-2*p*q*(a*conj b).re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,map_mul,Complex.conj_ofReal,
      show (p:ℂ)*a*(q*conj b)=(p:ℂ)*((q:ℂ)*(a*conj b)) by ring,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    simp [mul_pow]
    ring
  have hm := hF.mul hG.star
  have h1 := (hF.norm.pow 2).cmul (p^2)
  have h2 := (hG.norm.pow 2).cmul (q^2)
  simp_rw [he]
  rw [integral_sub (h1.add h2).int (hm.real.cmul _).int,integral_add h1.int h2.int,
    integral_const_mul,integral_const_mul,integral_const_mul]
  have h : (∫ z, (F z*conj (G z)).re ∂μ) = (∫ z, F z*conj (G z) ∂μ).re :=
    integral_re hm.int
  rw [h]

theorem column_cauchy (f g : Poly) (p q : ℝ) :
    2*p*q*(form f g).re ≤ p^2*massAt f 0+q^2*massAt g 0 := by
  have hn := (integral_nonneg (μ:=γ) (fun z => sq_nonneg
    ‖(p:ℂ)*f.eval z - (q:ℂ)*g.eval z‖))
  rw [square (eval_ok f) (eval_ok g)] at hn
  simpa [massAt,form] using sub_nonneg.mp hn

def leftCost (p l : ℝ) (i : ℕ) (f : Poly) :=
  (i.factorial:ℝ) * (p^2 * i * ((i:ℝ)-1+l)*massAt f 0)
def rightCost (q l : ℝ) (i : ℕ) (f : Poly) :=
  (i.factorial:ℝ) * (q^2 * θ l i * massAt f.derivative.derivative 0)

theorem leftCost_nn (p : ℝ) {l : ℝ} (hl : 0 ≤ l) (i : ℕ) (f : Poly) :
    0 ≤ leftCost p l i f := by
  unfold leftCost
  by_cases hi : i=0
  · simp [hi]
  have hu : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have := massAt_nn f 0
  have : 0 ≤ (i:ℝ)-1+l := by linarith
  positivity

theorem rightCost_nn (q : ℝ) {l : ℝ} (hl : 0 ≤ l) (i : ℕ) (f : Poly) :
    0 ≤ rightCost q l i f := by
  unfold rightCost θ
  have := massAt_nn f.derivative.derivative 0
  positivity

theorem shift_cost (f g : Poly) (p q : ℝ) {l : ℝ} (hl : 0 ≤ l) (i : ℕ) :
    2*p*q*(((i+2).factorial:ℝ)*(form f.derivative.derivative g).re) ≤
      leftCost p l (i+2) g + rightCost q l i f := by
  have hh := column_cauchy f.derivative.derivative g q (p*(i+2)*(i+1+l))
  have ha : 0 < (i:ℝ)+1+l := by positivity
  unfold leftCost rightCost θ
  rw [Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  linarith only [hh]

theorem shift_sum {D : ℕ → ℝ} (N : ℕ) (hd : ∀ j, 0 ≤ D j) :
    (∑ i ∈ range N, if i+2<N then D (i+2) else 0) ≤ ∑ i ∈ range N, D i := by
  rw [← sum_filter]
  have hin : Function.Injective (fun i : ℕ => i+2) := by intro x y h; exact Nat.add_right_cancel h
  rw [← sum_image (g:=fun i : ℕ => i+2) (f:=D) hin.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hd i)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (mem_filter.mp hj).2

theorem wave_cross_bound (p q : ℝ) {l : ℝ} (hl : 0 ≤ l) (N : ℕ) (f : ℕ → Poly) :
    2*p*q*(overlap (fun w => w.1^2*wave N 0 f w) (fun w => w.2^2*wave N 0 f w)).re ≤
      ∑ i ∈ range N, (leftCost p l i (f i)+rightCost q l i (f i)) := by
  rw [interference,mul_sum,sum_add_distrib]
  apply le_trans _ (add_le_add_left (shift_sum (D:=fun i => leftCost p l i (f i))
    N (fun i => leftCost_nn p hl i _)) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · exact shift_cost _ _ _ _ hl _
  simp only [zero_add,mul_zero]
  exact rightCost_nn q hl i _

end OrdinaryLieb.Fock
