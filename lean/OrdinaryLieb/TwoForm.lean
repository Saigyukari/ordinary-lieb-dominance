module
public import OrdinaryLieb.FockNumber

/-! Orthogonality and interference of bivariate monomials. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock
open Gauss MeasureTheory Polynomial Finset ComplexConjugate TauCeti.Probability

def component (i : ℕ) (f : Poly) (w : ℂ × ℂ) := w.1^i * f.eval w.2
def wave (N d : ℕ) (f : ℕ → Poly) (w : ℂ × ℂ) :=
  ∑ i ∈ range N, component (i+d) (f i) w
def overlap (F G : ℂ × ℂ → ℂ) := ∫ w, F w * conj (G w) ∂pair
def norm2 (F : ℂ × ℂ → ℂ) := ∫ w, ‖F w‖^2 ∂pair

theorem comp_ok (i : ℕ) (f : Poly) : Moments pair (component i f) :=
  (scalar.fst.pow i).mul (eval_ok f).snd
theorem wave_ok (N d : ℕ) (f : ℕ → Poly) : Moments pair (wave N d f) :=
  Moments.sum _ (fun i _ => comp_ok (i+d) (f i))

theorem component_overlap (i j : ℕ) (f g : Poly) :
    overlap (component i f) (component j g) =
      if i=j then (i.factorial:ℂ)*form f g else 0 := by
  have h := integral_prod_mul (μ:=γ) (ν:=γ) (fun z => z^i*conj z^j)
    (fun z => f.eval z*conj (g.eval z))
  rw [integral_pow_mul_conj_pow_properComplexGaussianScalar] at h
  unfold overlap form pair
  rw [show (if i=j then (i.factorial:ℂ)*(∫ z, f.eval z*conj (g.eval z) ∂γ) else 0) =
    (if i=j then (i.factorial:ℂ) else 0)*(∫ z, f.eval z*conj (g.eval z) ∂γ) by split <;> simp]
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
    dsimp only [component]
    rw [map_mul,map_pow]
    ring)

theorem wave_overlap (N d : ℕ) (f g : ℕ → Poly) :
    overlap (wave N d f) (wave N 0 g) =
      ∑ i ∈ range N, if i+d < N then ((i+d).factorial:ℂ)*form (f i) (g (i+d)) else 0 := by
  unfold overlap wave
  simp_rw [sum_mul]
  erw [integral_finsetSum (range N) (fun i _ =>
    ((comp_ok (i+d) (f i)).mul (wave_ok N 0 g).star).int)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [wave,map_sum,mul_sum]
  rw [integral_finsetSum _ (fun j _ => ((comp_ok _ _).mul (comp_ok _ _).star).int)]
  change (∑ j ∈ range N, overlap (component (i+d) (f i)) (component (j+0) (g j))) = _
  simp_rw [component_overlap, Nat.add_zero,sum_ite_eq,mem_range]

theorem wave_norm (N d : ℕ) (f : ℕ → Poly) :
    norm2 (wave N d f) = ∑ i ∈ range N, ((i+d).factorial:ℝ)*massAt (f i) 0 := by
  apply Complex.ofReal_injective
  have h : (norm2 (wave N d f):ℂ) = overlap (wave N d f) (wave N d f) := by
    unfold norm2 overlap
    rw [← integral_complex_ofReal]
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [h,Complex.ofReal_sum]
  unfold overlap wave
  simp_rw [sum_mul]
  erw [integral_finsetSum (range N) (fun i _ => ((comp_ok (i+d) (f i)).mul (wave_ok N d f).star).int)]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [wave,map_sum,mul_sum]
  rw [integral_finsetSum _ (fun j _ => ((comp_ok _ _).mul (comp_ok _ _).star).int)]
  change (∑ j ∈ range N, overlap (component (i+d) (f i)) (component (j+d) (f j))) = _
  simp_rw [component_overlap,Nat.add_right_cancel_iff,sum_ite_eq]
  simp [hi,form_self]

theorem wave_weight (N d e : ℕ) (f : ℕ → Poly) (w : ℂ × ℂ) :
    w.1^d*w.2^e*wave N 0 f w = wave N d (fun i => X^e*f i) w := by
  unfold wave component
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_pow,eval_X,pow_add]
  ring

theorem weighted_norm (N d e : ℕ) (f : ℕ → Poly) :
    norm2 (fun w => w.1^d*w.2^e*wave N 0 f w) =
      ∑ i ∈ range N, ((i+d).factorial:ℝ)*massAt (f i) e := by
  simp_rw [wave_weight,wave_norm]
  simp [massAt]

theorem interference (N : ℕ) (f : ℕ → Poly) :
    (overlap (fun w => w.1^2*wave N 0 f w) (fun w => w.2^2*wave N 0 f w)).re =
      ∑ i ∈ range N, if i+2 < N then ((i+2).factorial:ℝ)*
        (form (f i).derivative.derivative (f (i+2))).re else 0 := by
  have h1 (w : ℂ × ℂ) : w.1^2*wave N 0 f w = wave N 2 f w := by
    simpa using wave_weight N 2 0 f w
  have h2 (w : ℂ × ℂ) : w.2^2*wave N 0 f w = wave N 0 (fun j => X^2*f j) w := by
    simpa using wave_weight N 0 2 f w
  simp_rw [h1,h2,wave_overlap,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [form_power]

end OrdinaryLieb.Fock
