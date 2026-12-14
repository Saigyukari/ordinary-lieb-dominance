module
public import OrdinaryLieb.SwapWord

/-! Positivity on product data from a Schur product on the untouched
labels. This yields the exchange comparison for alternating blocks. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Matrix
open scoped Classical ComplexOrder
variable {l m n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

def prefilter (h : m ≤ n) (x : A m) := incl h x * symmOn (unseen h)
def matchingTest (l : ℕ) (h : m ≤ n) (x : A m) :=
  sgn true (matching l n) • (dag (prefilter h x) * blockSwap l n * prefilter h x)

def basisCoef (h : m ≤ n) (x : A m) (a : SG m) :=
  atG a x * ((groupOn (unseen h)).card:ℝ)⁻¹

theorem prefilter_sum (h : m ≤ n) (x : A m) :
    prefilter h x = ∑ a : SG m, ∑ g ∈ groupOn (unseen h),
      basisCoef h x a • U (extend h a*g) := by
  rw [prefilter,symmOn]
  conv_lhs => lhs; rw [← expand x]
  simp only [map_sum,map_smul,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,basisCoef,
    incl_U,map_mul U,mul_smul,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun _ _ => smul_comm _ _ _

def amplitude (l : ℕ) (h : m ≤ n) (H : Matrix (Fin n) (Fin n) ℂ) (x : A m)
    (a : SG m) (v : SG n) :=
  ((basisCoef h x a * sgn true (extend h a)*sgn true v : ℝ):ℂ) * coupling l h H a v

theorem mixed_eval (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (ha : H.IsHermitian)
    (x : A m) (a b : SG m) {g v : SG n} (hg : Inside (unseen h) g) (hv : Inside (unseen h) v) :
    testVal true H (sgn true (matching l n) •
      (dag (basisCoef h x a • U (extend h a*g)) * blockSwap l n *
        (basisCoef h x b • U (extend h b*v)))) =
    star (amplitude l h H x a v) * (orbitGram H (prefixSlots (k.trans h)) (extend h a) (extend h b) *
      amplitude l h H x b g) := by
  have hs : sgn true (matching l n) * sgn true (matching l n) = 1 := by
    rw [← sgn_mul,matching_sq,sgn_one]
  rw [map_smul dag,dag_U,blockSwap,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul,
    map_smul,map_smul,map_smul,testVal,integrate_U,matched_word k h e ha a b hg hv]
  simp only [sgn_mul,sgn_inv,amplitude,Complex.real_smul,Complex.ofReal_mul,star_mul',
    Complex.star_def,Complex.conj_ofReal]
  have he := congrArg Complex.ofReal hs
  rw [Complex.ofReal_mul,Complex.ofReal_one] at he
  linear_combination ((basisCoef h x b:ℂ) * (basisCoef h x a:ℂ) *
    (sgn true (extend h a):ℂ)*(sgn true g:ℂ)*(sgn true (extend h b):ℂ)*(sgn true v:ℂ)*
    orbitGram H (prefixSlots (k.trans h)) (extend h a) (extend h b)*coupling l h H b g*
    (starRingEnd ℂ) (coupling l h H a v)) * he

theorem matched_nonneg (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (x : A m) :
    OnProducts true (matchingTest l h x) := by
  intro H ha
  let V := groupOn (unseen h)
  let M := orbitGram H (prefixSlots (k.trans h))
  let u := fun a : SG m => ∑ v ∈ V, amplitude l h H x a v
  have hh := ((orbitGram_psd ha (prefixSlots (k.trans h))).submatrix (extend h)).dotProduct_mulVec_nonneg u
  suffices he : testVal true H (matchingTest l h x) =
      star u ⬝ᵥ (M.submatrix (extend h) (extend h) *ᵥ u) by
    rw [he]
    exact (Complex.nonneg_iff.mp hh).1
  rw [matchingTest,prefilter_sum,dotProduct]
  conv_lhs =>
    simp only [map_sum,sum_mul,mul_sum,smul_sum]
    arg 2;ext b;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Pi.star_apply,mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs =>
    rw [submatrix_apply]
    unfold u
    rw [star_sum,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun g hg => ?_
  exact mixed_eval k h e ha.isHermitian x a b (mem_groupOn.mp hg) (mem_groupOn.mp hv)

end OrdinaryLieb.Exchange
