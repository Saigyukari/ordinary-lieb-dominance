module
public import OrdinaryLieb.GaussianLog
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Unitary changes of variables, including the real two-mode splitter. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Matrix TauCeti.Probability ComplexConjugate Real

theorem orthogonal_rows {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (L : Matrix κ ι ℂ) (hL : L * Lᴴ = 1) :
    MeasurePreserving (fun z => L *ᵥ z) (law ι) (law κ) :=
  ⟨by unfold mulVec dotProduct; fun_prop,
    map_mulVec_pi_properComplexGaussianScalar_of_mul_conjTranspose_eq_one L hL⟩

theorem phase_law {c : ℂ} (hc : ‖c‖ = 1) : MeasurePreserving (fun z => c*z) γ γ := by
  let L : Matrix Unit Unit ℂ := Matrix.of fun _ _ => c
  have h : L*Lᴴ=1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [L,Complex.mul_conj, Complex.normSq_eq_norm_sq,hc]
  have he := measurePreserving_piUnique (fun _ : Unit => γ)
  have hm := he.comp ((orthogonal_rows L h).comp he.symm)
  convert hm using 1
  funext z
  change c*z = (L *ᵥ (fun _ => z)) ()
  simp [L,mulVec,dotProduct]

abbrev pair := γ.prod γ

def mix (p : ℝ) (w : ℂ × ℂ) : ℂ := (√p:ℂ)*w.1+(√(1-p):ℂ)*w.2
def rotate (p : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (mix p w, (√(1-p):ℂ)*w.1-(√p:ℂ)*w.2)

theorem mix_law {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    MeasurePreserving (rotate p) pair pair := by
  let a : ℂ := √p
  let b : ℂ := √(1-p)
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;b,-a]
  have ha : a^2 = p := by rw [← Complex.ofReal_pow, Real.sq_sqrt hp]
  have hb : b^2 = ((1-p:ℝ):ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have he : a^2+b^2 = 1 := by rw [ha,hb];push_cast;ring
  have h : L*Lᴴ = 1 := by
    have h1 : conj a = a := Complex.conj_ofReal _
    have h2 : conj b = b := Complex.conj_ofReal _
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [L,Fin.sum_univ_two,h1,h2] <;> first | ring1 | linear_combination he
  have hv := measurePreserving_finTwoArrow γ
  have hm := hv.comp ((orthogonal_rows L h).comp hv.symm)
  convert hm using 1
  funext w
  change rotate p w = ((L *ᵥ ![w.1,w.2]) 0, (L *ᵥ ![w.1,w.2]) 1)
  simp [rotate,mix,L,mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg,a,b]

theorem mix_gamma {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    MeasurePreserving (mix p) pair γ :=
  measurePreserving_fst.comp (mix_law hp hu)

theorem mix_rotate {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (w : ℂ × ℂ) :
    mix p (rotate p w) = w.1 := by
  have ha : (√p:ℂ)^2 = (p:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt hp]
  have hb : (√(1-p):ℂ)^2 = ((1-p:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith)]
  push_cast at hb
  dsimp only [mix,rotate]
  linear_combination w.1*ha+w.1*hb

theorem separating_phase {a b : ℕ} (hne : a ≠ b) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c^a ≠ c^b := by
  have h := Complex.isPrimitiveRoot_exp (a+b+1) (by omega)
  refine ⟨_,?_,fun he => hne (h.pow_inj (by omega) (by omega) he)⟩
  rw [show 2*(Real.pi:ℂ)*Complex.I/(↑(a+b+1):ℂ) =
    ((2*Real.pi/(↑(a+b+1):ℝ):ℝ):ℂ)*Complex.I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

end OrdinaryLieb.Gauss
