module
public import OrdinaryLieb.Translate

/-! The translation cost survives any tilt on the original variables. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Filter Matrix ComplexConjugate TauCeti.Probability

variable {ι η : Type*} [Fintype ι] [Fintype η]

theorem lin_int (a : ι → ℂ) : (∫ g, lin a g ∂law ι) = 0 := by
  unfold lin
  rw [integral_finsetSum _ (fun i _ => ((coord i).cmul (a i)).int)]
  apply sum_eq_zero
  intro i _
  have he := transfer (measurePreserving_eval (fun _ : ι => γ) i) scalar.int.aestronglyMeasurable
  simp only [integral_id_properComplexGaussianScalar] at he
  rw [integral_const_mul,he,mul_zero]

theorem lin_power (a : ι → ℂ) : (∫ g, ‖lin a g‖^2 ∂law ι) = energy a := by
  have hh := integral_map (μ:=law ι) (φ:=lin a) (f:=fun x => ‖x‖^2)
    (by fun_prop) (by fun_prop)
  rw [← hh,lin_law, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (energy_nonneg a)]
  rw [integral_const_mul,integral_norm_sq_properComplexGaussianScalar,mul_one]

theorem shifted_power (a : ι → ℂ) (u : ℂ) :
    (∫ g, ‖u+lin a g‖^2 ∂law ι) = ‖u‖^2 + energy a := by
  have hc := (lin_moments a).star.cmul u
  have h : (∫ g, (u*conj (lin a g)).re ∂law ι) = 0 := by
    change (∫ g, RCLike.re (u*conj (lin a g)) ∂law ι) = 0
    rw [integral_re hc.int,integral_const_mul]
    rw [integral_conj,lin_int]
    simp
  have he (v : ℂ) : ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 + 2 * (u*conj v).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add]
  simp_rw [he]
  have hs := (lin_moments a).norm.pow 2
  rw [integral_add ((Moments.const _).add hs).int (hc.real.cmul 2).int,
    integral_add (integrable_const _) hs.int,integral_const_mul,h,lin_power]
  simp

def cost (B : Matrix ι η ℂ) := ∑ i, energy (B i)

theorem shifted_energy (B : Matrix ι η ℂ) (g : ι → ℂ) :
    (∫ v, energy (g + B *ᵥ v) ∂law η) = energy g + cost B := by
  change (∫ v, ∑ i, ‖g i+lin (B i) v‖^2 ∂law η) = _
  rw [integral_finsetSum _ (fun i _ =>
    (((Moments.const (g i)).add (lin_moments (B i))).norm.pow 2).int)]
  simp_rw [shifted_power,sum_add_distrib]
  rfl

def balance (B : Matrix ι η ℂ) (g : ι → ℂ) (v : η → ℂ) :=
  (1+cost B+energy g)-energy (g+B *ᵥ v)

theorem balance_ok (B : Matrix ι η ℂ) :
    Moments ((law ι).prod (law η)) (fun w => balance B w.1 w.2) := by
  have hg : Moments (law ι) energy := Moments.sum univ fun i _ => (coord i).norm.pow 2
  exact ((Moments.const _).add hg.fst).sub (Moments.sum univ fun i _ =>
    (((coord i).fst.add (lin_moments (B i)).snd).norm.pow 2))

theorem balance_int (B : Matrix ι η ℂ) {Q : (ι → ℂ) → ℝ} (hQ : Moments (law ι) Q) :
    (∫ w, Q w.1*balance B w.1 w.2 ∂(law ι).prod (law η)) = ∫ g, Q g ∂law ι := by
  rw [integral_prod _ (hQ.fst.mul (balance_ok B)).int]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only [balance]
  have hi : Moments (law η) (fun v => energy (g+B *ᵥ v)) :=
    Moments.sum univ fun i _ => ((Moments.const (g i)).add (lin_moments (B i))).norm.pow 2
  rw [integral_const_mul,integral_sub (integrable_const _) hi.int,shifted_energy]
  simp
  ring

theorem lin_add_mulVec (a : ι → ℂ) (B : Matrix ι η ℂ) (g : ι → ℂ) (v : η → ℂ) :
    lin a (g+B *ᵥ v) = lin a g + lin (a ᵥ* B) v := by
  change a ⬝ᵥ (g+B *ᵥ v) = a ⬝ᵥ g + (a ᵥ* B) ⬝ᵥ v
  rw [dotProduct_add, dotProduct_mulVec]

end OrdinaryLieb.Gauss
