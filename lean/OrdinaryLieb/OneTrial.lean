module
public import OrdinaryLieb.TranslationCost

/-! A single tilted product suffices even for a singular translating covariance. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Matrix Filter

variable {ι η κ : Type*} [Fintype ι] [Fintype η] [Fintype κ]

theorem tangent (a b d : κ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r C : ℝ) :
    exp ((∑ i, d i)-C)*((∏ i, b i)*(1+C+r) +
      ∑ i, (∏ j, b j)*(log (a i)-log (b i)-d i)) ≤ exp r*(∏ i, a i) := by
  let A := (∑ i, log (a i))
  let B := (∑ i, log (b i))
  let D := (∑ i, d i)
  have ea : exp A = ∏ i, a i := by
    unfold A
    rw [← log_prod (fun i _ => (ha i).ne'),exp_log (prod_pos (fun i _ => ha i))]
  have eb : exp B = ∏ i, b i := by
    unfold B
    rw [← log_prod (fun i _ => (hb i).ne'),exp_log (prod_pos (fun i _ => hb i))]
  rw [← ea,← eb,← mul_sum,← mul_add,← mul_assoc,← exp_add,← exp_add]
  simp_rw [sum_sub_distrib]
  have he := mul_le_mul_of_nonneg_left
    (add_one_le_exp (r+A-(D-C+B))) (exp_pos (D-C+B)).le
  rw [← exp_add,add_sub_cancel] at he
  unfold A B D at *
  linarith only [he]

def base (a : κ → ι → ℂ) (x : κ → ℝ) := ∫ g, product univ a x g ∂law ι

def noise (a : κ → ι → ℂ) (B : Matrix ι η ℂ) (i : κ) := energy (a i ᵥ* B)

def excess (a : κ → ι → ℂ) (B : Matrix ι η ℂ) (x y : κ → ℝ)
    (i : κ) (w : (ι → ℂ) × (η → ℂ)) :=
  product univ a x w.1 * difference (a i) (y i) (noise a B i) (x i) w.1 (lin (a i ᵥ* B) w.2)

variable {a : κ → ι → ℂ} {B : Matrix ι η ℂ} {x y : κ → ℝ}

theorem one_trial (ha : ∀ i, energy (a i) = 1)
    (ht : ∀ i, Radial.Valid (y i) (noise a B i) (x i)) :
    exp ((∑ i, Δ (y i) (noise a B i) (x i))-cost B)*base a x ≤ base a y := by
  let μ := (law ι).prod (law η)
  let Q := product univ a x
  let P := product univ a y
  let F := fun w : (ι → ℂ) × (η → ℂ) => Q w.1 * balance B w.1 w.2
  let G := fun w => ∑ i, excess a B x y i w
  let T := (∑ i, Δ (y i) (noise a B i) (x i))-cost B
  have hQ : Moments (law ι) Q := product_ok _ _ _
  have hP : Integrable P (law ι) := (product_ok _ _ _).int
  have hP' : ∀ g, 0 ≤ P g := fun g => prod_nonneg fun i _ =>
    add_nonneg (ht i).ny (sq_nonneg _)
  have hA : Continuous (fun v => B *ᵥ v) := by unfold mulVec dotProduct;fun_prop
  have hPc : Continuous P := product_continuous _ _ _
  have hF : Integrable F μ := (hQ.fst.mul (balance_ok B)).int
  have hi (i : κ) : Integrable (excess a B x y i) μ :=
    hQ.fst.times (difference_ok (ha i) (b := a i ᵥ* B) rfl (ht i))
  have hG : Integrable G μ := integrable_finsetSum _ fun i _ => hi i
  have hG' : 0 ≤ ∫ w, G w ∂μ := by
    unfold G
    rw [integral_finsetSum _ fun i _ => hi i]
    exact sum_nonneg fun i _ => site_bound _ _ _ (fun j _ => (ht j).px.le) i
      (mem_univ i) (ha i) (b:=a i ᵥ* B) rfl (ht i)
  have hF' : (∫ w, F w ∂μ) = base a x := balance_int B hQ
  calc
    _ ≤ exp T * ((∫ w, F w ∂μ)+(∫ w, G w ∂μ)) := by
      rw [hF']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG') (exp_pos T).le
    _ = ∫ w, exp T*(F w+G w) ∂μ := by rw [integral_const_mul,integral_add hF hG]
    _ ≤ ∫ w, translate P (B *ᵥ w.2) w.1 ∂μ := by
      apply integral_mono_ae ((hF.add hG).const_mul _) (translate_prod_ok hPc hP hP' hA)
      have hne : ∀ᵐ w ∂μ, ∀ i, lin (a i) w.1 + lin (a i ᵥ* B) w.2 ≠ 0 :=
        ae_all_iff.mpr fun i => shift_ne_zero (ha i) _
      filter_upwards [hne] with w hw
      have H := tangent (fun i => y i+‖lin (a i) w.1+lin (a i ᵥ* B) w.2‖^2)
        (fun i => x i+‖lin (a i) w.1‖^2) (fun i => Δ (y i) (noise a B i) (x i))
        (fun i => add_pos_of_nonneg_of_pos (ht i).ny (pow_pos (norm_pos_iff.mpr (hw i)) 2))
        (fun i => add_pos_of_pos_of_nonneg (ht i).px (sq_nonneg _))
        (energy w.1-energy (w.1+B *ᵥ w.2)) (cost B)
      dsimp only [F,G,T,translate,excess,balance,difference,P,Q,product]
      simp_rw [lin_add_mulVec, ← add_sub_assoc] at *
      exact H
    _ = _ := translate_prod hPc hP hP' hA

end OrdinaryLieb.Gauss
