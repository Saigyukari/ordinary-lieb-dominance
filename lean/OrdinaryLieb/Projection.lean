module
public import OrdinaryLieb.Residual

/-! Integrate the pointwise residual inequality along a distinguished Gram vector. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Filter ComplexConjugate
open Fock (factorP profile variance)

variable {ι κ : Type*} [Fintype ι] {a : κ → ι → ℂ} {q : κ → ℝ}

theorem resample {u : ι → ℂ} (hu : energy u = 1) {F G : (ι → ℂ) → ℝ}
    (hf : Integrable F (law ι)) (hg : Integrable G (law ι))
    (h : ∀ g : ι → ℂ, (∫ z, F (refresh u g z) ∂γ) ≤ ∫ z, G (refresh u g z) ∂γ) :
    (∫ g, F g ∂law ι) ≤ ∫ g, G g ∂law ι := by
  let R := fun w : (ι → ℂ) × ℂ => refresh u w.1 w.2
  have hR : MeasurePreserving R ((law ι).prod γ) (law ι) := refresh_law hu
  have h1 := (hR.integrable_comp hf.aestronglyMeasurable).mpr hf
  have h2 := (hR.integrable_comp hg.aestronglyMeasurable).mpr hg
  dsimp only [Function.comp_def] at h1 h2
  rw [← transfer hR hf.aestronglyMeasurable,← transfer hR hg.aestronglyMeasurable,
    integral_prod _ h1,integral_prod _ h2]
  exact integral_mono h1.integral_prod_left h2.integral_prod_left h

theorem inv_factor_ok (u : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Moments (law ι) (fun g => (factor t (lin u g))⁻¹) := by
  intro p hp
  apply (Moments.const (μ:=law ι) ((1-t)⁻¹) p hp).mono
  · apply Measurable.aestronglyMeasurable
    unfold factor
    fun_prop
  refine Eventually.of_forall fun g => ?_
  have hf := factor_pos ht ht' (lin u g)
  have hd : 0 < 1-t := by linarith
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le hd (le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _)))

def charge (u w : ι → ℂ) (t : ℝ) := t*‖corr w u‖^2*(1-t)

def priceTerm (u w : ι → ℂ) (t : ℝ) (g : ι → ℂ) :=
  charge u w t / factor t (lin w g)

theorem price_ok (u w : ι → ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Moments (law ι) (priceTerm u w t) := by
  rcases ht.2.eq_or_lt with he|he
  · subst t
    have h : priceTerm u w 1 = fun _ => 0 := by ext; simp [priceTerm,charge]
    rw [h]
    exact Moments.const _
  unfold priceTerm
  simp only [div_eq_mul_inv]
  exact (inv_factor_ok w ht.1 he).cmul _

variable [DecidableEq κ]

def bill (u : ι → ℂ) (a : κ → ι → ℂ) (q : κ → ℝ) (s : Finset κ) (g : ι → ℂ) :=
  ∑ j ∈ s, priceTerm u (a j) (q j) g * block a q (s.erase j) g

theorem bill_ok (u : ι → ℂ) (a : κ → ι → ℂ) {q : κ → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset κ) :
    Moments (law ι) (bill u a q s) :=
  Moments.sum s fun j _ => (price_ok u _ (hq j)).mul (block_ok _ _ _)

theorem profile_bound {u : ι → ℂ} (hu : energy u = 1) (a : κ → ι → ℂ) {q : κ → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset κ) (c : ℝ) :
    (∫ g, bill u a q s g ∂law ι) ≤
      ∫ g, profile c (lin u g) * block a q s g ∂law ι := by
  apply resample hu (bill_ok u a hq s).int
    (((Fock.profile_ok c).comp (unit_law hu)).mul (block_ok a q s)).int
  intro g
  let A := fun i => (√(q i):ℂ)*(lin (a i) g-lin u g*corr (a i) u)
  let B := fun i => (√(q i):ℂ)*corr (a i) u
  let d := fun i => 1-q i
  have hd : ∀ j, 0 ≤ d j := fun j => sub_nonneg.mpr (hq j).2
  have hf (i : κ) (z : ℂ) :
      factor (q i) (lin (a i) (refresh u g z)) = factorP (d i) (A i) (B i) z := by
    have h : A i+B i*z = (√(q i):ℂ)*lin (a i) (refresh u g z) := by
      unfold A B
      rw [lin_refresh]
      ring
    unfold factor factorP d
    rw [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (hq i).1,add_comm]
  have hm (t : Finset κ) (z : ℂ) : block a q t (refresh u g z) = Fock.mass A B d t z := by
    unfold block Fock.mass
    simp_rw [hf]
  have hp (i : κ) (z : ℂ) :
      priceTerm u (a i) (q i) (refresh u g z) = variance (d i) (A i) (B i) z := by
    unfold priceTerm charge variance
    rw [hf]
    unfold B d
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (hq i).1]
  simp_rw [bill,hp,hm,refresh_self hu]
  exact Fock.pool_ineq A B d hd s c


def loss (a : κ → ι → ℂ) (q : κ → ℝ) (s : Finset κ) (i : κ) :=
  1-avg a q (s.erase i)/avg a q s

theorem block_split (a : κ → ι → ℂ) (q : κ → ℝ) {s : Finset κ}
    {i : κ} (hi : i ∈ s) (g : ι → ℂ) :
    block a q s g = factor (q i) (lin (a i) g) * block a q (s.erase i) g :=
  (mul_prod_erase s _ hi).symm

theorem profile_exact (a : κ → ι → ℂ) (q : κ → ℝ) {s : Finset κ}
    {i : κ} (hi : i ∈ s) (c : ℝ) :
    q i * (∫ g, profile c (lin (a i) g) * block a q (s.erase i) g ∂law ι) =
      (1-c)^2*avg a q s-((1-c)^2-c^2*q i)*avg a q (s.erase i) := by
  rw [avg,avg,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((block_ok a q s).cmul _).int ((block_ok a q (s.erase i)).cmul _).int]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    dsimp only
    rw [block_split a q hi g]
    unfold profile factor
    ring

theorem loss_range (ha : ∀ i, energy (a i) = 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) {s : Finset κ} {i : κ} (hi : i ∈ s) :
    loss a q s i ∈ Set.Icc (0:ℝ) 1 := by
  have hp := avg_pos ha hq s
  have hr := avg_pos ha hq (s.erase i)
  have hn : 0 ≤ ∫ g, bill (a i) a q (s.erase i) g ∂law ι := by
    apply integral_nonneg
    intro g
    refine sum_nonneg fun j _ => mul_nonneg ?_
      (prod_nonneg (fun k _ => factor_nn (hq k).1 (hq k).2 _))
    exact div_nonneg (mul_nonneg (mul_nonneg (hq j).1 (sq_nonneg _)) (sub_nonneg.mpr (hq j).2))
      (factor_nn (hq j).1 (hq j).2 _)
  have hb := mul_nonneg (hq i).1 (hn.trans (profile_bound (ha i) a hq _ 0))
  rw [profile_exact a q hi] at hb
  norm_num at hb
  unfold loss
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith)),
    sub_le_self _ (div_nonneg hr.le hp.le)⟩

theorem projection (ha : ∀ i, energy (a i) = 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    {s : Finset κ} {i : κ} (hi : i ∈ s) (hp : 0 < q i) :
    q i * (∫ g, bill (a i) a q (s.erase i) g ∂law ι) ≤
      (loss a q s i - (loss a q s i)^2/(q i+(1-q i)*loss a q s i)) * avg a q s := by
  let A := loss a q s i
  let R := q i+(1-q i)*A
  have hR : 0 < R := add_pos_of_pos_of_nonneg hp
    (mul_nonneg (sub_nonneg.mpr (hq i).2) (loss_range ha hq hi).1)
  have he : avg a q (s.erase i) = (1-A)*avg a q s := by
    unfold A loss
    rw [sub_sub_cancel,div_mul_cancel₀ _ (avg_pos ha hq s).ne']
  apply le_trans (mul_le_mul_of_nonneg_left
    (profile_bound (ha i) a hq (s.erase i) (A/R)) hp.le)
  rw [profile_exact a q hi,he]
  change _ ≤ (A-A^2/R)*_
  apply le_of_eq
  field_simp
  unfold R
  ring

end OrdinaryLieb.Gauss
