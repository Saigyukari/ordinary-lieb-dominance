module
public import OrdinaryLieb.CovarianceDensity

/-! The entropy estimate from a Gaussian trial, with every logarithm integrable. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Cap
open Real Finset MeasureTheory Matrix ComplexConjugate Gauss Filter
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem log_mean (a : ι → ℂ) (ha : 0 < energy a) :
    Integrable (fun g => log (‖lin a g‖^2)) (law ι) ∧
    (∫ g, log (‖lin a g‖^2) ∂law ι) = log (energy a)-eulerMascheroniConstant := by
  have hl : Integrable (fun z => log (‖z‖^2)) γ := by
    simpa using (log_gamma (le_refl 0)).integrable (by norm_num)
  have he := scaled_log ha (le_refl 0)
  simp only [zero_div,zero_add] at he
  have hi := (integrable_const (log (energy a))).add hl
  have hm : Measurable (fun z : ℂ => log (‖z‖^2)) := by fun_prop
  constructor
  · change Integrable ((fun z : ℂ => log (‖z‖^2)) ∘ lin a) (law ι)
    rw [← integrable_map_measure hm.aestronglyMeasurable (by fun_prop),lin_law,
      integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    exact hi.congr he.symm
  rw [← integral_map (φ:=lin a) (by fun_prop) hm.aestronglyMeasurable,lin_law,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  exact scaled_log_mean ha

theorem entropy {f g : (ι → ℂ) → ℝ} {P : ℝ} (hp : 0 < P)
    (hf : Integrable f (law ι)) (h : (∫ x, g x ∂law ι) = P)
    (he : ∀ᵐ x ∂law ι, exp (f x) = g x) :
    (∫ x, f x ∂law ι) ≤ log P := by
  have hg : Integrable g (law ι) := by
    by_contra hh
    exact hp.ne' (h.symm.trans (integral_undef hh))
  have hh : (∫ x, f x ∂law ι) ≤ ∫ x, g x/P+(log P-1) ∂law ι := by
    apply integral_mono_ae hf ((hg.div_const _).add (integrable_const _))
    filter_upwards [he] with x hx
    have hi := log_le_sub_one_of_pos (div_pos (exp_pos (f x)) hp)
    rw [log_div (exp_pos _).ne' hp.ne',log_exp,hx] at hi
    simp only [Pi.add_apply]
    linarith
  rw [integral_add (hg.div_const _) (integrable_const _),integral_div,h,div_self hp.ne',
    integral_const,probReal_univ,one_smul] at hh
  linarith only [hh]

variable [DecidableEq ι] {C M : Matrix ι ι ℂ}

theorem toll_mean (hm : C = M*Mᴴ) :
    Integrable (toll C M) (law ι) ∧
    (∫ g, toll C M g ∂law ι) = log C.det.re+Fintype.card ι-(trace C).re := by
  have hx : Integrable energy (law ι) := (Moments.sum univ fun i _ => (coord i).norm.pow 2).int
  have hy : Integrable (fun g => energy (M *ᵥ g)) (law ι) :=
    (Moments.sum univ fun i _ => (lin_moments (M i)).norm.pow 2).int
  have he : (∫ g, energy g ∂law ι) = (Fintype.card ι:ℝ) := by
    have hw (i : ι) : (∫ g, ‖g i‖^2 ∂law ι) = 1 := by
      rw [transfer (measurePreserving_eval (fun _ : ι => γ) i)
        (scalar.norm.pow 2).int.aestronglyMeasurable]
      simpa using power_mean 1
    unfold energy
    rw [integral_finsetSum _ fun i _ => ((coord i).norm.pow 2).int]
    simp [hw]
  have hu : (∫ g, energy (M *ᵥ g) ∂law ι) = (trace C).re := by
    rw [hm,gram_trace,Complex.ofReal_re]
    simpa [energy] using shifted_energy M 0
  unfold toll
  refine ⟨((integrable_const _).add hx).sub hy,?_⟩
  erw [integral_sub ((integrable_const (log C.det.re)).add hx) hy]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hx,
    he,hu,integral_const,probReal_univ,one_smul]

theorem covariance_bound (hc : C.PosDef) (a : κ → ι → ℂ) (ht : ∀ i, 0 < test a C i)
    (hp : 0 < avg a 1 univ) :
    log C.det.re+Fintype.card ι-(trace C).re+
      (∑ i, (log (test a C i)-eulerMascheroniConstant)) ≤ log (avg a 1 univ) := by
  obtain ⟨M,hm⟩ := factor_psd hc.posSemidef
  have ht' (i : κ) : 0 < energy (a i ᵥ* M) := by
    have h := ht i
    rw [hm,test_gram] at h
    exact h
  let G := fun i g => log (‖lin (a i ᵥ* M) g‖^2)
  have hG (i : κ) : Integrable (G i) (law ι) := (log_mean _ (ht' i)).1
  have he (i : κ) : (∫ g, G i g ∂law ι) = log (test a C i)-eulerMascheroniConstant := by
    rw [hm,test_gram]
    exact (log_mean _ (ht' i)).2
  have htoll := toll_mean hm
  have hs : Integrable (fun g => ∑ i, G i g) (law ι) := integrable_finsetSum _ fun i _ => hG i
  have hb : Continuous (block a 1 univ) := by unfold block factor lin;fun_prop
  rw [← htoll.2,← show (∫ g, ∑ i, G i g ∂law ι) = (∑ i, (log (test a C i)-eulerMascheroniConstant)) from by
    rw [integral_finsetSum _ (fun i _ => hG i)]; exact sum_congr rfl (fun i _ => he i),
    ← integral_add htoll.1 hs]
  apply entropy hp (htoll.1.add hs) (changed_law hc hm hb)
  have hn : ∀ᵐ g ∂law ι, ∀ i, lin (a i ᵥ* M) g ≠ 0 := ae_all_iff.mpr fun i => lin_ne_zero (ht' i)
  filter_upwards [hn] with g hg
  have hl (i : κ) : lin (a i) (M *ᵥ g) = lin (a i ᵥ* M) g := dotProduct_mulVec _ _ _
  rw [Pi.add_apply,exp_add,exp_sum]
  simp only [block,Pi.one_apply,factor,sub_self,zero_add,one_mul,hl,G]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ =>
    exp_log (pow_pos (norm_pos_iff.mpr (hg i)) 2))

end OrdinaryLieb.Cap
