module
public import OrdinaryLieb.OneTrial

/-! Products with independently retained labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Finset Real Matrix Filter TauCeti.Probability
open scoped ComplexOrder

def factor (t : ℝ) (z : ℂ) := 1-t+t*‖z‖^2

theorem factor_nn {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ℂ) :
    0 ≤ factor t z := add_nonneg (sub_nonneg.mpr ht') (mul_nonneg ht (sq_nonneg _))

theorem factor_pos {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (z : ℂ) :
    0 < factor t z := add_pos_of_pos_of_nonneg (sub_pos.mpr ht') (mul_nonneg ht (sq_nonneg _))

variable {ι κ : Type*} [Fintype ι]

def block (a : κ → ι → ℂ) (q : κ → ℝ) (s : Finset κ) (g : ι → ℂ) :=
  ∏ i ∈ s, factor (q i) (lin (a i) g)
def avg (a : κ → ι → ℂ) (q : κ → ℝ) (s : Finset κ) :=
  ∫ g, block a q s g ∂law ι

theorem block_ok (a : κ → ι → ℂ) (q : κ → ℝ) (s : Finset κ) :
    Moments (law ι) (block a q s) :=
  Moments.prod s fun i _ => (Moments.const (1-q i)).add
    (((lin_moments (a i)).norm.pow 2).cmul (q i))

theorem avg_pos {a : κ → ι → ℂ} (ha : ∀ i, energy (a i) = 1)
    {q : κ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset κ) :
    0 < avg a q s := by
  have hn : ∀ᵐ g ∂law ι, ∀ i ∈ s, lin (a i) g ≠ 0 :=
    (ae_ball_iff (Finset.countable_toSet s)).mpr fun i _ =>
      lin_ne_zero (by rw [ha];norm_num)
  have hp : ∀ᵐ g ∂law ι, 0 < block a q s g := by
    filter_upwards [hn] with g hg
    apply prod_pos
    intro i hi
    rcases (hq i).2.eq_or_lt with he|he
    · simpa [factor,he] using (pow_pos (norm_pos_iff.mpr (hg i hi)) 2)
    exact factor_pos (hq i).1 he _
  rw [avg, integral_pos_iff_support_of_nonneg_ae
    (hp.mono fun _ h => h.le) (block_ok a q s).int]
  have he : Function.support (block a q s) =ᵐ[law ι] Set.univ := by
    filter_upwards [hp] with z hz
    simp [Function.mem_support,hz.ne']
  rw [measure_congr he,measure_univ]
  exact zero_lt_one

variable [Fintype κ]

theorem avg_one [DecidableEq κ] (a : Matrix κ ι ℂ) :
    ((avg (fun i => a i) 1 univ):ℂ) = (a * aᴴ).permanent := by
  let f := fun w : κ → ℂ => ∏ i, ((‖w i‖:ℝ):ℂ)^2
  have ht := integral_prod_norm_sq_sub_properComplexGaussianMeasure (0:κ → ℂ)
    (posSemidef_self_mul_conjTranspose a) id
  have h : (∫ w, f w ∂properComplexGaussianMeasure (0:κ → ℂ) (a*aᴴ)) =
      (a*aᴴ).permanent := by
    simpa [f] using ht
  have hm : MeasurePreserving (fun v => a *ᵥ v) (law ι)
      (properComplexGaussianMeasure (0:κ → ℂ) (a*aᴴ)) :=
    ⟨by unfold mulVec dotProduct;fun_prop,map_mulVec_pi_properComplexGaussianScalar a⟩
  rw [← h, ← transfer hm (g:=f) (by apply Continuous.aestronglyMeasurable; unfold f;fun_prop),avg,← integral_complex_ofReal]
  simp [block,factor,f,mulVec,dotProduct,lin]

def retain (x : κ → ℝ) (i : κ) := 1/(1+x i)

omit [Fintype κ] in
theorem retain_ok {x : κ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : κ) :
    retain x i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg zero_le_one (by linarith [hx i]),div_le_self zero_le_one (by linarith [hx i])⟩

theorem avg_retain (a : κ → ι → ℂ) {x : κ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    avg a (retain x) univ * (∏ i, (1+x i)) = base a x := by
  unfold avg base
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only [block,product,retain,factor]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have := hx i
  field_simp
  ring

theorem log_base {a : κ → ι → ℂ} (ha : ∀ i, energy (a i) = 1)
    {x : κ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 < base a x ∧ log (base a x) =
      log (avg a (retain x) univ) + ∑ i, log (1+x i) := by
  have hp (i : κ) : 0 < 1+x i := by linarith [hx i]
  have hu := avg_pos ha (retain_ok hx) univ
  have hv := prod_pos (s:=univ) (fun i _ => hp i)
  rw [← avg_retain a hx,log_mul hu.ne' hv.ne',log_prod (fun i _ => (hp i).ne')]
  exact ⟨mul_pos hu hv,rfl⟩

theorem log_trial {η : Type*} [Fintype η] {a : κ → ι → ℂ}
    (ha : ∀ i, energy (a i) = 1) {B : Matrix ι η ℂ} {x y : κ → ℝ}
    (ht : ∀ i, Radial.Valid (y i) (noise a B i) (x i)) :
    log (avg a (retain x) univ) - cost B +
        ∑ i, (log ((1+x i)/(1+y i)) + Δ (y i) (noise a B i) (x i)) ≤
      log (avg a (retain y) univ) := by
  obtain ⟨h1,hx⟩ := log_base ha (fun i => (ht i).px.le)
  obtain ⟨h2,hy⟩ := log_base ha (fun i => (ht i).ny)
  have hh := log_le_log (by positivity) (one_trial ha ht)
  rw [log_mul (exp_pos _).ne' h1.ne',log_exp,hx,hy] at hh
  have he (i : κ) : log ((1+x i)/(1+y i)) = log (1+x i) - log (1+y i) :=
    log_div (by linarith [(ht i).px]) (by linarith [(ht i).ny])
  simp_rw [he,sum_add_distrib,sum_sub_distrib]
  linarith only [hh]

end OrdinaryLieb.Gauss
