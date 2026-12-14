module
public import OrdinaryLieb.Site
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-! Moment calculus for scalar and vector complex Gaussian coordinates. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory TauCeti.Probability Finset ComplexConjugate Filter

abbrev γ := properComplexGaussianScalar
abbrev law (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι => γ

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} {E : Type*} [NormedAddCommGroup E]

def Moments (μ : Measure α) (f : α → E) := ∀ p : ENNReal, p ≠ ⊤ → MemLp f p μ

namespace Moments
variable {f g : α → E}

theorem const [IsFiniteMeasure μ] (a : E) : Moments μ (fun _ => a) :=
  fun _ _ => memLp_const a

theorem two (hf : Moments μ f) : MemLp f 2 μ := hf 2 (by norm_num)
theorem int [IsFiniteMeasure μ] (hf : Moments μ f) : Integrable f μ :=
  (hf 1 (by simp)).integrable le_rfl

theorem add (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun z => f z + g z) := fun _ hp => (hf _ hp).add (hg _ hp)
theorem sub (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun z => f z - g z) := fun _ hp => (hf _ hp).sub (hg _ hp)
theorem norm (hf : Moments μ f) : Moments μ (fun z => ‖f z‖) :=
  fun _ hp => (hf _ hp).norm
theorem comp {u : β → α} (hf : Moments μ f) (h : MeasurePreserving u ν μ) :
    Moments ν (fun x => f (u x)) := fun _ hp => (hf _ hp).comp_measurePreserving h

theorem fst (hf : Moments μ f) [IsProbabilityMeasure ν] :
    Moments (μ.prod ν) (fun x => f x.1) := hf.comp measurePreserving_fst
theorem snd [SFinite μ] (hf : Moments μ f) [IsProbabilityMeasure ν] :
    Moments (ν.prod μ) (fun x => f x.2) := hf.comp measurePreserving_snd

theorem sum [IsFiniteMeasure μ] {u : ι → α → E} (s : Finset ι)
    (hu : ∀ i ∈ s, Moments μ (u i)) : Moments μ (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (μ:=μ) (0:E))
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hu _ (mem_insert_self ..)).add (ih fun j hj => hu _ (mem_insert_of_mem hj))

theorem star {f : α → ℂ} (hf : Moments μ f) : Moments μ (fun z => conj (f z)) := by
  intro p hp
  apply (hf p hp).mono
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable (hf p hp).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by simp

theorem real {f : α → ℂ} (hf : Moments μ f) : Moments μ (fun z => (f z).re) := by
  intro p hp
  apply (hf p hp).mono
  · exact Complex.continuous_re.comp_aestronglyMeasurable (hf p hp).aestronglyMeasurable
  exact Eventually.of_forall fun z => by simpa using Complex.abs_re_le_norm (f z)

theorem complex {f : α → ℝ} (hf : Moments μ f) : Moments μ (fun z => (f z:ℂ)) :=
  fun p hp => (hf p hp).ofReal

variable {R : Type*} [NormedRing R] {f g : α → R}
theorem mul (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun z => f z * g z) := by
  intro p hp
  have h : p*2 ≠ ⊤ := ENNReal.mul_ne_top hp (by norm_num)
  have : ENNReal.HolderTriple (p*2) (p*2) p := by
    constructor
    rw [ENNReal.mul_inv (by right;norm_num) (Or.inl hp), ← div_eq_mul_inv,ENNReal.add_halves]
  exact (hf _ h).fun_mul (hg _ h)

theorem cmul (hf : Moments μ f) (a : R) : Moments μ (fun z => a*f z) :=
  fun _ hp => (hf _ hp).const_mul a

theorem times (hf : Moments μ f) {g : α → R} (hg : MemLp g 2 μ) :
    Integrable (fun z => f z * g z) μ := hf.two.integrable_mul hg

theorem pow [IsFiniteMeasure μ] (hf : Moments μ f) (k : ℕ) :
    Moments μ (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using (const (μ:=μ) (1:R))
  | succ k ih => simp_rw [pow_succ]; exact ih.mul hf

theorem prod {K : Type*} [NormedCommRing K] [IsFiniteMeasure μ] {u : ι → α → K}
    (s : Finset ι) (hu : ∀ i ∈ s, Moments μ (u i)) :
    Moments μ (fun z => ∏ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (μ:=μ) (1:K))
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (hu _ (mem_insert_self ..)).mul (ih fun j hj => hu _ (mem_insert_of_mem hj))
end Moments

theorem scalar : Moments γ (fun z => z) := memLp_id_properComplexGaussianScalar

variable [Fintype ι]

theorem coord (i : ι) : Moments (law ι) (fun z => z i) :=
  scalar.comp (measurePreserving_eval (fun _ : ι => γ) i)

def lin (a z : ι → ℂ) := ∑ i, a i*z i
def energy (a : ι → ℂ) := ∑ i, ‖a i‖^2

theorem lin_moments (a : ι → ℂ) : Moments (law ι) (lin a) :=
  Moments.sum univ fun i _ => (coord i).cmul (a i)

@[fun_prop] theorem continuous_lin (a : ι → ℂ) : Continuous (lin a) := by unfold lin;fun_prop

theorem energy_nonneg (a : ι → ℂ) : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _

theorem lin_law (a : ι → ℂ) :
    (law ι).map (lin a) = γ.map (fun z => (Real.sqrt (energy a) : ℂ)*z) :=
  map_sum_mul_pi_properComplexGaussianScalar a

theorem unit_law {a : ι → ℂ} (ha : energy a = 1) :
    MeasurePreserving (lin a) (law ι) γ :=
  ⟨(continuous_lin _).measurable,by rw [lin_law,ha];simp⟩

theorem radial_law : MeasurePreserving (fun z : ℂ => ‖z‖^2) γ Radial.ν :=
  ⟨by fun_prop,map_norm_sq_properComplexGaussianScalar⟩

end OrdinaryLieb.Gauss
