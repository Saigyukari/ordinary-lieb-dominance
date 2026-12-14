module
public import OrdinaryLieb.Cycles
public import OrdinaryLieb.Energy

/-! A cycle at the matrix level is first summed with its complex phases.
Absolute values enter only after that summation. Both the single-color and
two-color estimates are instances of the same weighted Cauchy inequality. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

def coloredReturns (u v : ℝ) : ℝ :=
  ∑ σ : Perm ι, v^σ.cycleType.card * u^σ.supportFinset.card * Complex.normSq (score ρ σ)

@[simp] theorem colored_one (u : ℝ) : coloredReturns ρ u 1 = returns ρ u := by
  simp [coloredReturns, returns]

def modeWeight (n : ℕ) (u v : ℝ) (μ : Multiset ℕ) : ℝ :=
  mass n μ * (v^μ.card * u^μ.sum)

theorem colored_modes (u v : ℝ) :
    coloredReturns ρ u v = ∑ μ ∈ modes ι,
      modeWeight (Fintype.card ι) u v μ * ‖modeScore ρ μ‖^2 := by
  simp only [modeWeight, mul_assoc]
  rw [← sum_mode_count (ι := ι) (fun μ => v^μ.card * (u^μ.sum * ‖modeScore ρ μ‖^2))]
  simp only [coloredReturns, modeScore_cycle, Perm.sum_cycleType, Complex.normSq_eq_norm_sq,
    mul_assoc]

variable {a : ℕ} {u v : ℝ}

theorem modeWeight_pos (hu : 0 < u) (hv : 0 < v) {μ : Multiset ℕ} (hμ : μ ∈ modes ι) :
    0 < modeWeight (Fintype.card ι) u v μ :=
  mul_pos (mass_pos hμ) (mul_pos (pow_pos hv _) (pow_pos hu _))

/-- Weighted Cauchy–Schwarz with weights carried by the first factor. -/
theorem weighted_sq_bound {α : Type*} (s : Finset α) (f g w : α → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤
      (∑ i ∈ s, w i * (f i)^2) * ∑ i ∈ s, (g i)^2 / w i := by
  have h0 (i) (hi : i ∈ s) : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i hi)).ne'
  have h1 : ∑ i ∈ s, f i * g i =
      ∑ i ∈ s, (Real.sqrt (w i) * f i) * (g i / Real.sqrt (w i)) := by
    apply sum_congr rfl
    intro i hi
    have := h0 _ hi
    field_simp
  rw [h1]
  apply le_trans (sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * f i)
    (fun i => g i / Real.sqrt (w i)))
  apply le_of_eq
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  · apply sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (hw i hi).le]

theorem count_square [FiniteDimensional ℂ V] [Nontrivial V]
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (g : Multiset ℕ → ℝ) :
    (∑ μ ∈ counts ι a, ‖modeScore ρ μ‖ * g μ)^2 ≤
      (coloredReturns ρ u v - 1) *
        ∑ μ ∈ counts ι a, g μ ^ 2 / modeWeight (Fintype.card ι) u v μ := by
  let w := modeWeight (Fintype.card ι) u v
  have hw : ∀ μ ∈ counts ι a, 0 < w μ :=
    fun _ h => modeWeight_pos hu hv (mem_filter.mp h).1
  apply le_trans (weighted_sq_bound _ _ _ w hw)
  apply mul_le_mul_of_nonneg_right
  · have hs : counts ι a ⊆ (modes ι).erase 0 := by
      intro μ hμ
      obtain ⟨hμ,hc⟩ := mem_filter.mp hμ
      exact mem_erase.mpr ⟨Multiset.card_pos.mp (hc.symm ▸ ha),hμ⟩
    have h := sum_le_sum_of_subset_of_nonneg
      (f := fun μ => w μ * ‖modeScore ρ μ‖^2) hs
      (fun _ hμ _ => mul_nonneg (modeWeight_pos hu hv (mem_of_mem_erase hμ)).le (sq_nonneg _))
    rw [sum_erase_eq_sub empty_mem_modes] at h
    have he : w 0 * ‖modeScore ρ 0‖^2 = 1 := by simp [w,modeWeight]
    rw [he] at h
    rw [colored_modes]
    exact h
  · exact sum_nonneg fun μ hμ => div_nonneg (sq_nonneg _) (hw μ hμ).le

namespace Energy

/-- Ordered matching loss, with the empty matching of mass one. -/
def matchRatio (n a : ℕ) : ℝ :=
  ((n/2).descFactorial a : ℝ) / (↑(n/2) : ℝ)^a

/-- Cost of excluding repeat visits on the internal paths. -/
def exclusion (N l : ℕ) : ℝ :=
  Real.sqrt ((N : ℝ)^(2*N) / (((N:ℝ)+l)^(N+l) * (↑(N-l) : ℝ)^(N-l)))

def cycleFactor (n : ℕ) (μ : Multiset ℕ) : ℝ :=
  let a := μ.card
  let l := μ.sum - 2*a
  matchRatio n a * (26/5)^l * exclusion (n-2*a) l / zFactor μ

def normalizedFactor (n : ℕ) (μ : Multiset ℕ) : ℝ :=
  cycleFactor n μ * (μ.card.factorial : ℝ) / rate^μ.card

def D (a : ℕ) : ℝ :=
  ∑ μ ∈ counts ι a, ‖modeScore ρ μ‖ * normalizedFactor (Fintype.card ι) μ

theorem normalizedFactor_nonneg (n : ℕ) (μ : Multiset ℕ) : 0 ≤ normalizedFactor n μ := by
  unfold normalizedFactor cycleFactor matchRatio exclusion rate
  dsimp only
  positivity

theorem D_nonneg (a : ℕ) : 0 ≤ D ρ a :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (normalizedFactor_nonneg _ _)

@[simp] theorem D_zero [FiniteDimensional ℂ V] [Nontrivial V] : D ρ 0 = 1 := by
  simp only [D, counts_zero, sum_singleton, modeScore_empty, norm_one, one_mul,
    normalizedFactor, cycleFactor, matchRatio, exclusion, zFactor]
  simp [pow_add, two_mul, ← sq, div_self]

theorem D_square [FiniteDimensional ℂ V] [Nontrivial V]
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    D ρ a ^ 2 ≤ (coloredReturns ρ u v - 1) *
      ∑ μ ∈ counts ι a, normalizedFactor (Fintype.card ι) μ ^ 2 /
        modeWeight (Fintype.card ι) u v μ :=
  count_square ρ ha hu hv _

theorem normalize_slot (n : ℕ) (μ : Multiset ℕ) (E : ℝ) :
    normalizedFactor n μ * slot E μ.card = cycleFactor n μ * E^μ.card := by
  rw [normalizedFactor, slot, mul_pow]
  have hf : (μ.card.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hr := rate_pos.ne'
  field_simp

/-- This is the matrix estimate needed for each cycle type. -/
def Matching (A : Matrix ι ι ℂ) (E : ℝ) : Prop :=
  ∀ μ ∈ modes ι, ‖modeWord A μ‖ ≤ cycleFactor (Fintype.card ι) μ * E^μ.card

theorem immanant_le_poly {A : Matrix ι ι ℂ} {E : ℝ} (hm : Matching A E) :
    (immanant ρ A).re ≤ poly (D ρ) (Fintype.card ι) E := by
  rw [immanant_modes, Complex.re_sum, ← sum_counts, poly]
  apply sum_le_sum
  intro a _
  rw [D, sum_mul]
  apply sum_le_sum
  intro μ hμ
  obtain ⟨hmμ,e⟩ := mem_filter.mp hμ
  rw [← e]
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul, mul_assoc, normalize_slot]
  exact mul_le_mul_of_nonneg_left (hm μ hmμ) (norm_nonneg _)

end Energy
end OrdinaryLieb
