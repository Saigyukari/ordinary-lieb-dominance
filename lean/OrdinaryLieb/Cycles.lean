module
public import OrdinaryLieb.Dilution
public import Mathlib.GroupTheory.Perm.Centralizer

/-! Exact change from permutations to modes indexed by cycle types.
Mathlib removes the fixed points when forming a cycle type. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
def modes : Finset (Multiset ℕ) := univ.image (Perm.cycleType (α := ι))
def fiber (μ : Multiset ℕ) : Finset (Perm ι) := {σ | σ.cycleType = μ}
def zFactor (μ : Multiset ℕ) : ℕ :=
  μ.prod * ∏ j ∈ μ.toFinset, (μ.count j).factorial
def mass (n : ℕ) (μ : Multiset ℕ) : ℝ :=
  (n.descFactorial μ.sum : ℝ) / zFactor μ

variable {ι} {μ : Multiset ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

theorem mem_modes_iff :
    μ ∈ modes ι ↔ μ.sum ≤ Fintype.card ι ∧ ∀ j ∈ μ, 2 ≤ j := by
  simp only [modes, mem_image, mem_univ, true_and]
  exact Perm.exists_with_cycleType_iff ι

@[simp] theorem cycle_mem_modes (σ : Perm ι) : σ.cycleType ∈ modes ι :=
  mem_image_of_mem _ (mem_univ _)

@[simp] theorem empty_mem_modes : (0 : Multiset ℕ) ∈ modes ι := by
  simpa using cycle_mem_modes (1 : Perm ι)

theorem modes_card_le (hμ : μ ∈ modes ι) : μ.card ≤ Fintype.card ι / 2 := by
  obtain ⟨h1,h2⟩ := mem_modes_iff.mp hμ
  have e := Multiset.card_nsmul_le_sum h2
  rw [smul_eq_mul] at e
  omega

theorem zFactor_pos (hμ : μ ∈ modes ι) : 0 < zFactor μ := by
  exact Nat.mul_pos (Multiset.prod_pos (fun j hj =>
    lt_of_lt_of_le Nat.zero_lt_two ((mem_modes_iff.mp hμ).2 j hj)))
      (prod_pos (fun j _ => Nat.factorial_pos _))

theorem fiber_card_mul (hμ : μ ∈ modes ι) :
    (fiber ι μ).card * zFactor μ = (Fintype.card ι).descFactorial μ.sum := by
  have h := Perm.card_of_cycleType_mul_eq ι μ
  rw [ite_eq_left (mem_modes_iff.mp hμ)] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (Fintype.card ι - μ.sum))
  rw [Nat.factorial_mul_descFactorial (mem_modes_iff.mp hμ).1, ← h]
  unfold fiber zFactor
  ac_rfl

theorem fiber_card (hμ : μ ∈ modes ι) :
    ((fiber ι μ).card : ℝ) = mass (Fintype.card ι) μ := by
  apply (eq_div_iff (by exact_mod_cast (zFactor_pos hμ).ne' : (zFactor μ : ℝ) ≠ 0)).mpr
  exact_mod_cast fiber_card_mul hμ

theorem mass_pos (hμ : μ ∈ modes ι) : 0 < mass (Fintype.card ι) μ := by
  have hd := Nat.descFactorial_pos.mpr (mem_modes_iff.mp hμ).1
  exact div_pos (by exact_mod_cast hd) (by exact_mod_cast zFactor_pos hμ)

@[simp] theorem mass_empty (n : ℕ) : mass n 0 = 1 := by simp [mass, zFactor]

theorem sum_modes {R : Type*} [AddCommMonoid R] (f : Perm ι → R) :
    (∑ μ ∈ modes ι, ∑ σ ∈ fiber ι μ, f σ) = ∑ σ, f σ :=
  sum_fiberwise_of_maps_to (fun σ _ => cycle_mem_modes σ) f

theorem sum_mode_count (f : Multiset ℕ → ℝ) :
    (∑ σ : Perm ι, f σ.cycleType) = ∑ μ ∈ modes ι, mass (Fintype.card ι) μ * f μ := by
  rw [← sum_modes]
  apply sum_congr rfl
  intro μ hμ
  rw [← fiber_card hμ, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro σ hσ
  rw [(mem_filter.mp hσ).2]

/-- Character ratio at this mode, with zero outside the level. -/
def modeScore (μ : Multiset ℕ) : ℂ :=
  if h : ∃ σ : Perm ι, σ.cycleType = μ then score ρ h.choose else 0

@[simp] theorem modeScore_cycle (σ : Perm ι) : modeScore ρ σ.cycleType = score ρ σ := by
  have h : ∃ τ : Perm ι, τ.cycleType = σ.cycleType := ⟨σ,rfl⟩
  rw [modeScore, dite_eq_left h]
  obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr h.choose_spec)
  exact (score_conj ρ _ u).symm.trans (congrArg (score ρ) hu)

@[simp] theorem modeScore_empty [FiniteDimensional ℂ V] [Nontrivial V] :
    modeScore ρ 0 = 1 := by
  simpa using (modeScore_cycle ρ 1)

def modeWord (A : Matrix ι ι ℂ) (μ : Multiset ℕ) : ℂ :=
  ∑ σ ∈ fiber ι μ, word A σ

theorem immanant_modes (A : Matrix ι ι ℂ) :
    immanant ρ A = ∑ μ ∈ modes ι, modeScore ρ μ * modeWord A μ := by
  rw [immanant, ← sum_modes]
  apply sum_congr rfl
  intro μ _
  rw [modeWord, mul_sum]
  apply sum_congr rfl
  intro σ hσ
  rw [← (mem_filter.mp hσ).2, modeScore_cycle]

theorem returns_modes (u : ℝ) :
    returns ρ u = ∑ μ ∈ modes ι,
      mass (Fintype.card ι) μ * (u^μ.sum * ‖modeScore ρ μ‖^2) := by
  rw [← sum_mode_count (ι := ι) (fun μ => u^μ.sum * ‖modeScore ρ μ‖^2)]
  simp only [returns, modeScore_cycle, Perm.sum_cycleType, Complex.normSq_eq_norm_sq]

/-- Cycles grouped by their number, irrespective of the number of fixed points. -/
def counts (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℕ) : Finset (Multiset ℕ) :=
  {μ ∈ modes ι | μ.card = a}

theorem sum_counts {R : Type*} [AddCommMonoid R] (f : Multiset ℕ → R) :
    (∑ a ∈ range (Fintype.card ι / 2 + 1), ∑ μ ∈ counts ι a, f μ) =
      ∑ μ ∈ modes ι, f μ :=
  sum_fiberwise_of_maps_to (fun _ h => mem_range.mpr (Nat.lt_succ_of_le (modes_card_le h))) f

@[simp] theorem counts_zero : counts ι 0 = {0} := by
  ext μ
  simp [counts, Multiset.card_eq_zero]
  rintro rfl
  simp

end OrdinaryLieb
