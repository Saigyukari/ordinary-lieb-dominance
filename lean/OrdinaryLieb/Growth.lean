module
public import OrdinaryLieb.Cycles

/-! Plancherel growth in character coordinates.

A vector of coefficients c represents the function ∑ c(μ) χ(μ)/χ(1)
on irreducibles. Terms outside the specified level are ignored. Restriction
of representations acts by extension by zero on these coefficients.
The reciprocal conjugacy-class sizes give the dual metric. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Growth
open Finset Equiv Matrix ComplexConjugate

abbrev Coeff := Multiset ℕ → ℝ
def level (n : ℕ) := modes (Fin n)
def cut (n : ℕ) (f : Coeff) : Coeff := fun μ => if μ ∈ level n then f μ else 0
def ratio (n N k : ℕ) : ℝ := (n.descFactorial k : ℝ) / N.descFactorial k
def adj (n N : ℕ) (f : Coeff) : Coeff := cut n fun μ => ratio n N μ.sum * f μ
def metric (n : ℕ) (f g : Coeff) : ℝ := ∑ μ ∈ level n, f μ * g μ / mass n μ
def Q (u : ℝ) (f : Coeff) : Coeff := fun μ => u^μ.sum * f μ

variable {n N k : ℕ} {μ : Multiset ℕ} {ι κ V : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

theorem level_iff : μ ∈ level n ↔ μ.sum ≤ n ∧ ∀ a ∈ μ, 2 ≤ a := by
  simp only [level, mem_modes_iff, Fintype.card_fin]

@[simp] theorem level_card : level (Fintype.card ι) = modes ι := by
  ext μ
  rw [level_iff, mem_modes_iff]

theorem level_mono (h : n ≤ N) : level n ⊆ level N := by
  intro μ hμ
  obtain ⟨hl,hp⟩ := level_iff.mp hμ
  exact level_iff.mpr ⟨hl.trans h,hp⟩

theorem level_mass (hμ : μ ∈ level n) : 0 < mass n μ := by
  simpa using mass_pos (ι := Fin n) hμ

theorem mass_ratio (hμ : μ ∈ level n) :
    mass n μ / mass N μ = ratio n N μ.sum := by
  have hz : (zFactor μ : ℝ) ≠ 0 := by exact_mod_cast (zFactor_pos (ι := Fin n) hμ).ne'
  rw [mass, mass, div_div_div_cancel_right₀ hz, ratio]

@[simp] theorem cut_inside (f : Coeff) (hμ : μ ∈ level n) : cut n f μ = f μ :=
  ite_eq_left hμ

@[simp] theorem cut_outside (f : Coeff) (hμ : μ ∉ level n) : cut n f μ = 0 :=
  ite_eq_right hμ

theorem adjoint (h : n ≤ N) (f g : Coeff) :
    metric N (cut n f) g = metric n f (adj n N g) := by
  unfold metric
  rw [← sum_subset (level_mono h) (f := fun μ => cut n f μ * g μ / mass N μ)
    (fun _ _ hμ => by rw [cut_outside f hμ, zero_mul, zero_div])]
  apply sum_congr rfl
  intro μ hμ
  rw [cut_inside f hμ, adj, cut_inside _ hμ, ← mass_ratio hμ]
  have hp := (level_mass hμ).ne'
  field_simp

theorem round_trip (f : Coeff) (hμ : μ ∈ level n) (N : ℕ) :
    adj n N (cut n f) μ = ratio n N μ.sum * f μ := by simp [adj,hμ]

/-- An orthonormal cycle coordinate. -/
def basisMode (n : ℕ) (μ : Multiset ℕ) : Coeff :=
  fun ν => if ν = μ then Real.sqrt (mass n μ) else 0

theorem mode_orthonormal (hμ : μ ∈ level n) (ν : Multiset ℕ) :
    metric n (basisMode n μ) (basisMode n ν) = if μ = ν then 1 else 0 := by
  rw [metric, sum_eq_single_of_mem μ hμ]
  · by_cases h : μ = ν
    · subst ν
      simp only [basisMode, ite_true, ← sq, Real.sq_sqrt (level_mass hμ).le,
        div_self (level_mass hμ).ne']
    · simp [basisMode,h]
  intro ν' _ hne
  simp [basisMode,hne]

theorem singular_value (h : n ≤ N) (hμ : μ ∈ level n) :
    cut n (basisMode n μ) =
      (Real.sqrt (ratio n N μ.sum)) • basisMode N μ := by
  funext ν
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases e : ν = μ
  · subst ν
    rw [cut_inside _ hμ, ← mass_ratio hμ, Real.sqrt_div (level_mass hμ).le]
    simp only [basisMode, ite_true]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (level_mass (level_mono h hμ))).ne']
  simp [cut, basisMode, e]

theorem semigroup (u v : ℝ) (f : Coeff) : Q u (Q v f) = Q (u*v) f := by
  funext μ
  simp only [Q, mul_pow, mul_assoc]

/-- Evaluation of a class function expansion on any representation. -/
def evalRep (f : Coeff) : ℝ :=
  ∑ μ ∈ modes ι, f μ * (modeScore ρ μ).re

def restrict {p : ι → Prop} [DecidablePred p] (e : κ ≃ Subtype p) :
    Representation ℂ (Perm κ) V :=
  MonoidHom.comp ρ (Perm.extendDomainHom e)

theorem restrict_score {p : ι → Prop} [DecidablePred p] (e : κ ≃ Subtype p)
    (hμ : μ ∈ modes κ) :
    modeScore (restrict ρ e) μ = modeScore ρ μ := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hμ
  rw [modeScore_cycle, ← Perm.cycleType_extendDomain e (g := σ), modeScore_cycle]
  rfl

/-- In the expansion in character ratios, T is exactly extension by zero.
This is proved for the actual representation restriction, even when reducible. -/
theorem eval_restrict {p : ι → Prop} [DecidablePred p] (e : κ ≃ Subtype p) (f : Coeff) :
    evalRep ρ (cut (Fintype.card κ) f) = evalRep (restrict ρ e) f := by
  have h : modes κ ⊆ modes ι := by
    intro μ hμ
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hμ
    rw [← Perm.cycleType_extendDomain e (g := σ)]
    exact cycle_mem_modes _
  unfold evalRep
  rw [← sum_subset h (f := fun μ => cut (Fintype.card κ) f μ * (modeScore ρ μ).re)
    (fun μ _ hμ => by simp [cut, hμ])]
  apply sum_congr rfl
  intro μ hμ
  simp only [cut, level_card, ite_eq_left hμ, restrict_score ρ e hμ]

end OrdinaryLieb.Growth
