module
public import OrdinaryLieb.Central
public import OrdinaryLieb.Restriction

/-! A finite Markov matrix on all distinct irreducible characters.
This closes the normalization and kernel composition steps without referring
to an externally supplied or computed character table. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Growth
open Module Finset Equiv Matrix
open scoped ComplexOrder

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (Perm ι) V) (π : Representation ℂ (Perm ι) W)

def weight (χ : Perm ι → ℂ) : ℂ := (χ 1)^2 / Fintype.card (Perm ι)
def coefficientEval (χ f : Perm ι → ℂ) := ∑ g, f g * characterRatio χ g
def kernel (u : ℝ) (ψ χ : Perm ι → ℂ) : ℂ :=
  weight χ * ∑ g : Perm ι, (u : ℂ)^g.supportFinset.card *
    (characterRatio χ g * characterRatio ψ g)

omit [Fintype ι] [DecidableEq ι] in
theorem ratio_rep [FiniteDimensional ℂ V] (g : Perm ι) :
    characterRatio ρ.character g = score ρ g := by
  rw [characterRatio,Representation.char_one,score]

theorem weight_rep [FiniteDimensional ℂ V] :
    weight ρ.character = (plancherel ρ : ℂ) := by
  simp [weight,plancherel,Representation.char_one,Nat.card_eq_fintype_card]

theorem kernel_rep [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Nontrivial V]
    [Nontrivial W] [ρ.IsIrreducible] [π.IsIrreducible] (u : ℝ) :
    kernel u π.character ρ.character = (evalRep π (Q u (indicatorRep ρ)) : ℂ) := by
  have he : evalRep π (Q u (indicatorRep ρ)) = plancherel ρ * evalRep π (Q u (point ρ)) := by
    simp only [evalRep, Q, indicatorRep, mul_sum]
    apply sum_congr rfl
    intro μ _
    ring
  rw [he, Q_point, kernel, weight_rep]
  simp only [ratio_rep, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, score_real]

theorem kernel_nonneg {χ ψ : Perm ι → ℂ} (hψ : SimpleChar ψ) (hχ : SimpleChar χ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ kernel u ψ χ := by
  obtain ⟨d,_,π,_,rfl⟩ := hψ
  obtain ⟨m,_,ρ,_,rfl⟩ := hχ
  rw [kernel_rep, Complex.zero_le_real]
  exact Q_nonneg ρ π hu hu'

theorem kernel_return [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible] (u : ℝ) :
    kernel u ρ.character ρ.character = weight ρ.character * (returns ρ u : ℂ) := by
  rw [kernel_rep,Q_diagonal,weight_rep,Complex.ofReal_mul]

theorem kernel_reversible (χ ψ : Perm ι → ℂ) (u : ℝ) :
    weight ψ * kernel u ψ χ = weight χ * kernel u χ ψ := by
  rw [kernel,kernel,mul_left_comm (weight ψ)]
  congr 2
  apply sum_congr rfl
  intro g _
  rw [mul_comm (characterRatio χ g)]

theorem weight_cancel {χ : Perm ι → ℂ} (h : SimpleChar χ) (g x : Perm ι) :
    (Fintype.card (Perm ι) : ℂ) *
       (weight χ * (characterRatio χ g * characterRatio χ x)) = χ g * χ x := by
  have hn : (Fintype.card (Perm ι) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd := h.degree_ne
  unfold weight characterRatio
  field_simp

theorem weighted_pair (g x : Perm ι) :
    (Fintype.card (Perm ι) : ℂ) *
      (∑ χ ∈ table (Perm ι), weight χ * (characterRatio χ g * characterRatio χ x)) =
      ∑ r : Perm ι, if g = r*x*r⁻¹ then (1 : ℂ) else 0 := by
  have h := column_pair g x
  rw [mul_sum]
  have e : (∑ χ ∈ table (Perm ι), χ g * χ x⁻¹) =
      ∑ r : Perm ι, if g = r*x*r⁻¹ then (1 : ℂ) else 0 := by
    refine h.trans (sum_congr rfl fun r _ => ?_)
    by_cases h : g = r*x*r⁻¹ <;> simp [h]
  rw [← e]
  apply sum_congr rfl
  intro χ hχ
  rw [weight_cancel (table_simple hχ),simple_inv (table_simple hχ)]

theorem unweight {H : Perm ι → ℂ} (h : ∀ r x, H (r*x*r⁻¹) = H x) (x : Perm ι) :
    ∑ g, H g * (∑ χ ∈ table (Perm ι), weight χ *
      (characterRatio χ g * characterRatio χ x)) = H x := by
  have hn : (Fintype.card (Perm ι) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_sum]
  have e (g : Perm ι) :
      (Fintype.card (Perm ι) : ℂ) *
        (H g * (∑ χ ∈ table (Perm ι), weight χ *
          (characterRatio χ g * characterRatio χ x))) =
      ∑ r, if g = r*x*r⁻¹ then H g else 0 := by
    rw [mul_left_comm, weighted_pair, mul_sum]
    simp [mul_ite]
  simp_rw [e]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true,h,sum_const,card_univ,nsmul_eq_mul]


theorem kernel_mode {ψ : Perm ι → ℂ} (hψ : SimpleChar ψ) (u : ℝ) (x : Perm ι) :
    ∑ χ ∈ table (Perm ι), kernel u ψ χ * characterRatio χ x =
    (u:ℂ)^x.supportFinset.card * characterRatio ψ x := by
  let H : Perm ι → ℂ := fun g => (u:ℂ)^g.supportFinset.card * characterRatio ψ g
  have hh : ∀ r g, H (r*g*r⁻¹) = H g := by
    obtain ⟨d,_,τ,_,rfl⟩ := hψ
    intro r g
    simp only [H, ← Perm.sum_cycleType, Perm.cycleType_conj, ratio_rep, score_conj]
  change _ = H x
  rw [← unweight hh x]
  simp only [kernel, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro χ _
  dsimp only [H]
  ring

theorem kernel_total {ψ : Perm ι → ℂ} (hψ : SimpleChar ψ) (u : ℝ) :
    ∑ χ ∈ table (Perm ι), kernel u ψ χ = 1 := by
  have e := kernel_mode hψ u 1
  rw [Perm.supportFinset_one,card_empty,pow_zero,one_mul,characterRatio,div_self hψ.degree_ne] at e
  refine Eq.trans ?_ e
  exact sum_congr rfl fun χ hχ => by rw [characterRatio, div_self (table_simple hχ).degree_ne,
    mul_one]

theorem kernel_times {ψ : Perm ι → ℂ} (hψ : SimpleChar ψ) (u : ℝ) (f : Perm ι → ℂ) :
    ∑ χ ∈ table (Perm ι), kernel u ψ χ * coefficientEval χ f =
    ∑ x, f x * ((u:ℂ)^x.supportFinset.card * characterRatio ψ x) := by
  simp only [coefficientEval,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← kernel_mode hψ, mul_sum]
  exact sum_congr rfl fun χ _ => mul_left_comm _ _ _

theorem kernel_immanant {ψ : Perm ι → ℂ} (hψ : SimpleChar ψ) (u : ℝ) (A : Matrix ι ι ℂ) :
    ∑ χ ∈ table (Perm ι), kernel u ψ χ * value χ A = value ψ (dilute u A) := by
  have he (χ : Perm ι → ℂ) : value χ A = coefficientEval χ (word A) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp only [he, kernel_times hψ]
  simp only [value, word_dilute]
  apply sum_congr rfl
  intro x _
  ring

theorem kernel_mul {ψ : Perm ι → ℂ} (hψ : SimpleChar ψ) (τ : Perm ι → ℂ) (u v : ℝ) :
    ∑ χ ∈ table (Perm ι), kernel u ψ χ * kernel v χ τ = kernel (u*v) ψ τ := by
  let f (g : Perm ι) := weight τ * ((v:ℂ)^g.supportFinset.card * characterRatio τ g)
  have he (χ : Perm ι → ℂ) : kernel v χ τ = coefficientEval χ f := by
    simp only [kernel, coefficientEval, f, mul_sum, mul_assoc]
  simp only [he, kernel_times hψ]
  simp only [kernel, f, mul_sum, Complex.ofReal_mul, mul_pow]
  apply sum_congr rfl
  intro x _
  ring

end OrdinaryLieb.Growth
