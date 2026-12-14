module
public import OrdinaryLieb.RandomGrowth

/-! The evaluation vector, its Plancherel normalization, and the
diagonal identity. The delta-function assertion is for actual complex
irreducible representations, including inequivalent realizations. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Growth
open Finset Equiv Matrix ComplexConjugate Module

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (Perm ι) V) (π : Representation ℂ (Perm ι) W)

def plancherel (_ : Representation ℂ (Perm ι) V) : ℝ := (finrank ℂ V : ℝ)^2 / Nat.card (Perm ι)
def point : Coeff := fun μ => mass (Fintype.card ι) μ * (modeScore ρ μ).re
def indicatorRep : Coeff := fun μ => plancherel ρ * point ρ μ
def gramCoeff (A : Matrix ι ι ℂ) : Coeff := fun μ => (modeWord A μ).re

/-- The reciprocal-mass metric represents evaluation. -/
theorem metric_point (f : Coeff) :
    metric (Fintype.card ι) f (point ρ) = evalRep ρ f := by
  rw [metric, level_card, evalRep]
  apply sum_congr rfl
  intro μ hμ
  unfold point
  have := (mass_pos hμ).ne'
  field_simp

theorem eval_indicator :
    evalRep π (indicatorRep ρ) = plancherel ρ *
      ∑ σ : Perm ι, (score ρ σ).re * (score π σ).re := by
  have he := sum_mode_count (ι := ι)
    (fun μ => (modeScore ρ μ).re * (modeScore π μ).re)
  simp only [modeScore_cycle] at he
  rw [he, evalRep, mul_sum]
  apply sum_congr rfl
  intro μ _
  simp only [indicatorRep, point, mul_assoc]

theorem Q_point (u : ℝ) :
    evalRep π (Q u (point ρ)) =
      ∑ σ : Perm ι, u^σ.supportFinset.card * ((score ρ σ).re * (score π σ).re) := by
  have he := sum_mode_count (ι := ι)
    (fun μ => u^μ.sum * ((modeScore ρ μ).re * (modeScore π μ).re))
  simp only [modeScore_cycle, Perm.sum_cycleType] at he
  rw [he, evalRep]
  apply sum_congr rfl
  intro μ _
  simp only [Q, point]
  ring

theorem gram_Q (A : Matrix ι ι ℂ) (u : ℝ) :
    Q u (gramCoeff A) = gramCoeff (dilute u A) := by
  funext μ
  rw [Q, gramCoeff, gramCoeff, modeWord, modeWord, Complex.re_sum, Complex.re_sum, mul_sum]
  apply sum_congr rfl
  intro σ hσ
  rw [word_dilute, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    ← (mem_filter.mp hσ).2, Perm.sum_cycleType]

variable [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]

omit [DecidableEq ι] [ρ.IsIrreducible] in
theorem plancherel_pos : 0 < plancherel ρ := by
  have hd := finrank_pos (R := ℂ) (M := V)
  have hg : 0 < Nat.card (Perm ι) := Nat.card_pos
  unfold plancherel
  positivity

theorem eval_gram (A : Matrix ι ι ℂ) : evalRep ρ (gramCoeff A) = (immanant ρ A).re := by
  rw [evalRep, immanant_modes, Complex.re_sum]
  apply sum_congr rfl
  intro μ hμ
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hμ
  simp only [gramCoeff, modeScore_cycle, Complex.mul_re, score_im, zero_mul, sub_zero, mul_comm]

theorem eval_Q_gram (A : Matrix ι ι ℂ) (u : ℝ) :
    evalRep ρ (Q u (gramCoeff A)) = (immanant ρ (dilute u A)).re := by
  rw [gram_Q, eval_gram]

theorem Q_diagonal (u : ℝ) :
    evalRep ρ (Q u (indicatorRep ρ)) = plancherel ρ * returns ρ u := by
  have h : evalRep ρ (Q u (indicatorRep ρ)) = plancherel ρ * evalRep ρ (Q u (point ρ)) := by
    simp only [evalRep, Q, indicatorRep, mul_sum]
    apply sum_congr rfl
    intro μ _
    ring
  rw [h, Q_point, returns]
  simp only [Complex.normSq_apply, score_im, zero_mul, add_zero]

theorem returns_full : returns ρ 1 = (plancherel ρ)⁻¹ := by
  have hn : (Nat.card (Perm ι) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let _ : Invertible (Nat.card (Perm ι) : ℂ) := invertibleOfNonzero hn
  have e := Representation.char_orthonormal ρ ρ
  rw [ite_eq_left (show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl ρ⟩)] at e
  have hd : (finrank ℂ V : ℂ) ≠ 0 := deg_ne_zero
  apply Complex.ofReal_injective
  simp only [returns, one_pow, one_mul, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    conj_score, plancherel, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  have he : ∑ g, ρ.character g * ρ.character g⁻¹ = (Nat.card (Perm ι) : ℂ) := by
    simpa using (inv_mul_eq_iff_eq_mul₀ hn).mp e
  simp_rw [score, div_mul_div_comm, ← sum_div, mul_comm (ρ.character _⁻¹), he]
  field_simp

theorem indicator_self : evalRep ρ (indicatorRep ρ) = 1 := by
  have h := Q_diagonal ρ 1
  have he (f : Coeff) : Q 1 f = f := by funext μ; simp [Q]
  rwa [he, returns_full, mul_inv_cancel₀ (plancherel_pos ρ).ne'] at h

variable [FiniteDimensional ℂ W] [Nontrivial W] [π.IsIrreducible]

theorem indicator_other (hne : ¬Nonempty (π.Equiv ρ)) :
    evalRep π (indicatorRep ρ) = 0 := by
  have hn : (Nat.card (Perm ι) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let _ : Invertible (Nat.card (Perm ι) : ℂ) := invertibleOfNonzero hn
  have e := Representation.char_orthonormal ρ π
  rw [ite_eq_right hne] at e
  have hz := (mul_eq_zero.mp e).resolve_left (inv_ne_zero hn)
  rw [eval_indicator]
  suffices ∑ σ : Perm ι, (score ρ σ).re * (score π σ).re = 0 by rw [this, mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_zero]
  calc
    _ = ∑ g, score ρ g * score π g⁻¹ := by
      apply sum_congr rfl
      intro σ _
      rw [Complex.ofReal_mul, score_real, score_real, score_inv]
    _ = 0 := by
      simp only [score, div_mul_div_comm, ← sum_div, hz, zero_div]

open scoped Classical in
theorem indicator_eval :
    evalRep π (indicatorRep ρ) = if Nonempty (π.Equiv ρ) then 1 else 0 := by
  split
  · next h =>
      obtain ⟨e⟩ := h
      have he : score π = score ρ := by
        funext g
        rw [score, score, Representation.char_iso e, e.toLinearEquiv.finrank_eq]
      have hc : modeScore π = modeScore ρ := by
        funext μ
        simp only [modeScore, he]
      rw [evalRep, hc]
      exact indicator_self ρ
  · exact indicator_other ρ π ‹_›

end OrdinaryLieb.Growth
