module
public import OrdinaryLieb.Plancherel

/-! The probabilistic content of the diagonal identity. The overlap on
a retained subset is exactly a dimension of an intertwiner space. This
does not assume a construction or classification of Specht modules. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Growth
open Finset Equiv Matrix ComplexConjugate Module

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (Perm ι) V) (π : Representation ℂ (Perm ι) W)

theorem sum_restricted {R : Type*} [AddCommMonoid R] (s : Finset ι) (f : Perm ι → R) :
    (∑ σ : Perm ι, if σ.supportFinset ⊆ s then f σ else 0) =
      ∑ τ : Perm s, f (Perm.ofSubtype τ) := by
  rw [← sum_filter]
  symm
  have hs (g : Perm ι) : g ∈ (Perm.ofSubtype : Perm s →* Perm ι).range ↔
      g.supportFinset ⊆ s := Perm.mem_range_ofSubtype_iff
  refine sum_bij (fun τ _ => Perm.ofSubtype τ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ _
    exact mem_filter.mpr ⟨mem_univ _,(hs _).mp ⟨τ,rfl⟩⟩
  · exact fun _ _ _ _ h => Perm.ofSubtype_injective h
  · intro σ hσ
    obtain ⟨τ,hτ⟩ := (hs _).mpr (mem_filter.mp hσ).2
    exact ⟨τ,mem_univ _,hτ⟩

def onSubset (s : Finset ι) : Representation ℂ (Perm s) V := MonoidHom.comp ρ Perm.ofSubtype

/-- The multiplicity pairing of two restricted representations. -/
def homDimension (s : Finset ι) : ℕ :=
  finrank ℂ ((onSubset ρ s).IntertwiningMap (onSubset π s))

def crossReturn (s : Finset ι) : ℝ :=
  (s.card.factorial : ℝ) * homDimension ρ π s / (finrank ℂ V * (finrank ℂ W : ℝ))

omit [Fintype ι] in
theorem crossReturn_nonneg (s : Finset ι) : 0 ≤ crossReturn ρ π s := by
  unfold crossReturn
  positivity

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem crossReturn_complex (s : Finset ι) :
    (∑ τ : Perm s, score ρ (Perm.ofSubtype τ) * score π (Perm.ofSubtype τ)) =
      (crossReturn ρ π s : ℂ) := by
  have hn : (Nat.card (Perm s) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let _ : Invertible (Nat.card (Perm s) : ℂ) := invertibleOfNonzero hn
  have e := (inv_mul_eq_iff_eq_mul₀ hn).mp
    (Representation.card_inv_mul_sum_char_mul_char_eq_finrank (onSubset ρ s) (onSubset π s))
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe] at e
  calc
    _ = ∑ τ : Perm s, score (onSubset π s) τ * score (onSubset ρ s) τ⁻¹ := by
      apply sum_congr rfl
      intro τ _
      rw [score_inv, mul_comm]
      rfl
    _ = _ := by
      simp only [score, div_mul_div_comm, ← sum_div, e, crossReturn, homDimension,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
        mul_comm (finrank ℂ W : ℂ)]

variable [Nontrivial V] [ρ.IsIrreducible] [Nontrivial W] [π.IsIrreducible]

theorem crossReturn_formula (s : Finset ι) :
    (∑ σ : Perm ι, if σ.supportFinset ⊆ s then (score ρ σ).re * (score π σ).re else 0) =
      crossReturn ρ π s := by
  rw [sum_restricted s (fun σ => (score ρ σ).re * (score π σ).re)]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, score_real]
  exact crossReturn_complex ρ π s

theorem Q_cross (u : ℝ) :
    evalRep π (Q u (indicatorRep ρ)) =
      plancherel ρ * ∑ s ∈ (univ : Finset ι).powerset, maskWeight u s * crossReturn ρ π s := by
  have h : evalRep π (Q u (indicatorRep ρ)) = plancherel ρ * evalRep π (Q u (point ρ)) := by
    simp only [evalRep, Q, indicatorRep, mul_sum]
    apply sum_congr rfl
    intro μ _
    ring
  rw [h, Q_point, mask_average u (fun σ => (score ρ σ).re * (score π σ).re)]
  simp only [crossReturn_formula]

theorem Q_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ evalRep π (Q u (indicatorRep ρ)) := by
  rw [Q_cross]
  apply mul_nonneg (plancherel_pos ρ).le
  apply sum_nonneg
  intro s _
  exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg (sub_nonneg.mpr hu') _))
    (crossReturn_nonneg ρ π s)

theorem return_hom_formula (u : ℝ) :
    returns ρ u = ∑ s ∈ (univ : Finset ι).powerset, maskWeight u s *
      ((s.card.factorial : ℝ) * homDimension ρ ρ s / (finrank ℂ V : ℝ)^2) := by
  apply mul_left_cancel₀ (plancherel_pos ρ).ne'
  rw [← Q_diagonal, Q_cross]
  simp only [crossReturn, sq]

end OrdinaryLieb.Growth
