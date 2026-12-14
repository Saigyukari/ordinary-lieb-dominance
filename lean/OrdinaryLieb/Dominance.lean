module
public import OrdinaryLieb.AllWidths

/-! Ordinary Lieb permanental dominance for positive semidefinite complex matrices.
The statements below use Mathlib's permanent, with the canonical order on real differences in ℂ. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Module Equiv Matrix
open scoped ComplexOrder

/-- The ordinary conjecture at every order, including the empty matrix. -/
theorem ordinaryDominance (n : ℕ) : OrdinaryDominance n :=
  Spectral.from_outside Spectral.outside n

/-- The partition form, with the ordinary complex Specht characters. -/
theorem specht_dominance {n : ℕ} (Λ : n.Partition)
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosSemidef) :
    value (Young.X Λ) A ≤ A.permanent :=
  (Young.target_iff n).mp (ordinaryDominance n) Λ A ha

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (Perm ι) V)
  {A : Matrix ι ι ℂ}

/-- Any nonzero finite-dimensional ordinary representation, on any finite index type. -/
theorem permanental_dominance (ha : A.PosSemidef) : immanant ρ A ≤ A.permanent :=
  of_cardinality ρ (ordinaryDominance _) A ha

/-- The normalized formula in row order, without any local immanant notation. -/
theorem lieb (ha : A.PosSemidef) :
    ∑ σ : Perm ι, (ρ.character σ / ρ.character 1) * ∏ i, A i (σ i) ≤ A.permanent := by
  apply le_trans (le_of_eq _) (permanental_dominance ρ ha)
  refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
  intro σ
  change _ = score ρ σ⁻¹ * word A σ⁻¹
  rw [score_inv,score,Representation.char_one]
  congr 1
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  simp

/-- The equivalent unnormalized formula for ordinary characters. -/
theorem lieb_character (ha : A.PosSemidef) :
    ∑ σ : Perm ι, ρ.character σ * ∏ i, A i (σ i) ≤ ρ.character 1 * A.permanent := by
  have h := (charGap_iff ρ A).mpr (permanental_dominance ρ ha)
  rw [charGap,sub_nonneg] at h
  apply le_trans (le_of_eq _) h
  refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
  intro σ
  change _ = ρ.character σ⁻¹ * word A σ⁻¹
  have he : ρ.character σ⁻¹ = ρ.character σ := by
    obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr σ.cycleType_inv)
    exact (ρ.char_conj σ⁻¹ u).symm.trans (congrArg ρ.character hu)
  rw [he]
  congr 1
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  simp


omit [FiniteDimensional ℂ V] [Nontrivial V] in
/-- The ordinary irreducible-character statement with both sides in row order.
Nontriviality and finite dimensionality follow from irreducibility. -/
theorem lieb_irreducible [ρ.IsIrreducible] (ha : A.PosSemidef) :
    (∑ σ : Perm ι, ρ.character σ * ∏ i, A i (σ i)) / ρ.character 1 ≤
      ∑ σ : Perm ι, ∏ i, A i (σ i) := by
  let _ : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  let _ : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Perm ι)) ρ.asModule
  let _ : Nontrivial V := ρ.asModuleEquiv.toEquiv.symm.nontrivial
  rw [sum_div]
  refine le_trans ?_ (le_trans (lieb ρ ha) (le_of_eq ?_))
  · exact le_of_eq (sum_congr rfl fun σ _ => (div_mul_eq_mul_div ..).symm)
  refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
  intro σ
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  simp

end OrdinaryLieb
