module
public import OrdinaryLieb.Hive
public import TauCeti.RepresentationTheory.Symmetric.Stable.InductionProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LittlewoodRichardson
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-! Relating the combinatorial multiplicity to the ordinary complex
Specht character on a pair of blocks, via Frobenius reciprocity. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open TauCeti TauCeti.ClassFunction YoungDiagram Young Finset Equiv
variable {m k n : ℕ}

abbrev χ (α : n.Partition) := ofCharacter (S α)

theorem LR_product (α β : YoungDiagram) (ha : α.card = m) (hb : β.card = k) :
    stableSymmetricMul ℂ m k (stableSchur ℂ (α.toPartition ha)) (stableSchur ℂ (β.toPartition hb)) =
    ∑ Λ : (m+k).Partition, lr α (ofPartition Λ) β • stableSchur ℂ Λ := by
  subst m k
  apply DirectSum.of_injective (β := fun n => ↥(stableSymmetricSubmodule ℂ n)) (α.card+β.card)
  rw [toPartition_eq_shapePartition,toPartition_eq_shapePartition,map_sum]
  simp only [map_nsmul]
  have he := SymmetricFunction.of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau
    (R := ℂ) α β
  rw [DirectSum.of_mul_of,gMul_mul_stableSymmetricSubmodule] at he
  exact he

theorem LR_pair (α : m.Partition) (β : k.Partition) (Λ : (m+k).Partition) :
    characterPairing (χ Λ) (inductionProduct (χ α) (χ β)) =
      (lr (ofPartition α) (ofPartition Λ) (ofPartition β):ℂ) := by
  have he := LR_product (ofPartition α) (ofPartition β) (card_ofPartition α) (card_ofPartition β)
  rw [toPartition_ofPartition,toPartition_ofPartition] at he
  unfold χ S
  rw [← stableSchurBasis_repr_stableFrobeniusCharacteristic,
    stableFrobeniusCharacteristic_inductionProduct,
    stableFrobeniusCharacteristic_spechtCharacter,
    stableFrobeniusCharacteristic_spechtCharacter,he]
  simp only [map_sum,map_nsmul,← stableSchurBasis_apply,Module.Basis.repr_self]
  simp [Finset.sum_apply',Finsupp.single_apply]

theorem pairing_range {G K : Type} [Group G] [Group K] [Fintype G] [Fintype K]
    {H : Subgroup K} (e : G ≃* H) (i : G →* K) (hi : ∀ g : G, (e g : K) = i g)
    (f : ClassFunction ℂ G) (F : ClassFunction ℂ K) :
    characterPairing F (H.indClassFunction (comap e.symm.toMonoidHom f)) =
      characterPairing (comap i F) f := by
  classical
  have hu : IsUnit (Nat.card K : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.card_pos.ne')
  rw [characterPairing_symm,characterPairing_ind hu,characterPairing_symm,
    characterPairing_apply,characterPairing_apply,← Nat.card_congr e.toEquiv,
    ← Equiv.sum_comp e.toEquiv]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  simp only [comap_apply,MulEquiv.toEquiv_eq_coe,MulEquiv.coe_toEquiv,Subgroup.coe_subtype,
    map_inv,hi]
  change _ * f.val (e.symm (e g))⁻¹ = _
  rw [e.symm_apply_apply]

theorem block_pair (f : ClassFunction ℂ (Perm (Fin m))) (g : ClassFunction ℂ (Perm (Fin k)))
    (F : ClassFunction ℂ (Perm (Fin (m+k)))) :
    characterPairing F (inductionProduct f g) =
    characterPairing (comap (Perm.finSumPermHom m k) F) (externalProduct f g) := by
  rw [inductionProduct_def]
  exact pairing_range (Perm.finSumPermEquivRange m k) (Perm.finSumPermHom m k)
    (fun p => (Perm.coe_finSumPermEquivRange p).trans (Perm.finSumPermHom_apply p).symm) (externalProduct f g) F

theorem LR_restrict (α : m.Partition) (β : k.Partition) (Λ : (m+k).Partition) :
    characterPairing (comap (Perm.finSumPermHom m k) (χ Λ)) (externalProduct (χ α) (χ β)) =
      (lr (ofPartition α) (ofPartition Λ) (ofPartition β):ℂ) := by
  rw [← block_pair,LR_pair]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem expand (f : ClassFunction ℂ (Perm (Fin n))) :
    ∑ α : n.Partition, characterPairing f (χ α) • χ α = f := by
  apply (stableFrobeniusCharacteristic n).injective
  rw [map_sum]
  have he := (stableSchurBasis ℂ n).sum_repr (stableFrobeniusCharacteristic n f)
  simp only [stableSchurBasis_repr_stableFrobeniusCharacteristic,stableSchurBasis_apply] at he
  refine Eq.trans (sum_congr rfl (fun α _ => ?_)) he
  rw [map_smul,characterPairing_symm]
  exact congrArg (_ • ·) (stableFrobeniusCharacteristic_spechtCharacter α)

end OrdinaryLieb.Colors
