module
public import OrdinaryLieb.LRCharacters

/-! Parseval on two consecutive blocks. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open TauCeti TauCeti.ClassFunction YoungDiagram Young Finset Equiv
variable {m k : ℕ} {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

def firstBlock (f : ClassFunction ℂ (G × H)) (b : H) : ClassFunction ℂ G :=
  ⟨fun a => f.val (a,b),ClassFunction.mem_iff.mpr fun g h => by
    simpa using ClassFunction.apply_conj f (h,1) (g,b)⟩

def secondBlock (f : ClassFunction ℂ (G × H)) (g : ClassFunction ℂ G) : ClassFunction ℂ H :=
  ⟨fun b => characterPairing (firstBlock f b) g,ClassFunction.mem_iff.mpr fun b a => by
    have he : firstBlock f (a*b*a⁻¹) = firstBlock f b := by
      apply Subtype.ext
      funext i
      change f.val (i,a*b*a⁻¹) = f.val (i,b)
      simpa using ClassFunction.apply_conj f (1,a) (i,b)
    rw [he]⟩

theorem pair_block (f : ClassFunction ℂ (G × H)) (g : ClassFunction ℂ G)
    (h : ClassFunction ℂ H) :
    characterPairing f (externalProduct g h) = characterPairing (secondBlock f g) h := by
  rw [characterPairing_apply,characterPairing_apply,Fintype.sum_prod_type,Nat.card_prod,
    Nat.cast_mul,mul_inv,sum_comm]
  simp only [secondBlock,firstBlock,characterPairing_apply,externalProduct_apply,
    Prod.fst_inv,Prod.snd_inv]
  rw [mul_comm (Nat.cast (Nat.card G) : ℂ)⁻¹,mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by
    rw [mul_assoc _ (∑ _ : G, _),sum_mul]
    simp only [mul_assoc]

theorem expand_at (f : ClassFunction ℂ (Perm (Fin m))) (g : Perm (Fin m)) :
    ∑ α : m.Partition, characterPairing f (χ α)*(χ α).val g = f.val g := by
  have he := congrArg (fun F : ClassFunction ℂ (Perm (Fin m)) => F.val g) (expand f)
  simpa only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
    smul_eq_mul] using he

theorem block_expand (f : ClassFunction ℂ (Perm (Fin m) × Perm (Fin k))) :
    ∑ α : m.Partition, ∑ β : k.Partition,
      characterPairing f (externalProduct (χ α) (χ β)) • externalProduct (χ α) (χ β) = f := by
  apply Subtype.ext
  funext ⟨a,b⟩
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,
    externalProduct_apply,pair_block]
  refine Eq.trans (sum_congr rfl (fun α _ => ?_)) (expand_at (firstBlock f b) a)
  change _ = (secondBlock f (χ α)).val b * _
  rw [← expand_at (secondBlock f (χ α)) b,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem block_squares (f : ClassFunction ℂ (Perm (Fin m) × Perm (Fin k))) :
    characterPairing f f = ∑ α : m.Partition, ∑ β : k.Partition,
      characterPairing f (externalProduct (χ α) (χ β)) ^ 2 := by
  conv_lhs => rhs; rw [← block_expand f]
  simp only [map_sum,map_smul,smul_eq_mul,sq]

theorem restrict_squares (Λ : (m+k).Partition) :
    let f := comap (Perm.finSumPermHom m k) (χ Λ)
    characterPairing f f = ∑ α : m.Partition, ∑ β : k.Partition,
      (lr (ofPartition α) (ofPartition Λ) (ofPartition β):ℂ)^2 := by
  simp only [block_squares,LR_restrict]

end OrdinaryLieb.Colors
