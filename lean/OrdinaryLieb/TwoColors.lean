module
public import OrdinaryLieb.BlockParseval
public import OrdinaryLieb.Returns
public import OrdinaryLieb.CycleEstimate

/-! The two-color character statistic is an average over the subsets
that are unions of cycles. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open Equiv TauCeti Finset Young YoungDiagram
open scoped Classical
variable {n m k : ℕ}

def invariant (σ : Perm (Fin n)) (s : Finset (Fin n)) := ∀ x, σ x ∈ s ↔ x ∈ s
def fixed (Λ : n.Partition) (s : Finset (Fin n)) :=
  ∑ σ : Perm (Fin n), if invariant σ s then Complex.normSq (score (S Λ) σ) else 0

def twoColors (σ : Perm (Fin n)) :
    {s : Finset (Fin n) // invariant σ s} ≃
      (Quotient (Perm.SameCycle.setoid σ) → Prop) :=
  (Equiv.subtypeEquiv (p := invariant σ) (q := fun f : Fin n → Prop => f ∘ σ = f)
    (Fintype.finsetEquivSet.trans (⟨fun s x => x ∈ s, fun f => {x | f x}, fun _ => rfl, fun _ => rfl⟩ : Set (Fin n) ≃ (Fin n → Prop))) (fun _ => ⟨fun h => funext fun x => propext (h x),
      fun h x => iff_of_eq (congrFun h x)⟩)).trans (invariantColouringEquiv σ).symm

theorem fixed_count (σ : Perm (Fin n)) :
    (univ.filter (invariant σ)).card = 2^(σ.cycleType.card+(n-σ.supportFinset.card)) := by
  rw [← Fintype.card_subtype,Fintype.card_congr (twoColors σ),Fintype.card_fun,
    Fintype.card_prop,← Nat.card_eq_fintype_card,← Perm.card_fullCycleType,Perm.fullCycleType_def,Perm.parts_partition,
    Multiset.card_add,Multiset.card_replicate,Fintype.card_fin]

theorem average_fixed (Λ : n.Partition) :
    (2:ℝ)^n*coloredReturns (S Λ) (1/2) 2 = ∑ s : Finset (Fin n), fixed Λ s := by
  unfold coloredReturns fixed
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,fixed_count,Nat.cast_pow,Nat.cast_ofNat]
  have hh : σ.supportFinset.card ≤ n := by simpa using card_le_univ σ.supportFinset
  rw [one_div,inv_pow,pow_add,← mul_assoc,← mul_assoc,
    show (2:ℝ)^n = 2^(n-σ.supportFinset.card)*2^σ.supportFinset.card by
      rw [← pow_add,Nat.sub_add_cancel hh]]
  field_simp

def multiplicities (Λ : n.Partition) (m k : ℕ) : ℕ :=
  ∑ α : m.Partition, ∑ β : k.Partition, lr (ofPartition α) (ofPartition Λ) (ofPartition β)^2

theorem block_norm (Λ : (m+k).Partition) :
    ∑ g : Perm (Fin m) × Perm (Fin k),
      Complex.normSq (score (S Λ) (Perm.finSumPermHom m k g)) =
    m.factorial*k.factorial*(multiplicities Λ m k:ℝ)/(degree Λ:ℝ)^2 := by
  have he := restrict_squares (m := m) (k := k) Λ
  dsimp only at he
  rw [ClassFunction.characterPairing_apply,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,
    inv_mul_eq_iff_eq_mul₀ (by positivity)] at he
  simp only [ClassFunction.comap_apply,χ,ClassFunction.ofCharacter_apply,map_inv,← X_char] at he
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,conj_score]
  simp only [score,
    ← X_char,div_mul_div_comm,← sum_div,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [X_inv] at he
  simp only [X_inv]
  unfold degree multiplicities
  push_cast at he ⊢
  rw [he,← sq]

end OrdinaryLieb.Colors
