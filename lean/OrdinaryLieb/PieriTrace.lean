module
public import OrdinaryLieb.BlockPerm

/-! Pieri's horizontal-strip rule as a real normalized trace identity. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram TauCeti TauCeti.ClassFunction
open scoped Classical
variable {m k n : ℕ}

def Horizontal (μ : m.Partition) (ν : n.Partition) : Prop :=
  (ofPartition ν).InterlacedBy (ofPartition μ)

def filterBlock (h : m ≤ n) (μ : m.Partition) := incl h (P μ)*symmOn (unseen h)
def strip (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) := P ν*filterBlock h μ

theorem pieri_raw (μ : m.Partition) (k : ℕ) (ν : (m+k).Partition) :
    (∑ a : SG m, ∑ b : SG k, X ν (Perm.finSumPermHom m k (a,b))*X μ a) =
      (m.factorial:ℂ)*k.factorial*(if Horizontal μ ν then 1 else 0) := by
  have h := Nat.Partition.characterPairing_inductionProduct_spechtCharacter_trivial μ k ν
  rw [Colors.block_pair,characterPairing_apply,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    inv_mul_eq_iff_eq_mul₀ (by positivity),Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [comap_apply,externalProduct_apply,ofCharacter_apply,Prod.fst_inv,Prod.snd_inv]
  rw [← X_inv μ a]
  simp [X]

theorem pieri_tr (μ : m.Partition) (k : ℕ) (ν : (m+k).Partition) :
    tr ν (filterBlock (cut m k) μ) = if Horizontal μ ν then fraction μ ν else 0 := by
  have hh : ((if Horizontal μ ν then fraction μ ν else 0:ℝ):ℂ) =
      ((degree μ:ℂ)/(degree ν:ℂ))* (if Horizontal μ ν then 1 else 0) := by
    split <;> simp [fraction]
  have h1 : (degree μ:ℂ) ≠ 0 := by exact_mod_cast (degree_pos μ).ne'
  have h2 : (degree ν:ℂ) ≠ 0 := by exact_mod_cast (degree_pos ν).ne'
  apply Complex.ofReal_injective
  rw [hh]
  have he :
      (tr ν (filterBlock (cut m k) μ):ℂ) =
      (degree μ:ℂ)/(degree ν*m.factorial*k.factorial)*
        ∑ a : SG m, ∑ b : SG k, X ν (Perm.finSumPermHom m k (a,b))*X μ a := by
    simp only [filterBlock,P,after_sym,map_sum,map_smul,sum_mul,mul_sum,smul_mul_assoc,
      mul_smul_comm,incl_U,← map_mul U,block_product,smul_eq_mul,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    rw [← tr_U μ a,tr_U_score,tr_U_score,pl,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_natCast,score,score,← X_char,← X_char]
    change _ * ( ((degree μ:ℂ)^2 / ↑m.factorial * (X μ a/(degree μ))) * (X ν _ / degree ν)) = _
    field_simp
  rw [he,pieri_raw]
  field_simp

theorem pieri (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) :
    tr ν (filterBlock h μ) = if Horizontal μ ν then fraction μ ν else 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact pieri_tr _ _ _

end OrdinaryLieb.Exchange
