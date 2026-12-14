module
public import OrdinaryLieb.WalkOrbit
public import Mathlib.Data.Fintype.CardEmbedding

/-! List the extra moves for a cycle type. The ordered roots
and first partners use exactly 2a falling-factorial choices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv Function
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    {μ : Multiset ℕ}

def kind (L : List C) : Multiset ℕ :=
  ∑ c, ({2+L.count c} : Multiset ℕ)

theorem schedule (h : ∀ j ∈ μ, 2 ≤ j) :
    ∃ k : ℕ, ∃ L : List (Fin k), μ.card = k ∧ μ.sum = 2*k+L.length ∧ kind L = μ := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨0,[],by simp [kind]⟩
  | @cons j μ ih =>
    have hj : 2 ≤ j := h j (by simp)
    obtain ⟨k,L,hk,hs,he⟩ := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    refine ⟨k+1,List.replicate (j-2) (0:Fin (k+1)) ++ L.map Fin.succ,?_,?_,?_⟩
    · simp [hk]
    · rw [Multiset.sum_cons,List.length_append,List.length_replicate,List.length_map]
      omega
    · have hz : List.count (0:Fin (k+1)) (L.map Fin.succ) = 0 :=
        List.count_eq_zero_of_not_mem (by simp)
      rw [kind,Fin.sum_univ_succ,List.count_append,List.count_replicate_self,hz,
        Nat.add_zero,Nat.add_sub_of_le hj,← Multiset.singleton_add]
      congr 1
      unfold kind at he
      refine Eq.trans (sum_congr rfl ?_) he
      intro i _
      rw [List.count_append,List.count_replicate,L.count_map_of_injective _ (Fin.succ_injective _)]
      simp [(Fin.succ_ne_zero i).symm]

omit [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι] in
theorem pair_iff {r g : C → ι} : Pair r g ↔ Injective (Sum.elim r g) := by
  constructor
  · rintro h (i|i) (j|j) he
    · exact congrArg Sum.inl (h.left he)
    · exact (h.apart _ _ he).elim
    · exact (h.apart _ _ he.symm).elim
    · exact congrArg Sum.inr (h.right he)
  · intro h
    exact ⟨fun i j he => Sum.inl.inj (h (a₁ := Sum.inl i) (a₂ := Sum.inl j) he),
      fun i j he => Sum.inr.inj (h (a₁ := Sum.inr i) (a₂ := Sum.inr j) he),
      fun i j he => Sum.inl_ne_inr (h (a₁ := Sum.inl i) (a₂ := Sum.inr j) he)⟩

omit [DecidableEq ι] in
theorem count_pairs (C ι : Type) [Fintype C] [Fintype ι] [DecidableEq C] :
    ((univ : Finset ((C → ι) × (C → ι))).filter (fun p => Pair p.1 p.2)).card =
      (Fintype.card ι).descFactorial (2*Fintype.card C) := by
  let e : {p : (C → ι) × (C → ι) // Pair p.1 p.2} ≃ ((C ⊕ C) ↪ ι) :=
    { toFun := fun p => ⟨Sum.elim p.val.1 p.val.2,pair_iff.mp p.property⟩
      invFun := fun f => ⟨(fun i => f (.inl i),fun i => f (.inr i)),pair_iff.mpr (by
        convert f.injective using 1; funext x; cases x <;> rfl)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext x; cases x <;> rfl }
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_embedding_eq,Fintype.card_sum,two_mul]

theorem sum_pairs (C ι : Type) [Fintype C] [Fintype ι] [DecidableEq C] (x : ℂ) :
    (∑ r : C → ι, ∑ g : C → ι, if Pair r g then x else 0) =
      ((Fintype.card ι).descFactorial (2*Fintype.card C):ℂ)*x := by
  rw [← Fintype.sum_prod_type' (fun r g : C → ι => if Pair r g then x else 0),
    ← sum_filter,sum_const,count_pairs,nsmul_eq_mul]

end OrdinaryLieb.Walk
