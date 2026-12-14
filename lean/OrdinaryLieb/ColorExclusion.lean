module
public import OrdinaryLieb.Alternation

/-! Matching twice in one alternating color class gives zero, pointwise
for every probe direction. The number of surviving color choices is then exact. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open Function
variable {b q j : ℕ} {c : Coloring n b} {y : Ket n D}
omit [Fintype D] [DecidableEq D] in
theorem double_update {i j : Fin n} (h : i ≠ j) (w : Words n D) (a b : D) :
    update (update w i a) j b ∘ swap i j = update (update w i b) j a := by
  funext t
  by_cases hi : t=i
  · subst t;simp [h]
  by_cases hj : t=j
  · subst t;simp [h]
  rw [Function.comp_apply,swap_apply_of_ne_of_ne hi hj,update_of_ne hj,update_of_ne hi,
    update_of_ne hj,update_of_ne hi]

theorem double_op (u v : D → ℂ) {i j : Fin n} (h : i ≠ j) (y : Ket n D) :
    (op u v i * op u v j) *ᵥ run (U (swap i j)) y = (op u v i * op u v j) *ᵥ y := by
  funext w
  simp only [← mulVec_mulVec,op_at,run_U,double_update h,update_of_ne h.symm,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem repeated (ha : Alternates c y) {s : Finset (Fin n)} (hn : ¬ Set.InjOn c s)
    (u v : D → ℂ) : mask u v s *ᵥ y = 0 := by
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨i,hi,j,hj,he,h⟩ := hn
  have hz : (op u v i * op u v j) *ᵥ y = 0 := by
    have h' := double_op u v h y
    rw [ha.swap h he,mulVec_neg] at h'
    exact neg_eq_self.mp h'
  have hm (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
      mask u v s = mask u v (s.erase i) * op u v i := (noncommProd_erase_mul _ hi _ _).symm
  rw [hm s j hj,hm _ i (mem_erase.mpr ⟨h,hi⟩),mul_assoc,← mulVec_mulVec,hz,mulVec_zero]

theorem hit_repeated (ha : Alternates c y) {s : Finset (Fin n)}
    (hn : ¬ Set.InjOn c s) (V : Fin b → D → ℂ) : hit y V s = 0 := by
  simp only [hit,probe,repeated ha hn,ip_zero,mul_zero,sum_const_zero,Complex.zero_re]

def selected (c : Coloring n b) (S : Finset (Fin b)) := univ.filter (fun i => c i ∈ S)

theorem mem_selected (c : Coloring n b) (S : Finset (Fin b)) (i : Fin n) :
    i ∈ selected c S ↔ c i ∈ S := by simp [selected]

theorem selected_sub (s : Finset (Fin n)) (c : Coloring n b) (S : Finset (Fin b)) :
    s ⊆ selected c S ↔ s.image c ⊆ S := by
  rw [image_subset_iff]
  simp only [subset_iff,mem_selected]


theorem sup_count {s : Finset (Fin b)} (hs : s.card = j) (hj : j≤q) :
    ((picks b q).filter (fun t => s ⊆ t)).card = (b-j).choose (q-j) := by
  have hd t (ht : t ∈ powersetCard (q-j) (univ\s)) : Disjoint s t :=
    disjoint_sdiff.mono_right (mem_powersetCard.mp ht).1
  calc
    _ = (powersetCard (q-j) (univ\s)).card := by
      refine card_bij' (fun t _ => t\s) (fun t _ => s ∪ t) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨hu,hi⟩ := mem_filter.mp ht
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
          by rw [card_sdiff_of_subset hi,hs,(mem_powersetCard.mp hu).2]⟩
      · intro t ht
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_union_of_disjoint (hd t ht),hs,(mem_powersetCard.mp ht).2];omega⟩,
          subset_union_left⟩
      · exact fun _ ht => union_sdiff_of_subset (mem_filter.mp ht).2
      exact fun _ ht => union_sdiff_cancel_left (hd _ ht)
    _ = _ := by rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),hs,card_univ,Fintype.card_fin]

theorem BOn_as_filter (y : Ket n D) (V : Fin b → D → ℂ) (c : Coloring n b)
    (S : Finset (Fin b)) (j : ℕ) :
    BOn y V (selected c S) j = ∑ s ∈ picks n j, if s.image c ⊆ S then hit y V s else 0 := by
  rw [← sum_filter,BOn]
  congr 1
  ext s
  simp only [mem_powersetCard,mem_filter,picks,subset_univ,true_and,selected_sub,and_comm]

theorem colors_sum (ha : Alternates c y) (V : Fin b → D → ℂ) (hj : j≤q) :
    ∑ S ∈ picks b q, BOn y V (selected c S) j = ((b-j).choose (q-j):ℝ) * B y V j := by
  simp only [BOn_as_filter]
  rw [sum_comm,B,BOn,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  by_cases h : Set.InjOn c s
  · rw [← sum_filter,sum_const,sup_count ((card_image_of_injOn h).trans
      (mem_powersetCard.mp hs).2) hj,nsmul_eq_mul]
  simp only [hit_repeated ha h,ite_self,sum_const_zero,mul_zero]

end OrdinaryLieb.Slots
