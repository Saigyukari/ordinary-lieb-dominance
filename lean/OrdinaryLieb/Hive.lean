module
public import OrdinaryLieb.Specht
public import TauCeti.Combinatorics.Hive.LittlewoodRichardson
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Dimension
public import TauCeti.RepresentationTheory.ClassicalGroups.HookContent

/-! A reflection of an integer hive replaces tensor adjunction.
For a fixed first factor, the second factor can be recovered from the
weight of a single pattern on the output diagram. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open TauCeti TauCeti.Hive YoungDiagram Finset
variable {h n m : ℕ} {α β γ : YoungDiagram}

def lr (α γ β : YoungDiagram) := Nat.card (LRTableau α γ β)
def dimension (h : ℕ) (γ : YoungDiagram) := weylDimension (weightOfShape h γ)

theorem inner_le (e : lr α γ β ≠ 0) : α ≤ γ := by
  by_contra ht
  let _ := isEmpty_lrTableau_of_not_le (μ := β) ht
  exact e (Nat.card_of_isEmpty (α := LRTableau α γ β))

theorem content_height (e : lr α γ β ≠ 0) (hg : γ.colLen 0 ≤ h) : β.colLen 0 ≤ h := by
  obtain ⟨T⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero e)).1
  by_contra! ht
  have he := rowLen_pos_iff.mpr ht
  have hc : T.val.content h = β.rowLen h := congrFun T.property.1 h
  rw [← T.val.sum_range_rowCount_eq_content h hg] at hc
  rw [sum_eq_zero (fun i hi => T.rowCount_eq_zero_of_lt (mem_range.mp hi))] at hc
  exact he.ne hc

theorem reflect (a b c : DominantWeight h) :
    hiveCount (productBoundary a b c) = hiveCount (productBoundary a.dual c b) := by
  have he : productBoundary a.dual c b =
      fun i => productBoundary b.dual a.dual c.dual (i+1) := by
    ext i j
    fin_cases i <;> simp
  rw [he,hiveCount_rotate,hiveCount_productBoundary_dual]

abbrev Patterns (h : ℕ) (γ : YoungDiagram) :=
  {P : GTPattern h // P.topRow = (weightOfShape h γ).val}

def compatible (α β : YoungDiagram) (P : GTPattern h) : Prop :=
  β.colLen 0 ≤ h ∧
  P.rowWeight = (weightOfShape h β).val-(weightOfShape h α).dual.val

theorem compatible_unique {β' : YoungDiagram} {P : GTPattern h}
    (hb : compatible α β P) (hb' : compatible α β' P) : β = β' := by
  have he : weightOfShape h β = weightOfShape h β' :=
    Subtype.ext (sub_left_injective (hb.2.symm.trans hb'.2))
  exact (shape_weightOfShape hb.1).symm.trans
    ((congrArg DominantWeight.shape he).trans (shape_weightOfShape hb'.1))

open scoped Classical in
theorem lr_le [Fintype (Patterns h γ)] (ha : α.colLen 0 ≤ h) (hg : γ.colLen 0 ≤ h) (β : YoungDiagram) :
    lr α γ β ≤ ∑ P : Patterns h γ, if compatible α β P.val then 1 else 0 := by
  by_cases e : lr α γ β = 0
  · rw [e]; exact Nat.zero_le _
  have hb := content_height e hg
  let a := weightOfShape h α
  let b := weightOfShape h β
  let c := weightOfShape h γ
  rw [lr,← hiveCount_productBoundary_eq_natCard_lrTableau ha hg hb,
    reflect,hiveCount_productBoundary_eq_card_gtPattern,← sum_filter,← card_eq_sum_ones]
  let f : {P : GTPattern h // P.topRow = c.val ∧ P.rowWeight = b.val-a.dual.val ∧
       IsGTCompletable a.dual P} →
       ↥(univ.filter (fun P : Patterns h γ => compatible α β P.val)) :=
    fun P => ⟨⟨P.val,P.property.1⟩,mem_filter.mpr
      ⟨mem_univ _,hb,P.property.2.1⟩⟩
  have ht := Nat.card_le_card_of_injective f (fun _ _ hh => Subtype.ext
    (congrArg (fun P => P.val.val) hh))
  rw [Nat.card_eq_fintype_card (α := ↥(univ.filter (fun P : Patterns h γ => compatible α β P.val))),Fintype.card_coe] at ht
  exact ht

theorem lr_sum (ha : α.colLen 0 ≤ h) (hg : γ.colLen 0 ≤ h) (m : ℕ) :
    ∑ β : m.Partition, lr α γ (ofPartition β) ≤ dimension h γ := by
  classical
  let : Fintype (Patterns h γ) := Fintype.ofFinite _
  have he := sum_le_sum (s := univ) fun (β : m.Partition) _ => lr_le ha hg (ofPartition β)
  refine he.trans ?_
  rw [sum_comm,dimension,← GTPattern.card_topRow_eq_weylDimension,
    Nat.card_eq_fintype_card (α := Patterns h γ),← card_univ,card_eq_sum_ones]
  refine sum_le_sum fun P _ => ?_
  rw [← sum_filter,← card_eq_sum_ones]
  apply card_le_one.mpr
  intro a ha' b hb'
  exact ofPartition_injective (compatible_unique (mem_filter.mp ha').2 (mem_filter.mp hb').2)

theorem lr_sq_sum (ha : α.colLen 0 ≤ h) (hg : γ.colLen 0 ≤ h) (m : ℕ) :
    ∑ β : m.Partition, lr α γ (ofPartition β)^2 ≤ dimension h γ ^ 2 := by
  have he := lr_sum ha hg m
  rw [sq (dimension ..)]
  refine le_trans ?_ (Nat.mul_le_mul he he)
  rw [sum_mul]
  exact sum_le_sum fun β hβ => by
    rw [sq]
    exact Nat.mul_le_mul_left _ (single_le_sum (f := fun β : m.Partition => lr α γ (ofPartition β)) (fun _ _ => Nat.zero_le _) hβ)

open scoped Classical in
theorem lr_sq_mask (hg : γ.colLen 0 ≤ h) (α : YoungDiagram) (m : ℕ) :
    ∑ β : m.Partition, lr α γ (ofPartition β)^2 ≤
      if α ≤ γ then dimension h γ ^ 2 else 0 := by
  split
  next ha =>
    refine lr_sq_sum ?_ hg m
    by_contra! ht
    have hh : (h,0) ∈ α := mem_iff_lt_colLen.mpr ht
    exact hg.not_gt (mem_iff_lt_colLen.mp (ha hh))
  next ha =>
    exact (sum_eq_zero fun β _ => by
      have he : lr α γ (ofPartition β) = 0 := by
        by_contra hh; exact ha (inner_le hh)
      rw [he]; norm_num).le

end OrdinaryLieb.Colors
