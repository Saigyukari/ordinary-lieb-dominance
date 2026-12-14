module
public import OrdinaryLieb.Volume
public import OrdinaryLieb.Paths
public import TauCeti.Combinatorics.Young.Rect.Basic

/-! Positive path counts for every inclusion. Interval cancellation on
the distributive lattice permits the removal of a common skew boundary. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young
open scoped Classical
variable {x y u v : YoungDiagram} {m n : ℕ}

theorem excess_corner (h : x < y) :
    ∃ c, y.IsCorner c ∧ x ≤ y.erase c := by
  have hs : (y.cells \ x.cells).Nonempty := sdiff_nonempty.mpr h.not_ge
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ (fun c : ℕ × ℕ => c.1+c.2) hs
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  have hc : y.IsCorner i := by
    rw [isCorner_def]
    refine ⟨ha,fun he => ?_,fun he => ?_⟩
    · have hn : (i.1,i.2+1) ∉ x.cells := fun hm =>
        hb (x.up_left_mem le_rfl (Nat.le_succ _) hm)
      have := hmax _ (mem_sdiff.mpr ⟨he,hn⟩)
      dsimp at this
      omega
    · have hn : (i.1+1,i.2) ∉ x.cells := fun hm =>
        hb (x.up_left_mem (Nat.le_succ _) le_rfl hm)
      have := hmax _ (mem_sdiff.mpr ⟨he,hn⟩)
      dsimp at this
      omega
  refine ⟨i,hc,?_⟩
  change x.cells ⊆ (y.erase i).cells
  rw [hc.cells_erase]
  exact fun j hj => mem_erase.mpr ⟨by rintro rfl; exact hb hj,h.le hj⟩

theorem paths_pos {ν : m.Partition} {Λ : n.Partition}
    (h : ofPartition ν ≤ ofPartition Λ) : 0 < paths ν Λ := by
  have he := rank_le h
  simp only [card_ofPartition] at he
  induction he with
  | refl =>
    have ht := rank_eq h (by simp)
    rw [ofPartition_injective ht,paths_self,ite_eq_left rfl]
    norm_num
  | @step k hk ih =>
    have ht : ofPartition ν < ofPartition Λ :=
      lt_of_le_of_ne h fun hh => by
        have := congrArg YoungDiagram.card hh
        simp only [card_ofPartition] at this
        exact (Nat.lt_succ_of_le hk).ne this
    obtain ⟨c,hc,hl⟩ := excess_corner ht
    let τ := ((ofPartition Λ).erase c).toPartition (hc.card_erase_eq (card_ofPartition Λ))
    have hf : ofPartition τ = _ := ofPartition_toPartition _
    rw [paths_step _ _ hk]
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨τ,mem_parents.mpr (by rw [hf]; exact erase_le _ _),ih (by rwa [hf])⟩

theorem volume_pos (h : x ≤ y) : 0 < volume x y := by
  have ht := volume_eq (x.toPartition rfl) (y.toPartition rfl) (rank_le h)
  simp only [ofPartition_toPartition] at ht
  rw [ht]
  exact div_pos (Nat.cast_pos.mpr (paths_pos (by simpa only [ofPartition_toPartition] using h)))
    (by positivity)

theorem volume_zero (h : ¬ x ≤ y) : volume x y = 0 := by
  unfold volume
  cases y.card-x.card with
  | zero => rw [strict,ite_eq_right (fun e => h e.le),zero_div]
  | succ k =>
    rw [strict,Ico_eq_empty (fun he => h he.le),sum_empty,zero_div]

theorem volume_nonneg (x y : YoungDiagram) : 0 ≤ volume x y := by
  by_cases he : x ≤ y
  · exact (volume_pos he).le
  exact (volume_zero he).ge

@[simp] theorem volume_self (x : YoungDiagram) : volume x x = 1 := by simp [volume,strict]

theorem strict_cancel (k : ℕ) (x y : YoungDiagram) :
    strict k x (x ⊔ y) = strict k (x ⊓ y) y := by
  induction k generalizing x y with
  | zero => simp only [strict,left_eq_sup,inf_eq_right]
  | succ k ih =>
    rw [strict,strict]
    apply sum_nbij' (fun z => z ⊓ y) (fun z => x ⊔ z)
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_Ico.mp hz
      refine mem_Ico.mpr ⟨inf_le_inf ha le_rfl,lt_of_le_of_ne inf_le_right ?_⟩
      intro he
      exact hb.not_ge (sup_le ha (inf_eq_right.mp he))
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_Ico.mp hz
      refine mem_Ico.mpr ⟨le_sup_left,lt_of_le_of_ne (sup_le_sup le_rfl hb.le) ?_⟩
      intro he
      have hc : y ≤ x ⊔ z := by rw [he]; exact le_sup_right
      have hd : y ≤ (x ⊔ z) ⊓ y := le_inf hc le_rfl
      rw [inf_sup_right,inf_eq_left.mpr hb.le,sup_eq_right.mpr ha] at hd
      exact hb.not_ge hd
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_Ico.mp hz
      rw [sup_inf_left,sup_eq_right.mpr ha,inf_eq_left.mpr hb.le]
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_Ico.mp hz
      rw [inf_sup_right,inf_eq_left.mpr hb.le,sup_eq_right.mpr ha]
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_Ico.mp hz
      have ht := ih x (z ⊓ y)
      rw [sup_inf_left,sup_eq_right.mpr ha,inf_eq_left.mpr hb.le,← inf_assoc,
        inf_eq_left.mpr ha] at ht
      exact ht

theorem volume_cancel (x y : YoungDiagram) :
    volume x (x ⊔ y) = volume (x ⊓ y) y := by
  have he : (x ⊔ y).card-x.card = y.card-(x ⊓ y).card := by
    have := rank_balance x y
    omega
  rw [volume,volume,he,strict_cancel]

end OrdinaryLieb.Chains
