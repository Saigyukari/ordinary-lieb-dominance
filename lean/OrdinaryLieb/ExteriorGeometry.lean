module
public import OrdinaryLieb.RectangleRate

/-! Split a proposed addition according to whether its new box lies in
the inner square. Meet forgets exterior cells, join fills the square. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young Exchange
variable {x y u v : YoungDiagram} {h w : ℕ}

theorem inf_nonempty (hx : 0 < x.card) (hh : 0 < h) :
    0 < (x ⊓ rect h h).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < x.cells.card from hx)
  apply card_pos.mpr
  refine ⟨(0,0),?_⟩
  rw [YoungDiagram.mem_cells,mem_inf,mem_rect]
  exact ⟨x.up_left_mem (Nat.zero_le i.1) (Nat.zero_le i.2) hi,hh,hh⟩

theorem head_meet (hy : y ∈ heads x) (he : y ≤ x ⊔ v) :
    y ⊓ v ∈ heads (x ⊓ v) ∧ alpha (x ⊓ v) (y ⊓ v) = alpha x y := by
  obtain ⟨ha,hb⟩ := mem_heads.mp hy
  have hm : y ⊔ v = x ⊔ v := le_antisymm (sup_le he le_sup_right) (sup_le_sup ha le_rfl)
  have hk : y ⊓ v ∈ heads (x ⊓ v) := by
    refine mem_heads.mpr ⟨inf_le_inf ha le_rfl,?_⟩
    have hi := rank_balance x v
    have hj := rank_balance y v
    rw [hm] at hj
    omega
  obtain ⟨i,hi,hn,_,hc⟩ := head_cell hy
  have hu := (mem_sup.mp (he hi)).resolve_left hn
  exact ⟨hk,(alpha_witness hk (mem_inf.mpr ⟨hi,hu⟩) (fun h => hn (mem_inf.mp h).1)).trans hc.symm⟩

theorem head_join (hy : y ∈ heads x) (he : ¬ y ≤ x ⊔ v) :
    y ⊔ v ∈ heads (x ⊔ v) ∧ alpha (x ⊔ v) (y ⊔ v) = alpha x y ∧ y ⊓ (x ⊔ v) = x := by
  obtain ⟨ha,hb⟩ := mem_heads.mp hy
  have ht : y ⊓ (x ⊔ v) = x := by
    have hk : y ⊓ (x ⊔ v) < y := lt_of_le_of_ne inf_le_left (fun h => he (inf_eq_left.mp h))
    exact (rank_eq (le_inf ha le_sup_left) (by have := rank_lt hk; omega)).symm
  have hm : y ⊔ (x ⊔ v) = y ⊔ v := by rw [← sup_assoc,sup_eq_left.mpr ha]
  have hk : y ⊔ v ∈ heads (x ⊔ v) := by
    refine mem_heads.mpr ⟨sup_le_sup ha le_rfl,?_⟩
    have hi := rank_balance y (x ⊔ v)
    rw [ht,hm] at hi
    omega
  obtain ⟨i,hi,hn,_,hc⟩ := head_cell hy
  have hu : i ∉ x ⊔ v := fun ho => hn (ht ▸ (mem_inf.mpr ⟨hi,ho⟩ : i ∈ y ⊓ (x ⊔ v)))
  exact ⟨hk,(alpha_witness hk (mem_sup.mpr (.inl hi)) hu).trans hc.symm,ht⟩

theorem chance_join (hy : y ∈ heads x) (he : ¬ y ≤ x ⊔ v) :
    chance x y ≤ chance (x ⊔ v) (y ⊔ v) := by
  have ht := chance_mono (head_join hy he).2.2.symm
  rwa [← sup_assoc,sup_eq_left.mpr (mem_heads.mp hy).1] at ht

theorem rate_meet (hy : y ∈ heads x) (he : y ≤ x ⊔ v) :
    rate x y (x ⊔ v) ≤ rate (x ⊓ v) (y ⊓ v) v := by
  have ha := (mem_heads.mp hy).1
  have hm : y ⊔ v = x ⊔ v := le_antisymm (sup_le he le_sup_right) (sup_le_sup ha le_rfl)
  have hh : flux x y (x ⊔ v) = flux (x ⊓ v) (y ⊓ v) v := by
    rw [flux,volume_cancel,← hm,volume_cancel,flux]
  have ht : chance (x ⊓ v) (y ⊓ v) ≤ chance x y := by
    have hc : x ⊓ v = (y ⊓ v) ⊓ x := by
      rw [inf_comm _ x,← inf_assoc,inf_eq_left.mpr ha]
    have hd : (y ⊓ v) ⊔ x = y := by
      rw [sup_inf_right,sup_eq_left.mpr ha,sup_comm v x,inf_eq_left.mpr he]
    simpa only [hd] using chance_mono hc
  rw [rate,hh,rate]
  exact div_le_div_of_nonneg_left (flux_nonneg ..) (chance_pos ..) ht

theorem rate_core (hx : 0 < x.card) (hh : 0 < h) (hy : y ∈ heads x)
    (he : y ≤ x ⊔ rect h h) :
    rate x y (x ⊔ rect h h) ≤ (h:ℝ)^2 - (alpha x y)^2 := by
  obtain ⟨ha,hb⟩ := head_meet hy he
  refine (rate_meet hy he).trans_eq ?_
  rw [rate_rectangle (inf_nonempty hx hh) ha inf_le_right,hb]
  ring

theorem alpha_bounds (hy : y ∈ heads x) (hr : y ≤ rect h w) :
    -(h:ℝ) < alpha x y ∧ alpha x y < w := by
  obtain ⟨i,hi,_,_,ha⟩ := head_cell hy
  obtain ⟨hu,hv⟩ := mem_rect.mp (hr hi)
  rw [ha,cellContent_def]
  push_cast
  have hu' : (i.1:ℝ) < h := Nat.cast_lt.mpr hu
  have hv' : (i.2:ℝ) < w := Nat.cast_lt.mpr hv
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.1,Nat.cast_nonneg (α:=ℝ) i.2]

theorem outside (hy : y ∈ heads x) (ha : (h:ℝ) < alpha x y) : ¬ y ≤ x ⊔ rect h h := by
  intro he
  obtain ⟨hx,hb⟩ := head_meet hy he
  exact (not_lt_of_ge ha.le) (hb ▸ (alpha_bounds hx inf_le_right).2)

theorem head_inj {y' : YoungDiagram} (hy : y ∈ heads x) (hy' : y' ∈ heads x)
    (he : alpha x y = alpha x y') : y = y' := by
  obtain ⟨h₁,h₂⟩ := mem_heads.mp hy
  obtain ⟨h₃,h₄⟩ := mem_heads.mp hy'
  let ν := x.toPartition rfl
  let μ := y.toPartition h₂
  let τ := y'.toPartition h₄
  have hu : ofPartition ν = x := ofPartition_toPartition _
  have hv : ofPartition μ = y := ofPartition_toPartition _
  have ht : ofPartition τ = y' := ofPartition_toPartition _
  have ha : μ ∈ children ν := mem_children.mpr (by rwa [hu,hv])
  have hb : τ ∈ children ν := mem_children.mpr (by rwa [hu,ht])
  have hc : μ = τ := c_right ha hb (by rw [← alpha_eq,← alpha_eq,hu,hv,ht,he])
  exact hv.symm.trans ((congrArg ofPartition hc).trans ht)

end OrdinaryLieb.Chains
