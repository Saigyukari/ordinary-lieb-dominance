module
public import OrdinaryLieb.ExteriorGeometry

/-! The exterior second moment can be paid for inside a single
Plancherel law, by using the bottom removable content. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young Exchange
variable {x y : YoungDiagram} {m h : ℕ}

def gap (x : YoungDiagram) (h : ℕ) : ℝ := x.rowLen (h-1) - (h:ℝ)

theorem gap_corner (hs : rect h h ≤ x) (hl : x.colLen 0 ≤ h) (hp : 0 < h) :
    ∃ i, x.IsCorner i ∧ (cellContent i:ℝ) = gap x h ∧ 0 ≤ gap x h := by
  have ht := le_iff_forall_rowLen_le.mp hs (h-1)
  rw [rowLen_rect,ite_eq_left (by omega : h-1 < h)] at ht
  let j := x.rowLen (h-1)-1
  have hj : j+1 = x.rowLen (h-1) := Nat.sub_add_cancel (hp.trans_le ht)
  have hi : h-1+1 = h := Nat.sub_add_cancel hp
  refine ⟨(h-1,j),?_,?_,sub_nonneg.mpr (Nat.cast_le.mpr ht)⟩
  · rw [isCorner_def,mem_iff_lt_rowLen,mem_iff_lt_rowLen]
    dsimp only
    exact ⟨by omega,by omega,fun he => by have := lt_colLen_zero_of_mem he; omega⟩
  · rw [gap,cellContent_def]
    push_cast
    have hj' : (j:ℝ)+1 = x.rowLen (h-1) := by exact_mod_cast hj
    have hi' : ((h-1:ℕ):ℝ)+1 = h := by exact_mod_cast hi
    linarith

theorem gap_parent {ν : (m+1).Partition} (hs : rect h h ≤ ofPartition ν)
    (hl : (ofPartition ν).colLen 0 ≤ h) (hp : 0 < h) :
    ∃ ρ ∈ parents ν, c ρ ν = gap (ofPartition ν) h := by
  obtain ⟨i,hi,he,_⟩ := gap_corner hs hl hp
  let ρ := ((ofPartition ν).erase i).toPartition (hi.card_erase_eq (card_ofPartition ν))
  have ht : ofPartition ρ = _ := ofPartition_toPartition _
  exact ⟨ρ,mem_parents.mpr (by rw [ht]; exact erase_le _ _),(c_eq hi ht.symm).trans he⟩

theorem alpha_range (hl : x.colLen 0 ≤ h)
    (hy : y ∈ heads x) :
    alpha x y = -(h:ℝ) ∨ gap x h < alpha x y := by
  obtain ⟨h₁,h₂⟩ := mem_heads.mp hy
  obtain ⟨i,hi,he⟩ := exists_isCorner_erase_eq_of_le h₁ h₂.symm
  have ha : x.IsAddable i := he ▸ hi.isAddable_erase
  have hα := alpha_witness hy hi.mem ha.notMem
  have hu := ha.fst_le_colLen_zero.trans hl
  rw [hα,cellContent_def,ha.snd_eq_rowLen]
  push_cast
  rcases hu.eq_or_lt with h0 | h1
  · left
    rw [h0,rowLen_eq_zero_iff.mpr hl,Nat.cast_zero,zero_sub]
  right
  have h₂ : (x.rowLen (h-1):ℝ) ≤ x.rowLen i.1 :=
    Nat.cast_le.mpr (x.rowLen_anti _ _ (by omega))
  unfold gap
  linarith [show (i.1:ℝ) < h from Nat.cast_lt.mpr h1]

def exterior (h a : ℝ) := (a+h)*(a-h)^2/a

theorem exterior_nonneg (hs : rect h h ≤ x) (hl : x.colLen 0 ≤ h) (hp : 0 < h)
    (hy : y ∈ heads x) : 0 ≤ exterior h (alpha x y) := by
  obtain ⟨_,_,_,hb⟩ := gap_corner hs hl hp
  rcases alpha_range hl hy with he | he
  · simp [exterior,he]
  have ht := hb.trans he.le
  unfold exterior
  positivity

theorem exterior_bound {h a b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (ha : a = -h ∨ b < a) :
    exterior h a ≤ a^2 - h*a - h^2 + h^3*(a-b)⁻¹ := by
  have ht : 0 < a*(a-b) := by
    rcases ha with rfl | hl
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_pos (hb.trans_lt hl) (sub_pos.mpr hl)
  have hn : a ≠ 0 := left_ne_zero_of_mul ht.ne'
  have hm : a-b ≠ 0 := right_ne_zero_of_mul ht.ne'
  apply le_of_sub_nonneg
  rw [show a^2 - h*a - h^2 + h^3*(a-b)⁻¹ - exterior h a = h^3*b/(a*(a-b)) by
    unfold exterior; field_simp; ring]
  exact div_nonneg (by positivity) ht.le

theorem exterior_mean (hs : rect h h ≤ x) (hl : x.colLen 0 ≤ h) (hp : 0 < h) :
    (∑ y ∈ heads x, chance x y * exterior h (alpha x y)) ≤ (x.card:ℝ) - (h:ℝ)^2 := by
  have ha := rank_le hs
  rw [card_rect] at ha
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.mul_pos hp hp).trans_le ha).ne'
  let ν := x.toPartition hk
  have hv : ofPartition ν = x := ofPartition_toPartition _
  obtain ⟨ρ,hρ,he⟩ := gap_parent (ν := ν) (by rwa [hv]) (by rwa [hv]) hp
  rw [hv] at he
  obtain ⟨_,_,_,hb⟩ := gap_corner hs hl hp
  have ht := head_sum ν (fun y => chance x y * exterior h (alpha x y))
  rw [hv] at ht
  rw [ht]
  let F := fun μ => (c ν μ)^2 - (h:ℝ)*c ν μ - (h:ℝ)^2 + (h:ℝ)^3*K ρ ν μ
  refine le_trans (b := mean ν F) ?_ ?_
  · apply sum_le_sum
    intro μ hμ
    have hy : ofPartition μ ∈ heads x := by
      rw [← hv]
      exact mem_heads.mpr ⟨mem_children.mp hμ,by simp⟩
    have hr := alpha_range hl hy
    have hu : alpha x (ofPartition μ) = c ν μ := by rw [← hv,alpha_eq]
    rw [hu] at hr
    rw [hu,show chance x (ofPartition μ) = _ from (by rw [← hv]; exact chance_eq hμ :
      chance x (ofPartition μ) = up ν μ)]
    apply mul_le_mul_of_nonneg_left _ (up_pos hμ).le
    unfold F K
    rw [he]
    exact exterior_bound (by positivity) hb hr
  · simp only [F,mean,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      fun μ => mul_left_comm (up ν μ) (h:ℝ),fun μ => mul_left_comm (up ν μ) ((h:ℝ)^3),
      ← mul_sum,← sum_mul,K_mean hρ,children_total]
    have hi := mean_c ν
    have hj := mean_c_sq ν
    unfold mean at hi hj
    rw [hi,hj,hk,Nat.cast_succ]
    linarith

end OrdinaryLieb.Chains
