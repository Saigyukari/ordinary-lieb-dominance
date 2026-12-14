module
public import OrdinaryLieb.Skew
public import OrdinaryLieb.MarkedBounds

/-! The two monotonicities of the rates follow from one path inequality.
These definitions on all diagrams avoid dependent casts at varying sizes. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
open Finset YoungDiagram Young Exchange
open scoped Classical
variable {x y u v : YoungDiagram} {m n : ℕ}

def heads (x : YoungDiagram) :=
  (Icc x (rect (x.card+1) (x.card+1))).filter fun y => y.card = x.card+1

theorem fits (y : YoungDiagram) : y ≤ rect y.card y.card := by
  rw [le_rect_iff]
  constructor
  · have h := y.transpose.card_eq_sum_range_rowLen le_rfl
    rw [card_transpose] at h
    by_cases he : y.transpose.colLen 0 = 0
    · rw [← rowLen_transpose,rowLen_eq_zero_iff.mpr he.le]; exact Nat.zero_le _
    have hf := single_le_sum (f := y.transpose.rowLen) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.pos_of_ne_zero he))
    rw [rowLen_transpose,← h] at hf
    exact hf
  · have h := y.card_eq_sum_range_rowLen le_rfl
    by_cases he : y.colLen 0 = 0
    · rw [rowLen_eq_zero_iff.mpr he.le]; exact Nat.zero_le _
    exact (single_le_sum (f := y.rowLen) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.pos_of_ne_zero he))).trans_eq h.symm

@[simp] theorem mem_heads : y ∈ heads x ↔ x ≤ y ∧ y.card = x.card+1 := by
  simp only [heads,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [← h.2]; exact fits _⟩,h.2⟩⟩

theorem head_step (h : y ∈ heads x) : x < y :=
  lt_of_le_of_ne (mem_heads.mp h).1 fun e => by subst x; simp at h

theorem head_sum {M : Type*} [AddCommMonoid M] (ν : m.Partition) (f : YoungDiagram → M) :
    (∑ y ∈ heads (ofPartition ν), f y) = ∑ μ ∈ children ν, f (ofPartition μ) := by
  symm
  apply sum_bij (fun μ _ => ofPartition μ)
  · exact fun μ hm => mem_heads.mpr ⟨mem_children.mp hm,by simp⟩
  · exact fun _ _ _ _ he => ofPartition_injective he
  · intro y hy
    obtain ⟨ha,hb⟩ := mem_heads.mp hy
    rw [card_ofPartition] at hb
    exact ⟨y.toPartition hb,mem_children.mpr (by rwa [ofPartition_toPartition]),
      ofPartition_toPartition hb⟩
  · exact fun _ _ => rfl

def chance (x y : YoungDiagram) : ℝ := volume ⊥ y / volume ⊥ x
def flux (x y u : YoungDiagram) : ℝ := volume y u / volume x u
def rate (x y u : YoungDiagram) : ℝ := flux x y u / chance x y
def diagSum (x : YoungDiagram) := ∑ e ∈ x.cells, (cellContent e : ℝ)
def alpha (x y : YoungDiagram) := diagSum y - diagSum x

theorem chance_pos (x y : YoungDiagram) : 0 < chance x y :=
  div_pos (volume_pos bot_le) (volume_pos bot_le)

theorem flux_nonneg (x y u : YoungDiagram) : 0 ≤ flux x y u :=
  div_nonneg (volume_nonneg ..) (volume_nonneg ..)

theorem rate_nonneg (x y u : YoungDiagram) : 0 ≤ rate x y u :=
  div_nonneg (flux_nonneg ..) (chance_pos ..).le

theorem chance_rate (x y u : YoungDiagram) : chance x y * rate x y u = flux x y u :=
  mul_div_cancel₀ _ (chance_pos ..).ne'

theorem flux_mono (h : x ≤ y) (k : x ≤ u) (l : u ≤ v) :
    flux x y u ≤ flux x y v := by
  by_cases he : y ≤ u
  · have ht := volume_modular he (k.trans l)
    rw [inf_eq_right.mpr h,inf_eq_left.mpr l,sup_eq_left.mpr h,sup_eq_right.mpr l] at ht
    rw [flux,flux,div_le_div_iff₀ (volume_pos k) (volume_pos (k.trans l)),mul_comm (volume y v)]
    exact ht
  rw [flux,volume_zero he,zero_div]
  exact flux_nonneg ..

theorem rate_mono (h : x ≤ y) (k : x ≤ u) (l : u ≤ v) :
    rate x y u ≤ rate x y v :=
  div_le_div_of_nonneg_right (flux_mono h k l) (chance_pos ..).le

theorem chance_mono (h : x = y ⊓ u) : chance x y ≤ chance u (y ⊔ u) := by
  have ht := volume_modular (x := ⊥) (u := ⊥) (y := y) (v := u) bot_le bot_le
  rw [inf_idem,sup_idem,← h] at ht
  rw [chance,chance,div_le_div_iff₀ (volume_pos bot_le) (volume_pos bot_le),
    mul_comm (volume ⊥ (y ⊔ u))]
  exact ht

theorem bot_eq (ν : Nat.Partition 0) : ofPartition ν = ⊥ :=
  (rank_eq bot_le (by rw [card_ofPartition]; exact Nat.zero_le _)).symm

theorem degree_zero (ν : Nat.Partition 0) : degree ν = 1 := by
  have hh := degree_squares 0
  rw [Fintype.sum_unique,Subsingleton.elim default ν,Nat.factorial_zero] at hh
  nlinarith [degree_pos ν]

theorem volume_bot (ν : m.Partition) : volume ⊥ (ofPartition ν) = (degree ν:ℝ)/m.factorial := by
  let τ : Nat.Partition 0 := default
  have hi := degree_paths (Nat.zero_le _) ν
  rw [Fintype.sum_unique,degree_zero,mul_one] at hi
  rw [← bot_eq τ,volume_eq _ _ (Nat.zero_le m),Nat.sub_zero,hi]

variable {ν : m.Partition} {μ : (m+1).Partition}

theorem alpha_eq (ν : m.Partition) (μ : (m+1).Partition) :
    alpha (ofPartition ν) (ofPartition μ) = c ν μ := by
  simp only [alpha,diagSum,c,contentSum,Int.cast_sum]

theorem chance_eq (hμ : μ ∈ children ν) :
    chance (ofPartition ν) (ofPartition μ) = up ν μ := by
  rw [chance,volume_bot,volume_bot,up_edge (mem_parents.mpr (mem_children.mp hμ)),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hi := pos ν
  field_simp

theorem flux_eq (Λ : n.Partition) (hl : m+1 ≤ n) :
    flux (ofPartition ν) (ofPartition μ) (ofPartition Λ) =
      (n-m:ℝ) * bridge Λ ν μ := by
  have he : n-m = (n-(m+1))+1 := by omega
  rw [flux,volume_eq _ _ hl,volume_eq _ _ (prev hl),he,Nat.factorial_succ,
    Nat.cast_mul,← he,Nat.cast_sub (prev hl),bridge,div_div_eq_mul_div,
    mul_div_right_comm]
  field_simp

theorem rate_eq (Λ : n.Partition) (hl : m+1 ≤ n) (hμ : μ ∈ children ν) :
    rate (ofPartition ν) (ofPartition μ) (ofPartition Λ) = W Λ ν μ := by
  rw [rate,flux_eq _ hl,chance_eq hμ,W]


theorem flux_total (h : x ≤ u) :
    ∑ y ∈ heads x, flux x y u = (u.card:ℝ) - x.card := by
  rcases h.eq_or_lt with he | ht
  · subst u
    rw [sub_self]
    exact sum_eq_zero fun y hy => by rw [flux,volume_zero (head_step hy).not_ge,zero_div]
  have hl := rank_lt ht
  let σ := x.toPartition rfl
  let Λ := u.toPartition rfl
  have hs : ofPartition σ = x := ofPartition_toPartition _
  have hΛ : ofPartition Λ = u := ofPartition_toPartition _
  have hp := paths_pos (ν := σ) (Λ := Λ) (by rwa [hs,hΛ])
  have hf := head_sum σ (fun y => flux x y u)
  rw [hs] at hf
  rw [hf]
  have he (μ : (x.card+1).Partition) :
      flux x (ofPartition μ) u = (u.card-x.card:ℝ)*bridge Λ σ μ := by
    simpa only [hs,hΛ] using flux_eq (ν := σ) (μ := μ) Λ hl
  simp_rw [he,← mul_sum,bridge_total hl hp.ne',mul_one]

theorem chance_total (x : YoungDiagram) :
    ∑ y ∈ heads x, chance x y = 1 := by
  let σ := x.toPartition rfl
  have hs : ofPartition σ = x := ofPartition_toPartition _
  have hf := head_sum σ (chance x)
  rw [hs] at hf
  rw [hf,← children_total σ]
  exact sum_congr rfl fun μ hμ => by simpa only [hs] using chance_eq hμ

theorem head_cell (he : y ∈ heads x) : ∃ i, i ∈ y ∧ i ∉ x ∧
    (∀ z, z ∈ y → z ∉ x → z = i) ∧ alpha x y = (cellContent i:ℝ) := by
  obtain ⟨ha,hb⟩ := mem_heads.mp he
  obtain ⟨i,hi,hi'⟩ := exists_isCorner_erase_eq_of_le ha hb.symm
  have hc : x.cells = y.cells.erase i := by rw [← hi',hi.cells_erase]
  refine ⟨i,hi.mem,?_,?_,?_⟩
  · rw [← YoungDiagram.mem_cells,hc]
    exact notMem_erase _ _
  · intro z hz hn
    by_contra ho
    apply hn
    rw [← YoungDiagram.mem_cells,hc]
    exact mem_erase.mpr ⟨ho,hz⟩
  · rw [alpha,diagSum,diagSum,hc,sum_erase_eq_sub hi.mem]
    ring

theorem alpha_witness (he : y ∈ heads x) {i : ℕ × ℕ} (hy : i ∈ y) (hx : i ∉ x) :
    alpha x y = (cellContent i:ℝ) := by
  obtain ⟨z,_,_,hp,ha⟩ := head_cell he
  rwa [hp i hy hx]

end OrdinaryLieb.Chains
