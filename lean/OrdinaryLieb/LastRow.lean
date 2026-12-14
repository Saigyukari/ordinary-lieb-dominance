module
public import OrdinaryLieb.InitialStrip

/-! A counterexample of least height must contain the entire square
of that height. No dominance-order induction or shape enumeration. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical ComplexOrder
variable {l m n w r : ℕ} {α : l.Partition} {μ : m.Partition} {ν Λ : n.Partition}
  {H : Matrix (Fin n) (Fin n) ℂ}

theorem Bottom.compatible (b : Bottom w r α μ) (a : Horizontal μ ν)
    (h : col ν w = col μ w) : Elim.Compatible (cs μ ν) (cs α μ) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := a.contents.mp hz
  have hw : i < w := by
    have h0 := (b.tail w le_rfl).1
    have h1 := (col_zero _ _).mp (h.trans h0)
    exact ((col_pos ν i).mp (by omega)).trans_le h1
  constructor
  · by_cases he : r ≤ i
    · exact Or.inl (b.contents.mpr ⟨i,⟨he,hw⟩,rfl⟩)
    right
    intro y hy
    obtain ⟨j,hj,rfl⟩ := b.contents.mp hy
    exact add_lt_add_left (content_mono μ (show i<j by omega)) _
  intro ht
  obtain ⟨j,hj,he⟩ := b.contents.mp ht
  have hl : j < i := (content_mono μ).lt_iff_lt.mp (by omega)
  have hh := col_anti μ hl.le
  have hv := col_anti ν hl.le
  have hc := a.profile j
  apply a.contents.mpr
  refine ⟨j,?_,by omega⟩
  unfold nextContent at he
  omega

theorem Bottom.slice_nonneg (b : Bottom w r α μ) (ν : n.Partition) :
    0 ≤ slice w μ (cs α μ) ν := by
  rw [slice]
  split
  · rename_i h
    have he := Elim.signed (b.compatible h.1 h.2)
    rw [h.1.card] at he
    rw [mul_comm _ (degree ν:ℝ),mul_assoc]
    exact mul_nonneg (pos ν).le he
  exact le_rfl

theorem Stage.full_width (d : Stage w μ Λ) (he : col μ w = 0) :
    width μ = w := by
  apply le_antisymm ((col_zero _ _).mp he)
  by_contra! h
  have ht := d.away _ h.ne
  have hh := (col_pos Λ _).mpr (show width μ < width Λ by have := d.top;omega)
  rw [← ht,col_pos] at hh
  exact lt_irrefl _ hh

theorem last_comparison (ha : H.PosSemidef)
    (hw : width Λ = w+1) (hp : col Λ w ≤ w)
    (hv : ∀ ν : n.Partition, height ν < w+1 → excess H ν ≤ 0) :
    excess H Λ.conjugate ≤ 0 := by
  obtain ⟨m,μ,d,he⟩ := initial_stage hw
  obtain ⟨l,α,b⟩ := bottom_exists (d.full_width he) (Nat.sub_le w (col Λ w))
  have hk : l+n=m+m := by
    have := d.le
    have := d.atCol
    have := b.size
    omega
  by_contra! ht
  have hh := flow_pos ha ht d hk b.horizontal (he.trans (b.tail _ le_rfl).2.symm)
  apply hh.not_ge
  apply sum_nonpos
  intro ν _
  by_cases hw : col ν w = col μ w
  · have hν : width ν ≤ w := (col_zero _ _).mp (hw.trans he)
    exact mul_nonpos_of_nonneg_of_nonpos (b.slice_nonneg _) (hv _ (by rw [height_conj];omega))
  rw [slice,ite_eq_right (fun h => hw h.2),zero_mul]

structure Least (H : Matrix (Fin n) (Fin n) ℂ) (Λ : n.Partition) : Prop where
  psd : H.PosSemidef
  violates : 0 < excess H Λ
  smaller : ∀ ν : n.Partition, height ν < height Λ → excess H ν ≤ 0

theorem Least.square (d : Least H Λ) (i : ℕ) (hi : i < height Λ) :
    height Λ ≤ (ofPartition Λ).rowLen i := by
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (show height Λ ≠ 0 by omega)
  have he : width Λ.conjugate = w+1 := (width_conj Λ).trans hw
  have hh : w < col Λ.conjugate w := by
    by_contra! ht
    have hx := last_comparison d.psd he ht (fun ν h => d.smaller ν (h.trans_eq hw.symm))
    rw [Nat.Partition.conjugate_conjugate] at hx
    exact d.violates.not_ge hx
  rw [col,ofPartition_conjugate,colLen_transpose] at hh
  rw [hw]
  exact hh.trans_le ((ofPartition Λ).rowLen_anti i w (by omega))

theorem Least.window (d : Least H Λ) (h : 0 < height Λ) :
    Window Λ (height Λ) (width Λ) :=
  ⟨h,le_rfl,le_rfl,d.square⟩

end OrdinaryLieb.Exchange
