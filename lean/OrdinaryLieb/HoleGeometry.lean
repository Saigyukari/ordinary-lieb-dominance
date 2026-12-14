module
public import OrdinaryLieb.FirstRowTest
public import OrdinaryLieb.RectangleRate
public import OrdinaryLieb.Reversal

/-! A pair of diagrams in the particle and hole descriptions of a
rectangle. The content equation forces a unique rotation. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {m k n b p : ℕ} {μ : m.Partition} {ν : (m+1).Partition}
  {α : k.Partition} {ξ : (k+1).Partition} {Λ : n.Partition}

structure Mirror (b p : ℕ) (μ : m.Partition) (α : k.Partition) : Prop where
  left : width μ ≤ p
  right : width α ≤ p
  cols : ∀ i < p, col μ i + col α (p-1-i) = b

theorem Mirror.symm (h : Mirror b p μ α) : Mirror b p α μ := by
  refine ⟨h.right,h.left,fun i hi => ?_⟩
  have hh := h.cols (p-1-i) (by omega)
  rw [show p-1-(p-1-i)=i by omega,add_comm] at hh
  exact hh

theorem diagram_edge (he : ofPartition μ ≤ ofPartition ν) :
    ∃ i, Raise i μ ν ∧ entry μ ν = nextContent μ i := by
  obtain ⟨⟨s,i⟩,hb,hc⟩ := edge_content (mem_parents.mpr he)
  have hh (j t : ℕ) : t < col ν j ∧ ¬ t < col μ j ↔ t=s ∧ j=i := by
    simpa only [skew,mem_sdiff,mem_cells,mem_iff_lt_colLen,mem_singleton,Prod.mk.injEq,col]
      using (show (t,j) ∈ skew μ ν ↔ (t,j) ∈ ({(s,i)}: Finset (ℕ × ℕ)) by rw [hb])
  have hu := (hh i s).mpr ⟨rfl,rfl⟩
  have hn := hh i (col μ i)
  have hm := hh i (s+1)
  have ht : s = col μ i := by omega
  refine ⟨i,⟨by omega,?_⟩,?_⟩
  · intro j hj
    have := hh j (col μ j)
    have := col_le_iff.mp he j
    omega
  rw [hc,cellContent_def]
  simp only [ht,nextContent]

theorem Mirror.step (a : Mirror b p μ ξ) (h1 : μ ∈ parents ν) (h2 : ξ ∈ children α)
    (hw : width ν ≤ p) (he : c μ ν + c α ξ = (p:ℝ)-b) :
    Mirror b p ν α := by
  obtain ⟨i,u,hu⟩ := diagram_edge (mem_parents.mp h1)
  obtain ⟨j,v,hv⟩ := diagram_edge (mem_children.mp h2)
  have h0 : i<p := ((col_pos ν i).mp (by rw [u.atCol];omega)).trans_le hw
  have ht := a.cols i h0
  rw [c_entry,c_entry,hu,hv] at he
  have hh : nextContent μ i + nextContent α j = (p:ℤ)-b := by exact_mod_cast he
  have hj : j=p-1-i := by
    apply (content_mono ξ).injective
    unfold nextContent at *
    have := v.atCol
    omega
  refine ⟨hw,(le_iff_forall_rowLen_le.mp (mem_children.mp h2) 0).trans a.right,fun t ht => ?_⟩
  have ha := a.cols t ht
  by_cases hti : t=i
  · subst t;rw [u.atCol,← hj];rw [← hj,v.atCol] at ha;omega
  have hne : p-1-t ≠ j := by omega
  rw [u.away t hti,← v.away _ hne,ha]

theorem rect_width (he : ofPartition Λ = rect b p) : width Λ ≤ p := by
  rw [width,he,rowLen_rect];split <;> omega

theorem mirror_zero {μ : Nat.Partition 0} (he : ofPartition Λ = rect b p) :
    Mirror b p μ Λ := by
  have hh := width_bound μ
  refine ⟨by omega,rect_width he,fun i hi => ?_⟩
  rw [(col_zero μ i).mpr (by omega),zero_add,col,he,colLen_rect,
    ite_eq_left (show p-1-i<p by omega)]

end OrdinaryLieb.Exchange
