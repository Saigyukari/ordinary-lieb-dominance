module
public import OrdinaryLieb.JucysSlide

/-! Horizontal geometry, integer contents, and the two endpoint choices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}

def cs (μ : m.Partition) (ν : n.Partition) : Finset ℤ :=
  (skew μ ν).image cellContent

def entry (μ : m.Partition) (ν : n.Partition) : ℤ := contentSum ν - contentSum μ
theorem c_entry (μ : m.Partition) (ν : (m+1).Partition) : c μ ν = (entry μ ν:ℝ) := by
  simp [c,entry]

theorem skew_card (h : ofPartition μ ≤ ofPartition ν) : (skew μ ν).card = n-m := by
  rw [skew,card_sdiff_of_subset h]
  change (ofPartition ν).card - (ofPartition μ).card = _
  rw [card_ofPartition,card_ofPartition]

theorem Horizontal.sub (a : Horizontal μ ν) : ofPartition μ ≤ ofPartition ν :=
  InterlacedBy.le a

theorem Horizontal.shorten (a : Horizontal α ν)
    (hl : ofPartition α ≤ ofPartition μ) (hr : ofPartition μ ≤ ofPartition ν) :
    Horizontal α μ ∧ Horizontal μ ν :=
  ⟨interlacedBy_iff.mpr fun i => ⟨(le_iff_forall_rowLen_le.mp hr _).trans (InterlacedBy.rowLen_succ_le a i),le_iff_forall_rowLen_le.mp hl i⟩,
   interlacedBy_iff.mpr fun i => ⟨(InterlacedBy.rowLen_succ_le a i).trans (le_iff_forall_rowLen_le.mp hl i),le_iff_forall_rowLen_le.mp hr _⟩⟩

theorem Horizontal.cols (a : Horizontal μ ν) {b : ℕ × ℕ} (hb : b ∈ skew μ ν) :
    b.1 = (ofPartition μ).colLen b.2 ∧ b.1+1 = (ofPartition ν).colLen b.2 := by
  rcases b with ⟨i,j⟩
  simp only [skew,mem_sdiff,mem_cells,mem_iff_lt_colLen] at hb
  have := InterlacedBy.colLen_le_colLen_add_one a j
  simp only
  omega

theorem Horizontal.membership (a : Horizontal μ ν) {i j : ℕ} :
    (i,j) ∈ skew μ ν ↔ i = (ofPartition μ).colLen j ∧ i+1 = (ofPartition ν).colLen j := by
  refine ⟨fun h => a.cols h,?_⟩
  simp only [skew,mem_sdiff,mem_cells,mem_iff_lt_colLen]
  omega

theorem Horizontal.strict (a : Horizontal μ ν) {b d : ℕ × ℕ}
    (hb : b ∈ skew μ ν) (hd : d ∈ skew μ ν) (he : b.2 < d.2) :
    cellContent b < cellContent d := by
  have h := (ofPartition μ).colLen_anti _ _ he.le
  rw [cellContent_def,cellContent_def,(a.cols hb).1,(a.cols hd).1]
  omega

theorem Horizontal.inj (a : Horizontal μ ν) : Set.InjOn cellContent ↑(skew μ ν) := by
  intro b hb d hd he
  rcases lt_trichotomy b.2 d.2 with h|h|h
  · exact ((a.strict hb hd h).ne he).elim
  · exact Prod.ext (by rw [(a.cols hb).1,(a.cols hd).1,h]) h
  exact ((a.strict hd hb h).ne he.symm).elim

theorem Horizontal.card (a : Horizontal μ ν) : (cs μ ν).card = n-m :=
  (card_image_of_injOn a.inj).trans (skew_card a.sub)

theorem Horizontal.poly (a : Horizontal μ ν) (t : ℝ) :
    charPoly μ ν t = ∏ y ∈ cs μ ν, (t-y:ℝ) := by
  rw [cs,prod_image a.inj];rfl

theorem edge_content {μ : m.Partition} {ν : (m+1).Partition} (he : μ ∈ parents ν) :
    ∃ b, skew μ ν = {b} ∧ entry μ ν = cellContent b := by
  obtain ⟨b,hb,h⟩ := skew_edge he
  rw [c_entry] at h
  exact ⟨_,hb,Int.cast_injective h⟩

theorem Horizontal.cs_split (a : Horizontal α ν)
    (hl : ofPartition α ≤ ofPartition μ) (hr : ofPartition μ ≤ ofPartition ν) :
    cs μ ν ∪ cs α μ = cs α ν ∧ Disjoint (cs μ ν) (cs α μ) := by
  refine ⟨by rw [cs,cs,← image_union,skew_union hl hr];rfl, disjoint_left.mpr ?_⟩
  intro y hy hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨d,hd,he⟩ := mem_image.mp hz
  have hh : d = b := a.inj (by rw [← skew_union hl hr];exact mem_union_right _ hd)
    (by rw [← skew_union hl hr];exact mem_union_left _ hb) he
  subst d
  exact (mem_sdiff.mp hb).2 (mem_sdiff.mp hd).1

def firsts (μ : m.Partition) (ν : n.Partition) :=
  (children μ).filter fun β => ofPartition β ≤ ofPartition ν

def lasts (μ : m.Partition) (ν : (n+1).Partition) :=
  (parents ν).filter fun ξ => ofPartition μ ≤ ofPartition ξ

theorem first_iff {β : (m+1).Partition} : β ∈ firsts μ ν ↔
    ofPartition μ ≤ ofPartition β ∧ ofPartition β ≤ ofPartition ν := by
  simp [firsts]

theorem last_iff {ν : (n+1).Partition} {ξ : n.Partition} : ξ ∈ lasts μ ν ↔
    ofPartition μ ≤ ofPartition ξ ∧ ofPartition ξ ≤ ofPartition ν := by
  simp [lasts,and_comm]

theorem split_single {s t : Finset ℤ} {y : ℤ} (hu : s ∪ {y} = t) (hd : Disjoint s {y}) :
    y ∈ t ∧ t.erase y = s := by
  rw [← hu,union_singleton]
  exact ⟨mem_insert_self _ _,erase_insert (disjoint_singleton_right.mp hd)⟩

theorem Horizontal.first (a : Horizontal μ ν) {β : (m+1).Partition} (hb : β ∈ firsts μ ν) :
    entry μ β ∈ cs μ ν ∧ (cs μ ν).erase (entry μ β) = cs β ν := by
  obtain ⟨hl,hr⟩ := first_iff.mp hb
  obtain ⟨b,hb,he⟩ := edge_content (mem_parents.mpr hl)
  have hd := a.cs_split hl hr
  have ht : cs μ β = {entry μ β} := by rw [cs,hb,image_singleton,he]
  rw [ht] at hd
  exact split_single hd.1 hd.2

theorem Horizontal.last {ν : (n+1).Partition} (a : Horizontal μ ν) {ξ : n.Partition}
    (hb : ξ ∈ lasts μ ν) :
    entry ξ ν ∈ cs μ ν ∧ (cs μ ν).erase (entry ξ ν) = cs μ ξ := by
  obtain ⟨hl,hr⟩ := last_iff.mp hb
  obtain ⟨b,hb,he⟩ := edge_content (mem_parents.mpr hr)
  have hd := a.cs_split hl hr
  have ht : cs ξ ν = {entry ξ ν} := by rw [cs,hb,image_singleton,he]
  rw [ht,union_comm] at hd
  exact split_single hd.1 hd.2.symm

end OrdinaryLieb.Exchange
