module
public import OrdinaryLieb.LastRowTest
public import TauCeti.Combinatorics.Young.OfRowLens

/-! Partitions described by their column profiles. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n w : ℕ} {μ : m.Partition} {ν : n.Partition} {i j : ℕ}

abbrev col (ν : n.Partition) := (ofPartition ν).colLen
abbrev width (ν : n.Partition) := (ofPartition ν).rowLen 0
abbrev height (ν : n.Partition) := col ν 0

theorem height_conj (ν : n.Partition) : height ν.conjugate = width ν := by
  rw [height,col,ofPartition_conjugate,colLen_transpose]
theorem width_conj (ν : n.Partition) : width ν.conjugate = height ν := by
  rw [width,ofPartition_conjugate,rowLen_transpose]

theorem col_anti (μ : m.Partition) : Antitone (col μ) :=
  fun i j hij => (ofPartition μ).colLen_anti i j hij

theorem col_pos (μ : m.Partition) (i : ℕ) : 0 < col μ i ↔ i < width μ := by
  exact mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen

theorem col_zero (μ : m.Partition) (i : ℕ) : col μ i = 0 ↔ width μ ≤ i :=
  by have := col_pos μ i; omega

theorem col_le_iff :
    ofPartition μ ≤ ofPartition ν ↔ ∀ j, col μ j ≤ col ν j := by
  refine ⟨fun h => colLen_le_of_le h,fun h => ?_⟩
  intro b hb
  rcases b with ⟨i,j⟩
  exact mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp hb).trans_le (h j))

theorem col_ext {μ : n.Partition} (he : ∀ j, col μ j = col ν j) : μ=ν :=
  ofPartition_injective (le_antisymm (col_le_iff.mpr fun j => (he j).le)
    (col_le_iff.mpr fun j => (he j).ge))

theorem cols_total (hw : width μ ≤ w) : ∑ i ∈ range w, col μ i = m := by
  have h := (ofPartition μ).transpose.card_eq_sum_range_rowLen (N := w)
    (by rw [colLen_transpose];exact hw)
  simp only [rowLen_transpose,card_transpose,card_ofPartition] at h
  exact h.symm

theorem col_exists {f : ℕ → ℕ} (ha : Antitone f)
    (hb : ∀ j, w ≤ j → f j = 0) (hc : ∑ i ∈ range w, f i = m) :
    ∃ μ : m.Partition, ∀ j, col μ j = f j := by
  have hl : Antitone fun i : Fin w => f i := fun _ _ h => ha h
  let d := (ofRowLensFin (fun i : Fin w => f i) hl).transpose
  have hd : d.card = m := by
    rw [show d = (ofRowLensFin (fun i : Fin w => f i) hl).transpose from rfl,card_transpose,
      card_ofRowLensFin,Fin.sum_univ_eq_sum_range]
    exact hc
  refine ⟨d.toPartition hd,fun j => ?_⟩
  rw [col,ofPartition_toPartition]
  unfold d
  rw [colLen_transpose]
  exact rowLen_ofRowLensFin_of_eq_zero_of_le hl hb j

theorem horiz_columns : Horizontal μ ν ↔
    ∀ j, col μ j ≤ col ν j ∧ col ν j ≤ col μ j + 1 := by
  refine ⟨fun a j => ⟨colLen_le_of_le a.sub _,InterlacedBy.colLen_le_colLen_add_one a j⟩,
    fun h => interlacedBy_iff.mpr fun i => ⟨?_,?_⟩⟩
  · apply le_rowLen_iff_forall_mem.mpr
    intro j hj
    have hh : i+1 < col ν j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj)
    exact mem_iff_lt_colLen.mpr (by have := h j; unfold col at *; omega)
  exact le_iff_forall_rowLen_le.mp (col_le_iff.mpr fun j => (h j).1) i

theorem Horizontal.profile (a : Horizontal μ ν) (j : ℕ) :
    Exchange.col μ j ≤ Exchange.col ν j ∧ Exchange.col ν j ≤ Exchange.col μ j+1 :=
  horiz_columns.mp a j

def nextContent (μ : m.Partition) (i : ℕ) : ℤ := (i:ℤ)-col μ i

theorem content_mono (μ : m.Partition) : StrictMono (nextContent μ) := by
  intro i j hij
  have := col_anti μ hij.le
  unfold nextContent
  omega

theorem Horizontal.contents (a : Horizontal μ ν) {z : ℤ} :
    z ∈ cs μ ν ↔ ∃ j, Exchange.col ν j = Exchange.col μ j + 1 ∧ nextContent μ j = z := by
  constructor
  · intro hz
    obtain ⟨⟨i,j⟩,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := a.membership.mp hb
    exact ⟨j,by unfold Exchange.col;rw [← h2,h1], by rw [cellContent_def,h1];rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact mem_image.mpr ⟨(Exchange.col μ j,j),a.membership.mpr ⟨rfl,hj.symm⟩,cellContent_def _⟩

end OrdinaryLieb.Exchange
