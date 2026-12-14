module
public import OrdinaryLieb.HoleSpectrum

/-! Indexing the contents of a horizontal strip by its added columns. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}

variable {μ : m.Partition} {ν : n.Partition} {α : k.Partition} {i : ℕ}
def added (μ : m.Partition) (ν : n.Partition) :=
  (range (width ν)).filter (fun i => col ν i = col μ i + 1)

theorem mem_added : i ∈ added μ ν ↔ col ν i = col μ i + 1 := by
  rw [added,mem_filter,mem_range,and_iff_right_iff_imp]
  exact fun h => (col_pos ν _).mp (by omega)

theorem added_image (h : Horizontal μ ν) :
    (added μ ν).image (nextContent μ) = cs μ ν := by
  ext i
  simp only [mem_image,mem_added,h.contents]

theorem added_card (h : Horizontal μ ν) : (added μ ν).card = n-m := by
  rw [← card_image_of_injective _ (content_mono μ).injective,added_image h,h.card]

theorem added_poly (h : Horizontal μ ν) (t : ℝ) :
    charPoly μ ν t = ∏ i ∈ added μ ν, (t - (nextContent μ i:ℝ)) := by
  rw [h.poly,← added_image h,prod_image (content_mono μ).injective.injOn]

theorem mirror_width (a : Mirror b p μ α) (hh : height μ < b) : width α = p := by
  refine a.right.antisymm (Nat.le_of_not_gt fun h => ?_)
  have he := a.symm.cols (width α) h
  rw [(col_zero _ _).mpr le_rfl] at he
  have hn := (col_anti μ (Nat.zero_le (p-1-width α))).trans_lt hh
  omega

theorem extend_cols (h : Horizontal α ν) (hw : width α = p) :
    added α ν = (added α ν ∩ range p) ∪ Ico p (width ν) := by
  ext i
  by_cases hi : i<p
  · simp [mem_Ico,hi,not_le.mpr hi]
  have hz := (col_zero α i).mpr (hw.trans_le (not_lt.mp hi))
  have he := h.profile i
  rw [mem_union,mem_inter,mem_range,mem_Ico,mem_added,← col_pos]
  omega

def short (μ : m.Partition) (i : ℕ) := col μ i - 1
def shift (b : ℕ) (μ : m.Partition) (i : ℕ) := b+i-short μ i

theorem short_anti (μ : m.Partition) : Antitone (short μ) :=
  fun _ _ h => Nat.sub_le_sub_right (col_anti μ h) _
theorem short_lt (hh : height μ < b) (i : ℕ) : short μ i < b :=
  (Nat.sub_le _ _).trans_lt ((col_anti μ (Nat.zero_le i)).trans_lt hh)
theorem shift_mono (hh : height μ < b) : StrictMono (shift b μ) := by
  intro i j he
  have := short_lt hh i
  have := short_anti μ he.le
  unfold shift;omega
theorem shift_le (b : ℕ) (μ : m.Partition) (i : ℕ) : shift b μ i ≤ b+i := Nat.sub_le _ _
theorem shift_gt (hh : height μ < b) (i : ℕ) : i < shift b μ i := by
  have := short_lt hh i
  unfold shift;omega

theorem flipped (a : Mirror b p μ α) (hh : height μ < b) (hv : height ν ≤ b)
    {j : ℕ} (hj : j ∈ added α ν ∩ range p) :
    p-1-j < width μ ∧ (p:ℤ)-nextContent α j = shift b μ (p-1-j) := by
  obtain ⟨hj,hjp⟩ := mem_inter.mp hj
  rw [mem_range] at hjp
  rw [mem_added] at hj
  have he := a.symm.cols j hjp
  have ha := (col_anti ν (Nat.zero_le j)).trans hv
  have hi : 0 < col μ (p-1-j) := by omega
  refine ⟨(col_pos _ _).mp hi,?_⟩
  have ht := short_lt hh (p-1-j)
  unfold nextContent shift short at *
  omega


def rowPoly (b r : ℕ) (μ : m.Partition) (S : Finset ℕ) (z : ℝ) :=
  falling z (r-S.card) * ∏ i ∈ S, (z+shift b μ i)

theorem mixed_poly {ν : (k+r).Partition} (a : Mirror b p μ α) (hh : height μ < b)
    (hv : ν ∈ activeRows b r α) :
    ∃ S : Finset ℕ, S ⊆ range (width μ) ∧ S.card ≤ r ∧
      ∀ z, charPoly α ν (p+z) = rowPoly b r μ S z := by
  obtain ⟨h,hv⟩ := row_valid.mp hv
  have hw := mirror_width a hh
  let B := added α ν ∩ range p
  let rev (j : ℕ) := p-1-j
  have hi : Set.InjOn rev ↑B := by
    intro j hj l hl he
    have := mem_range.mp (mem_inter.mp (show j ∈ B from hj)).2
    have := mem_range.mp (mem_inter.mp (show l ∈ B from hl)).2
    unfold rev at he
    omega
  have hd : Disjoint B (Ico p (width ν)) := by
    apply disjoint_left.mpr
    exact fun _ hb hh => (not_lt.mpr (mem_Ico.mp hh).1) (mem_range.mp (mem_inter.mp hb).2)
  have hc := added_card h
  rw [extend_cols h hw,card_union_of_disjoint hd,Nat.card_Ico,Nat.add_sub_cancel_left] at hc
  change B.card + _ = r at hc
  refine ⟨B.image rev, image_subset_iff.mpr fun j hj => mem_range.mpr (flipped a hh hv hj).1,
    by rw [card_image_of_injOn hi];omega,fun z => ?_⟩
  rw [added_poly h,extend_cols h hw,prod_union hd,rowPoly,card_image_of_injOn hi,
    show r-B.card = width ν-p by omega,prod_Ico_eq_prod_range,mul_comm,prod_image hi]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    rw [nextContent,(col_zero α (p+i)).mpr (by omega)]
    push_cast
    ring
  refine prod_congr rfl fun j hj => ?_
  have he : (p:ℝ)-nextContent α j = shift b μ (rev j) := by exact_mod_cast (flipped a hh hv hj).2
  linarith

end OrdinaryLieb.Spectral
