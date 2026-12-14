module
public import OrdinaryLieb.LastRowDescent

/-! The initial stage removes the final column of the transposed target.
The comparison strip uses the bottom cells of its rightmost columns. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n w r : ℕ} {α : l.Partition} {μ : m.Partition} {ν Λ : n.Partition}

theorem initial_stage (hw : width Λ = w+1) :
    ∃ m : ℕ, ∃ μ : m.Partition, Stage w μ Λ ∧ col μ w = 0 := by
  let f := fun j => if j < w then col Λ j else 0
  have hf : Antitone f := by
    intro i j hij
    unfold f
    split_ifs with hj hi
    · exact col_anti _ hij
    all_goals omega
  let m := ∑ j ∈ range w, f j
  obtain ⟨μ,he⟩ := col_exists (m := m) hf (w := w)
    (fun j hj => ite_eq_right (not_lt.mpr hj)) rfl
  have hs := cols_total hw.le
  rw [sum_range_succ] at hs
  have ht : m + col Λ w = n := by
    convert hs using 2
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have hz : col μ w = 0 := by rw [he];exact ite_eq_right (lt_irrefl _)
  refine ⟨m,μ,⟨by omega,hw,by omega,?_⟩,hz⟩
  intro i hi
  rw [he]
  by_cases hl : i<w
  · exact ite_eq_left hl
  have hh : col Λ i = 0 := (col_zero _ _).mpr (by omega)
  simp only [f,hh,ite_self]

structure Bottom (w r : ℕ) (α : l.Partition) (μ : m.Partition) : Prop where
  hr : r ≤ w
  uncut : ∀ i, i < r → col μ i = col α i
  cut : ∀ i, r ≤ i → i < w → col μ i = col α i + 1
  tail : ∀ i, w ≤ i → col μ i = 0 ∧ col α i = 0

theorem Bottom.horizontal (b : Bottom w r α μ) : Horizontal α μ := by
  apply horiz_columns.mpr
  intro i
  by_cases hi : i < r
  · rw [b.uncut i hi];omega
  by_cases hh : i < w
  · rw [b.cut i (by omega) hh];omega
  rw [(b.tail i (by omega)).1,(b.tail i (by omega)).2];omega

theorem Bottom.cols (b : Bottom w r α μ) (i : ℕ) :
    col μ i = col α i+1 ↔ r ≤ i ∧ i < w := by
  refine ⟨fun h => ?_,fun h => b.cut i h.1 h.2⟩
  by_cases hi : i < r
  · have := b.uncut i hi;omega
  by_cases hh : i < w
  · omega
  have := b.tail i (by omega)
  omega

theorem Bottom.contents (b : Bottom w r α μ) {z : ℤ} :
    z ∈ cs α μ ↔ ∃ i, (r ≤ i ∧ i < w) ∧ nextContent μ i + 1 = z := by
  rw [b.horizontal.contents]
  apply exists_congr
  intro i
  rw [← b.cols i]
  exact and_congr_right fun h => by simp only [nextContent,h];omega

theorem Bottom.size (b : Bottom w r α μ) : l+(w-r)=m := by
  have hu : width μ ≤ w := (col_zero _ _).mp (b.tail w le_rfl).1
  have hv : width α ≤ w := (col_zero _ _).mp (b.tail w le_rfl).2
  have he (i) (hi : i ∈ range w) :
      col μ i = col α i + (if i ∈ Ico r w then 1 else 0) := by
    have ht := mem_range.mp hi
    by_cases h : r ≤ i
    · rw [ite_eq_left (mem_Ico.mpr ⟨h,ht⟩),b.cut i h ht]
    rw [ite_eq_right (fun he => h (mem_Ico.mp he).1),Nat.add_zero,b.uncut i (by omega)]
  have ht := sum_congr rfl he
  have hx : (range w).filter (· ∈ Ico r w) = Ico r w := by
    ext i;simp only [mem_filter,mem_range,mem_Ico];omega
  rw [cols_total hu,sum_add_distrib,cols_total hv,← sum_filter,hx,sum_const,Nat.card_Ico,
    smul_eq_mul,mul_one] at ht
  exact ht.symm

theorem bottom_exists (hw : width μ = w) (hr : r ≤ w) :
    ∃ l : ℕ, ∃ α : l.Partition, Bottom w r α μ := by
  let f := fun i => col μ i - (if r ≤ i then 1 else 0)
  have hf : Antitone f := by
    intro i j hij
    have := col_anti μ hij
    unfold f
    split_ifs <;> omega
  have hot (i) (hi : w ≤ i) : col μ i = 0 := (col_zero _ _).mpr (hw.le.trans hi)
  have hz (i) (hi : w ≤ i) : f i = 0 := Nat.sub_eq_zero_of_le (by rw [hot i hi];omega)
  obtain ⟨α,he⟩ := col_exists hf hz rfl
  refine ⟨_,α,hr,?_,?_,?_⟩
  · intro i hi
    rw [he]
    simp only [f,ite_eq_right (not_le.mpr hi),Nat.sub_zero]
  · intro i hi ht
    have := (col_pos μ i).mpr (ht.trans_le hw.ge)
    rw [he]
    unfold f
    rw [ite_eq_left hi]
    omega
  intro i hi
  exact ⟨hot i hi,(he i).trans (hz i hi)⟩

end OrdinaryLieb.Exchange
