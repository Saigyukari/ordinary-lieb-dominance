module
public import OrdinaryLieb.TransferSign

/-! Raising a specified column of the intermediate diagram, keeping all
the other columns fixed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n w : ℕ} {α : l.Partition} {μ : m.Partition} {ν Λ : n.Partition}
  {β : (l+1).Partition} {τ : (m+1).Partition}

structure Raise (w : ℕ) (μ : m.Partition) (τ : (m+1).Partition) : Prop where
  atCol : col τ w = col μ w + 1
  away : ∀ i, i ≠ w → col τ i = col μ i

theorem raise_exists (hw : width μ ≤ w+1) (h : ∀ i, i < w → col μ w < col μ i) :
    ∃ τ, Raise w μ τ := by
  let f := fun i => col μ i + if i=w then 1 else 0
  have ha : Antitone f := by
    intro i j hij
    have ht := col_anti μ hij
    unfold f
    by_cases he : j=w
    · subst j
      by_cases hh : i=w
      · subst i;exact le_rfl
      have := h i (by omega)
      rw [ite_eq_right hh,ite_eq_left rfl]
      omega
    rw [ite_eq_right he]; omega
  have hb (j) (hj : w+1 ≤ j) : f j = 0 := by
    rw [show f j = col μ j + if j=w then 1 else 0 from rfl,(col_zero _ _).mpr (hw.trans hj),
      ite_eq_right (by omega : j ≠ w),zero_add]
  have hc : ∑ i ∈ range (w+1), f i = m+1 := by
    unfold f
    rw [sum_add_distrib,cols_total hw,sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_self w))]
  obtain ⟨τ,ht⟩ := col_exists ha hb hc
  exact ⟨τ,by constructor; · rw [ht];simp [f]
              intro i hi;rw [ht];simp [f,hi]⟩

theorem Raise.extend (a : Raise w μ τ) (b : Horizontal μ ν) (ht : col ν w ≠ col μ w) :
    Horizontal τ ν ∧ col ν w = col τ w := by
  have he : col ν w = col τ w := by rw [a.atCol]; have := b.profile w; omega
  refine ⟨horiz_columns.mpr fun i => ?_,he⟩
  by_cases hi : i=w
  · subst i;rw [he];omega
  rw [a.away i hi]
  exact b.profile i

theorem Raise.restrict (a : Raise w μ τ) (b : Horizontal τ ν) (ht : col ν w = col τ w) :
    Horizontal μ ν ∧ col ν w ≠ col μ w := by
  rw [a.atCol] at ht
  refine ⟨horiz_columns.mpr fun i => ?_,by omega⟩
  by_cases hi : i=w
  · subst i;omega
  rw [← a.away i hi]
  exact b.profile i

theorem Raise.contents (a : Raise w μ τ) (b : Horizontal μ ν) (ht : col ν w ≠ col μ w) :
    nextContent μ w ∈ cs μ ν ∧ (cs μ ν).erase (nextContent μ w) = cs τ ν := by
  obtain ⟨hv,he⟩ := a.extend b ht
  refine ⟨b.contents.mpr ⟨w,he.trans a.atCol,rfl⟩,?_⟩
  ext y
  rw [Finset.mem_erase,b.contents,hv.contents]
  constructor
  · rintro ⟨hn,i,hi,rfl⟩
    have hw : i ≠ w := by rintro rfl; contradiction
    exact ⟨i,by rw [a.away i hw,hi],by rw [nextContent,nextContent,a.away i hw]⟩
  rintro ⟨i,hi,rfl⟩
  have hw : i ≠ w := by rintro rfl;omega
  have hh : nextContent τ i = nextContent μ i := by rw [nextContent,nextContent,a.away i hw]
  rw [hh]
  exact ⟨(content_mono _).injective.ne hw,i,hi.trans (by rw [a.away i hw]),rfl⟩

structure Stage (w : ℕ) (μ : m.Partition) (Λ : n.Partition) : Prop where
  le : m ≤ n
  top : width Λ = w+1
  atCol : col μ w + (n-m) = col Λ w
  away : ∀ i, i ≠ w → col μ i = col Λ i

namespace Stage
variable (d : Stage w μ Λ)
include d

theorem bounded : width μ ≤ w+1 :=
  (col_zero _ _).mp ((d.away _ (Nat.succ_ne_self w)).trans ((col_zero _ _).mpr d.top.le))

omit d in
theorem finish (d : Stage w ν Λ) : ν=Λ := by
  apply col_ext
  intro i
  by_cases hi : i=w
  · subst i; simpa using d.atCol
  exact d.away _ hi

theorem step (hm : m<n) : ∃ τ, Raise w μ τ ∧ Stage w τ Λ := by
  obtain ⟨τ,ht⟩ := raise_exists d.bounded fun i hi => by
    rw [d.away i hi.ne]
    have := d.atCol
    have := col_anti Λ hi.le
    omega
  exact ⟨τ,ht,hm,d.top,by rw [ht.atCol]; have := d.atCol; omega,
    fun i hi => (ht.away i hi).trans (d.away i hi)⟩

theorem above (a : Horizontal α μ) (he : col μ w = col α w)
    {y : ℤ} (hy : y ∈ cs α μ) : y < nextContent μ w := by
  obtain ⟨i,hi,rfl⟩ := a.contents.mp hy
  have ht := (col_pos _ _).mp (show 0 < col μ i by omega)
  have hiw : i < w := by
    have := d.bounded
    have : i ≠ w := by rintro rfl;omega
    omega
  have := col_anti α hiw.le
  unfold nextContent
  omega

end Stage
end OrdinaryLieb.Exchange
