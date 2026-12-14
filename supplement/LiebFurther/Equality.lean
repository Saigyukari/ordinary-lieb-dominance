module
public import LiebFurther.FixedHeight
public import LiebFurther.StrictEnergy

/-! Equality in ordinary permanental dominance, allowing all singular cases. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical ComplexOrder
variable {m k n b s : ℕ}
variable {H : Matrix (Fin n) (Fin n) ℂ} {Λ : n.Partition}

theorem strict_excess (hh : 2 ≤ height Λ) (ha : H.PosSemidef)
    (hd : ∀ i, H i i ≠ 0) (ho : ¬ H.IsDiag) : excess H Λ < 0 := by
  induction he : height Λ using Nat.strongRecOn generalizing Λ with
  | ind h ih =>
    by_cases ht : height Λ = 2
    · exact two_row_strict ht ha hd ho
    have hs (ν : n.Partition) (hn : height ν = h-1) : excess H ν < 0 :=
      ih (h-1) (by omega) (by omega) hn
    obtain ⟨c,hc,hc'⟩ := upper_below_zero hs
    rcases next_height (by omega : height Λ = (h-1)+1) (by omega) ha hc' with h'|⟨v,r⟩
    · exact h'.trans_lt hc
    exact Energy.strict_window v r ha hd ho

end OrdinaryLieb.Exchange

namespace OrdinaryLieb
open Equiv Finset Young Exchange Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {A : Matrix ι ι ℂ}

theorem diag_word (hd : A.IsDiag) {g : Perm ι} (hg : g ≠ 1) :
    word A g = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, g i ≠ i := by
    by_contra! h
    exact hg (Equiv.ext h)
  exact prod_eq_zero (mem_univ i) (hd hi)

theorem diag_equal {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (ρ : Representation ℂ (Perm ι) V) (hd : A.IsDiag) :
    immanant ρ A = A.permanent := by
  rw [immanant,permanent_eq_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases he : g = 1
  · rw [he,score_one,one_mul]
  rw [diag_word hd he,mul_zero]

/-- In a nontrivial sector, an off-diagonal overlap makes the bound strict
as soon as all input vectors are nonzero. No rank assumption is needed. -/
theorem specht_strict (Λ : n.Partition) (hh : 2 ≤ height Λ) {H : Matrix (Fin n) (Fin n) ℂ}
    (ha : H.PosSemidef) (hd : ∀ i, H i i ≠ 0) (ho : ¬ H.IsDiag) :
    value (X Λ) H < H.permanent := by
  refine lt_of_le_of_ne (specht_dominance Λ ha) fun he => ?_
  have hv := strict_excess hh ha hd ho
  rw [excess,he,sub_self] at hv
  exact lt_irrefl _ hv

/-- Complete equality cases in the partition parametrization. -/
theorem specht_equality_iff (Λ : n.Partition) {H : Matrix (Fin n) (Fin n) ℂ}
    (ha : H.PosSemidef) :
    value (X Λ) H = H.permanent ↔ height Λ ≤ 1 ∨ H.IsDiag ∨ ∃ i, H i i = 0 := by
  constructor
  · intro he
    by_contra! h
    exact (specht_strict Λ (by omega) ha h.2.2 h.2.1).ne he
  rintro (hh | ho | ⟨i,hi⟩)
  · exact Spectral.one_row hh H
  · rw [X_char,value_rep]; exact diag_equal _ ho
  rw [X_char,value_rep]; exact equal_zero_diag _ ha hi

end OrdinaryLieb
