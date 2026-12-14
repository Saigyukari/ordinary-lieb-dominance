module
public import OrdinaryLieb.ResolvedBlocks

/-! Evaluation of a matched swap on two Pieri strips. The recurrence is
first derived for a legal last box, then extended to arbitrary order. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}

theorem fresh_allowed (a : Horizontal α μ) (b : Horizontal μ ν)
    {w : ℤ} (hw : w ∈ cs μ ν) : w ∉ Elim.tips (cs α μ) := by
  rw [Elim.allowed_iff]
  intro hw'
  obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨s,t⟩,ht,he⟩ := mem_image.mp hw'
  have h1 : i = (ofPartition μ).colLen j := (b.cols hj).1
  have h2 : s+1 = (ofPartition μ).colLen t := (a.cols ht).2
  rw [cellContent_def,cellContent_def] at he
  simp only at he
  have hjt : t < j := by
    by_contra! h
    have := (ofPartition μ).colLen_anti _ _ h
    omega
  have h3 := (ofPartition μ).colLen_anti _ _ hjt.le
  have h4 : s = (ofPartition α).colLen t := (a.cols ht).1
  refine mem_image.mpr ⟨(s,j),?_,by rw [cellContent_def,cellContent_def];simp only;omega⟩
  have h5 := (ofPartition α).colLen_anti _ _ hjt.le
  simp only [skew,mem_sdiff,mem_cells,mem_iff_lt_colLen]
  omega

namespace Duo
variable {ν : (n+1).Partition} {β : (l+1).Partition} {ξ : n.Partition}
variable (d : Duo α μ ν) (h : m ≤ n)

theorem resolved_balance (hb : β ∈ firsts α μ) (ht : ξ ∈ lasts μ ν) :
    ((entry ξ ν:ℝ)+1-entry α β)*d.resolved h β ξ 1 =
      (m-l:ℝ)*firstMass (d.gap h) α μ β * lastMass h μ ν ξ *
        ((d.shorter hb ht h).overlap + d.overlap) := by
  have he := d.resolved_last h β ξ
  have hs : (n:ℝ)+1-m = m-(l:ℝ) := by
    have hx : (l:ℝ)+(n+1:ℝ)=m+(m:ℝ) := by exact_mod_cast d.size
    linarith
  rw [J,Z,sum_split d.hi,sum_split d.lo (fun i => T (Fin.last n) (i.castLE d.hi)),
    map_add,map_add,d.resolved_fresh h,d.resolved_old h _ _ hb ht] at he
  have hu := d.resolved_init h β ξ
  change d.resolved h β ξ (∑ j : Fin l, T (Fin.last n) ((j.castLE d.lo).castLE d.hi)) = _ at hu
  rw [hu,hs,c_entry,c_entry] at he
  linarith only [he]

end Duo

theorem matched_swap {l n : ℕ} {α : l.Partition} {ν : n.Partition} (d : Duo α μ ν) : d.overlap = Elim.Z (cs μ ν) (cs α μ) := by
  by_cases he : m = n
  · subst n
    have ht : l = m := by have := d.size; omega
    subst l
    have hx : cs μ ν = ∅ := card_eq_zero.mp (by rw [d.fresh.card,Nat.sub_self])
    rw [Duo.overlap,blockSwap_empty,observeLine_one d.line.pos_reg,hx,Elim.Z_empty]
  match n with
  | 0 => have := d.hi;omega
  | n+1 =>
    have h : m ≤ n := by have := d.hi; omega
    obtain ⟨ξ,ht,hr⟩ := last_positive h d.fresh
    have hz := (d.fresh.last ht).1
    rw [Elim.recursion (fun _ hw => fresh_allowed d.old d.fresh hw) hz]
    refine Elim.solve (d.gap h) d.old (fresh_allowed d.old d.fresh hz) hr
      (d.resolved_sum h ξ) (fun β _ => d.resolved_zero h β ξ) ?_
    intro β hb
    rw [d.resolved_balance h hb ht,matched_swap (d.shorter hb ht h),
      (d.fresh.last ht).2,(d.old.first hb).2]
termination_by n

end OrdinaryLieb.Exchange
