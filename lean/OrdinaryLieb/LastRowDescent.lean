module
public import OrdinaryLieb.StageAdvance

/-! Transfer a strict excess backwards one level at a time. This avoids
bookkeeping over a tree of elimination choices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical ComplexOrder
variable {l m n w : ℕ} {α : l.Partition} {μ : m.Partition} {ν Λ : n.Partition}
  {τ : (m+1).Partition}

def slice (w : ℕ) (μ : m.Partition) (Y : Finset ℤ) (ν : n.Partition) :=
  if Horizontal μ ν ∧ col ν w = col μ w then
    (-1:ℝ)^(n-m) * degree ν * Elim.Z (cs μ ν) Y else 0

def flow (w : ℕ) (μ : m.Partition) (Y : Finset ℤ) (v : n.Partition → ℝ) :=
  ∑ ν, slice w μ Y ν * v ν

theorem slice_step (a : Horizontal α μ) (r : Raise w μ τ) (hm : m<n) (ν : n.Partition) :
    (if Horizontal μ ν then (-1:ℝ)^(n-m) * degree ν * Elim.Z (cs μ ν) (cs α μ) else 0) =
    slice w μ (cs α μ) ν -
    ∑ y ∈ cs α μ, Elim.coeff (cs α μ) y (nextContent μ w) *
      slice w τ ((cs α μ).erase y) ν := by
  by_cases ht : Horizontal μ ν ∧ col ν w ≠ col μ w
  · obtain ⟨b,hb⟩ := ht
    have hc := r.extend b hb
    obtain ⟨hz,he⟩ := r.contents b hb
    simp only [slice,ite_eq_left b,hb,and_false,ite_false,ite_eq_left hc,zero_sub]
    rw [Elim.recursion (fun _ hj => fresh_allowed a b hj) hz,he,mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [show n-m=n-(m+1)+1 by omega,pow_succ]
    ring
  have hh : ¬(Horizontal τ ν ∧ col ν w = col τ w) := fun h => ht (r.restrict h.1 h.2)
  simp only [slice,ite_eq_right hh,mul_zero,sum_const_zero,sub_zero]
  by_cases hb : Horizontal μ ν
  · have he : col ν w = col μ w := by by_contra hn; exact ht ⟨hb,hn⟩
    rw [ite_eq_left hb,ite_eq_left (And.intro hb he)]
  rw [ite_eq_right hb,ite_eq_right (fun e => hb e.1)]

theorem flow_step {H : Matrix (Fin n) (Fin n) ℂ} (ha : H.PosSemidef)
    (hm : m<n) (k : l+n=m+m) (a : Horizontal α μ) (r : Raise w μ τ) :
    ∑ y ∈ cs α μ, Elim.coeff (cs α μ) y (nextContent μ w) *
        flow w τ ((cs α μ).erase y) (fun ν => excess H ν.conjugate) ≤
    flow w μ (cs α μ) (fun ν => excess H ν.conjugate) := by
  have he := last_row_test (show l ≤ m by omega) hm.le k hm a ha
  apply sub_nonneg.mp
  convert he using 1
  unfold flow
  simp only [mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun ν _ => ?_
  have hh := congrArg (· * excess H ν.conjugate) (slice_step a r hm ν)
  simpa only [ite_mul,zero_mul,sub_mul,sum_mul,mul_assoc] using hh.symm

theorem flow_end (w : ℕ) (Λ : n.Partition) (v : n.Partition → ℝ) :
    flow w Λ ∅ v = degree Λ * v Λ := by
  rw [flow,sum_eq_single_of_mem Λ (mem_univ _)]
  · have ht : Horizontal Λ Λ := horiz_columns.mpr fun _ => ⟨le_rfl, Nat.le_succ _⟩
    have hz : cs Λ Λ = ∅ := card_eq_zero.mp (by rw [ht.card,Nat.sub_self])
    rw [slice,ite_eq_left (And.intro ht rfl),hz,Elim.Z_empty,Nat.sub_self,pow_zero,one_mul,mul_one]
  intro ν _ hn
  have he : ¬ Horizontal Λ ν := fun h => hn (col_ext (h.equal_column rfl))
  rw [slice,ite_eq_right (fun h => he h.1),zero_mul]

theorem flow_pos {l m : ℕ} {α : l.Partition} {μ : m.Partition}
    {H : Matrix (Fin n) (Fin n) ℂ} (ha : H.PosSemidef) (hv : 0 < excess H Λ.conjugate)
    (d : Stage w μ Λ) (k : l+n=m+m) (a : Horizontal α μ) (h : col μ w = col α w) :
    0 < flow w μ (cs α μ) (fun ν => excess H ν.conjugate) := by
  by_cases hm : m=n
  · subst m
    have ht : cs α μ = ∅ := card_eq_zero.mp (by rw [a.card];omega)
    rw [ht,d.finish,flow_end]
    exact mul_pos (pos Λ) hv
  have hn : m<n := lt_of_le_of_ne d.le hm
  obtain ⟨τ,hr,ds⟩ := d.step hn
  apply lt_of_lt_of_le _ (flow_step ha hn k a hr)
  have hp (y) (hy : y ∈ cs α μ) (hs : y-1 ∉ cs α μ) :
      0 < Elim.coeff (cs α μ) y (nextContent μ w) *
        flow w τ ((cs α μ).erase y) (fun ν => excess H ν.conjugate) := by
    obtain ⟨η,hη,hc,hz⟩ := d.advance hn k a h hr hy hs
    rw [← hz]
    exact mul_pos (Elim.high (fun _ => d.above a h) hy hs) (flow_pos ha hv ds (by omega) hη hc)
  have hs : (cs α μ).Nonempty := card_pos.mp (by rw [a.card];omega)
  apply sum_pos'
  · intro y hy
    by_cases he : y-1 ∈ cs α μ
    · rw [Elim.coeff_zero he,zero_mul]
    exact (hp _ hy he).le
  exact ⟨_,min'_mem _ hs,hp _ (min'_mem _ hs) fun he => (sub_lt_self _ one_pos).not_ge
    (min'_le _ _ he)⟩
termination_by n-m

end OrdinaryLieb.Exchange
