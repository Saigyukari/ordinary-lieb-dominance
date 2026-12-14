module
public import OrdinaryLieb.RaiseColumn

/-! Every nonzero deletion leads to another legal pair of strips. The
positive residue identity supplies the first intermediate shape. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n w : ℕ} {α : l.Partition} {μ : m.Partition} {ν Λ : n.Partition}
  {β : (l+1).Partition} {τ : (m+1).Partition} {y : ℤ}

theorem Horizontal.first_exists (a : Horizontal α μ) (k : l+1 ≤ m) (hy : y ∈ cs α μ)
    (hs : y-1 ∉ cs α μ) : ∃ β ∈ firsts α μ, entry α β = y := by
  have hp := Elim.residue_pos hs
  rw [← first_residue k a hy] at hp
  by_contra! h
  exact hp.ne' (sum_eq_zero fun β hb => ite_eq_right (h β hb))

theorem Horizontal.equal_column (a : Horizontal α μ) (h : m=l) (i : ℕ) : col μ i = col α i := by
  have hc : cs α μ = ∅ := card_eq_zero.mp (by rw [a.card,h,Nat.sub_self])
  have hi := a.profile i
  by_contra hn
  have hh := (a.contents (z := nextContent α i)).mpr ⟨i,by omega,rfl⟩
  rw [hc] at hh
  exact notMem_empty _ hh

theorem raised_skew {β : l.Partition} {η : (l+1).Partition}
    (a : Horizontal β μ) (he : col μ w = col β w)
    (u : Raise w μ τ) (v : Raise w β η) :
    Horizontal η τ ∧ col τ w = col η w ∧ cs η τ = cs β μ := by
  have hh : col τ w = col η w := by rw [u.atCol,v.atCol,he]
  have b : Horizontal η τ := by
    refine horiz_columns.mpr fun i => ?_
    by_cases hi : i=w
    · subst i;rw [hh];omega
    rw [u.away i hi,v.away i hi]
    exact a.profile i
  refine ⟨b,hh,?_⟩
  ext z
  rw [b.contents,a.contents]
  apply exists_congr
  intro i
  by_cases hi : i=w
  · subst i;rw [hh,he];omega
  rw [u.away _ hi,v.away _ hi,nextContent,nextContent,v.away _ hi]

theorem Stage.advance (d : Stage w μ Λ) (hm : m<n) (k : l+n=m+m)
    (a : Horizontal α μ) (he : col μ w = col α w) (r : Raise w μ τ)
    (hy : y ∈ cs α μ) (hs : y-1 ∉ cs α μ) :
    ∃ η : (l+2).Partition, Horizontal η τ ∧ col τ w = col η w ∧ cs η τ = (cs α μ).erase y := by
  obtain ⟨β,hb,rfl⟩ := a.first_exists (by omega) hy hs
  rw [(a.first hb).2]
  obtain ⟨hl,hr⟩ := first_iff.mp hb
  have b := (a.shorten hl hr).2
  have ht : col μ w = col β w := le_antisymm (he ▸ col_le_iff.mp hl w) (col_le_iff.mp hr w)
  have hw : width β ≤ w+1 := le_trans (le_iff_forall_rowLen_le.mp hr _) d.bounded
  have hh (i) (hi : i < w) : col β w < col β i := by
    rw [← ht]
    have h1 := d.atCol
    have h2 := col_anti Λ hi.le
    have h3 := d.away _ hi.ne
    have h4 := b.profile i
    by_cases hc : m=l+1
    · rw [← b.equal_column hc];omega
    omega
  obtain ⟨η,hη⟩ := raise_exists hw hh
  exact ⟨η,raised_skew b ht r hη⟩

end OrdinaryLieb.Exchange
