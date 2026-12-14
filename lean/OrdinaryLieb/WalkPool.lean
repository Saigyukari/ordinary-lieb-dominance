module
public import OrdinaryLieb.Walk

/-! An admissible configuration has disjoint injective roots and endpoints.
The pool may be any subset of the labels free of both. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Equiv Matrix Function
open scoped Classical
variable {C ι : Type} {r g : C → ι} {q : ι} {s : Finset ι}

structure Pair (r g : C → ι) : Prop where
  left : Injective r
  right : Injective g
  apart : ∀ i j, r i ≠ g j

variable [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

def spare (C ι : Type) [Fintype C] [Fintype ι] := Fintype.card ι - 2*Fintype.card C
def pool (r g : C → ι) := (univ.image r ∪ univ.image g)ᶜ

omit [DecidableEq C] in
theorem mem_pool : q ∈ pool r g ↔ (∀ c, q ≠ r c) ∧ (∀ c, q ≠ g c) := by
  simp [pool,eq_comm]

omit [DecidableEq C] in
theorem Pair.pool_size (h : Pair r g) : (pool r g).card = spare C ι := by
  have he : Disjoint (univ.image r) (univ.image g) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact h.apart _ _ hj.symm
  rw [pool,card_compl,card_union_of_disjoint he,card_image_of_injective _ h.left,
    card_image_of_injective _ h.right,card_univ,spare,two_mul]

theorem Pair.advance (h : Pair r g) (c : C) (hq : q ∈ pool r g) :
    Pair r (update g c q) := by
  obtain ⟨hr,hg⟩ := mem_pool.mp hq
  refine ⟨h.left,?_,?_⟩
  · intro i j he
    by_cases hi : i = c <;> by_cases hj : j = c
    · exact hi.trans hj.symm
    · simp [hi,hj,hg] at he
    · simp [hi,hj,(hg i).symm] at he
    · simp [hi,hj,h.right.eq_iff] at he
      exact he
  · intro i j
    by_cases hj : j = c
    · simp [hj,(hr i).symm]
    simp [hj,h.apart]

theorem pool_erase (hs : s ⊆ pool r g) (c : C) (q : ι) :
    s.erase q ⊆ pool r (update g c q) := by
  intro i hi
  obtain ⟨hn,hi⟩ := mem_erase.mp hi
  obtain ⟨ha,hb⟩ := mem_pool.mp (hs hi)
  refine mem_pool.mpr ⟨ha,fun j => ?_⟩
  by_cases hj : j = c <;> simp [hj,hb,hn]

omit [Fintype C] [DecidableEq C] [Fintype ι] in
theorem sum_marked {R : Type*} [AddCommMonoid R] (s : Finset ι) (f : Finset ι → ι → R) :
    ∑ t ∈ s.powerset, ∑ q ∈ t, f t q =
      ∑ q ∈ s, ∑ t ∈ (s.erase q).powerset, f (insert q t) q := by
  rw [sum_sigma' _ (fun t => t) f,sum_sigma' _ (fun q => (s.erase q).powerset)]
  refine sum_bij' (fun z _ => ⟨z.2,z.1.erase z.2⟩) (fun z _ => ⟨insert z.1 z.2,z.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t,q⟩ ht
    obtain ⟨hs,hq⟩ := mem_sigma.mp ht
    exact mem_sigma.mpr ⟨mem_powerset.mp hs hq,mem_powerset.mpr
      (erase_subset_erase _ (mem_powerset.mp hs))⟩
  · rintro ⟨q,t⟩ ht
    obtain ⟨hq,hs⟩ := mem_sigma.mp ht
    exact mem_sigma.mpr ⟨mem_powerset.mpr
      (insert_subset hq ((mem_powerset.mp hs).trans (erase_subset _ _))),mem_insert_self ..⟩
  · rintro ⟨t,q⟩ ht
    have hq : q ∈ t := (mem_sigma.mp ht).2
    simp [hq]
  · rintro ⟨q,t⟩ ht
    have hn : q ∉ t := fun h => notMem_erase _ _
      ((mem_powerset.mp (mem_sigma.mp ht).2) h)
    simp [hn]
  · rintro ⟨t,q⟩ ht
    have hq : q ∈ t := (mem_sigma.mp ht).2
    simp [hq]

end OrdinaryLieb.Walk
