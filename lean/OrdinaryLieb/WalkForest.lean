module
public import OrdinaryLieb.WalkChain

/-! Keep all partial paths, one per root. They are vertex disjoint
by construction, regardless of the order in which they are extended. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv Function
variable {C ι : Type} {r g : C → ι} {t : C → List ι} {s : Finset ι}

structure Forest (r g : C → ι) (t : C → List ι) (s : Finset ι) : Prop where
  simple : ∀ c, (r c :: t c).Nodup
  pos : ∀ c, 1 ≤ (t c).length
  endpt : ∀ c, last (r c) (t c) = g c
  sep : ∀ i j, i ≠ j → ∀ x ∈ r i :: t i, x ∉ r j :: t j
  fresh : ∀ q ∈ s, ∀ c, q ∉ r c :: t c

theorem Forest.no_loop (h : Forest r g t s) (c : C) {q : ι} (hq : q ∈ s) :
    g c ≠ q := by
  rw [← h.endpt]
  exact fun he => h.fresh _ hq _ (he ▸ last_mem _ _)

variable [DecidableEq ι] [DecidableEq C]

def more (t : C → List ι) (c : C) (q : ι) := update t c (t c ++ [q])

theorem Forest.advance (h : Forest r g t s) (c : C) {q : ι} (hq : q ∈ s) :
    Forest r (update g c q) (more t c q) (s.erase q) := by
  have he (i : C) (x : ι) : x ∈ r i :: more t c q i ↔
      x ∈ r i :: t i ∨ (i = c ∧ x = q) := by
    by_cases hi : i = c
    · simp [more,hi,or_assoc]
    simp [more,hi]
  constructor
  · intro i
    by_cases hi : i = c
    · subst i
      rw [more,update_self,← List.cons_append,List.nodup_append]
      refine ⟨h.simple _,by simp,?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact fun e => h.fresh q hq c (e ▸ hx)
    · simpa [more,hi] using h.simple i
  · intro i
    by_cases hi : i = c
    · simp [more,hi]
    simpa [more,hi] using h.pos i
  · intro i
    by_cases hi : i = c <;> simp [more,hi,h.endpt]
  · intro i j hij x hx hy
    rcases (he _ _).mp hx with ha|⟨hi,rfl⟩ <;> rcases (he _ _).mp hy with hb|⟨hj,hb⟩
    · exact h.sep _ _ hij _ ha hb
    · exact h.fresh _ hq _ (hb ▸ ha)
    · exact h.fresh _ hq _ hb
    · exact hij (hi.trans hj.symm)
  · intro x hx i hi
    rcases (he _ _).mp hi with ha|ha
    · exact h.fresh _ (mem_erase.mp hx).2 _ ha
    · exact (mem_erase.mp hx).1 ha.2

variable [Fintype C] [Fintype ι]

omit [DecidableEq C] in
theorem Pair.start (h : Pair r g) : Forest r g (fun i => [g i]) (pool r g) := by
  refine ⟨fun i => by simp [h.apart],fun _ => by simp,fun _ => by simp [last],?_,?_⟩
  · intro i j hij x hx hy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with he|he
    · exact hij (h.left he)
    · exact h.apart _ _ he
    · exact h.apart _ _ he.symm
    · exact hij (h.right he)
  · intro q hq i
    obtain ⟨hr,hg⟩ := mem_pool.mp hq
    simp [hr,hg]

def paths (A : Matrix ι ι ℂ) (r : C → ι) (t : C → List ι) :=
  ∏ c, chain A (r c) (t c)

omit [DecidableEq ι] [Fintype ι] in
theorem Forest.paths_more (h : Forest r g t s) (A : Matrix ι ι ℂ) (c : C) (q : ι) :
    paths A r (more t c q) = paths A r t * A (g c) q := by
  unfold paths
  rw [← prod_erase_mul _ _ (mem_univ c),← prod_erase_mul univ
    (fun i => chain A (r i) (t i)) (mem_univ c),mul_assoc]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [more,(mem_erase.mp hi).1]
  · rw [more,update_self,chain_add,h.endpt]

end OrdinaryLieb.Walk
