module
public import OrdinaryLieb.WalkForest
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-! Close a forest into a permutation of the prescribed type. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv Function
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C]
  {r g : C → ι} {t : C → List ι} {s : Finset ι}

def turn (r : C → ι) (t : C → List ι) (c : C) := (r c :: t c).formPerm

def front (A : Matrix ι ι ℂ) (r g : C → ι) := ∏ c, A (r c) (g c)
def back (A : Matrix ι ι ℂ) (r g : C → ι) := ∏ c, A (g c) (r c)

omit [Fintype C] in
theorem Forest.support (h : Forest r g t s) (c : C) :
    (turn r t c).supportFinset = (r c :: t c).toFinset := by
  refine List.supportFinset_formPerm_of_nodup _ (h.simple c) (fun x he => ?_)
  have hi := congrArg List.length he
  have := h.pos c
  simp at hi
  simp [hi] at this

omit [Fintype C] in
theorem Forest.ct (h : Forest r g t s) (c : C) :
    (turn r t c).cycleType = {(t c).length+1} := by
  have hc : (turn r t c).IsCycle := List.isCycle_formPerm (h.simple c)
    (by simpa using h.pos c)
  rw [hc.cycleType,h.support,List.toFinset_card_of_nodup (h.simple c),List.length_cons]

theorem Forest.separate (h : Forest r g t s) :
    (↑(univ : Finset C) : Set C).Pairwise (fun i j => (turn r t i).Disjoint (turn r t j)) := by
  intro i _ j _ hij
  rw [Perm.disjoint_iff_disjoint_supportFinset,h.support,h.support,disjoint_left]
  exact fun x hx hy => h.sep i j hij x (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)

theorem closed_product {k : C → Perm ι}
    (h : (↑(univ : Finset C) : Set C).Pairwise (fun i j => (k i).Disjoint (k j)))
    (A : Matrix ι ι ℂ) (ha : ∀ i, A i i = 1) :
    let σ := univ.noncommProd k (fun _ hi _ hj hn => (h hi hj hn).commute)
    word A σ⁻¹ = ∏ c, ∏ i ∈ (k c).supportFinset, A i (k c i) := by
  classical
  intro σ
  have he : word A σ⁻¹ = ∏ i, A i (σ i) := by
    symm
    exact Fintype.prod_equiv σ _ _ fun i => by simp
  have hh : Set.PairwiseDisjoint (↑(univ : Finset C)) (fun i => (k i).supportFinset) :=
    fun _ hi _ hj hn => Perm.disjoint_iff_disjoint_supportFinset.mp (h hi hj hn)
  rw [he,← prod_subset (subset_univ σ.supportFinset) (fun i _ hi =>
    by rw [show σ i = i from not_ne_iff.mp (mt Perm.mem_supportFinset_iff.mpr hi),ha]),
    show σ.supportFinset = _ from Perm.supportFinset_noncommProd h,prod_biUnion hh]
  refine prod_congr rfl fun c hc => prod_congr rfl fun i hi => ?_
  congr 1
  unfold σ
  rw [← mul_noncommProd_erase _ hc k (fun _ hi _ hj hn => (h hi hj hn).commute),Perm.mul_apply]
  congr 1
  by_contra hn
  obtain ⟨d,hd,hi'⟩ := Perm.mem_supportFinset_of_mem_noncommProd_supportFinset
    (Perm.mem_supportFinset_iff.mpr hn)
  exact disjoint_left.mp (hh hc (mem_univ _) (mem_erase.mp hd).1.symm) hi hi'

theorem Forest.finish (h : Forest r g t s) :
    ∃ σ : Perm ι, σ.cycleType = ∑ i, ({(t i).length+1} : Multiset ℕ) ∧
      ∀ A : Matrix ι ι ℂ, (∀ i, A i i = 1) →
      word A σ = paths A r t * back A r g := by
  refine ⟨(univ.noncommProd (turn r t) (fun _ hi _ hj hn => (h.separate hi hj hn).commute))⁻¹,?_,?_⟩
  · rw [Perm.cycleType_inv,Perm.Disjoint.cycleType_noncommProd h.separate]
    exact sum_congr rfl fun i _ => h.ct i
  · intro A ha
    rw [closed_product h.separate A ha,paths,back,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [h.support,turn,chain_cycle A (h.simple i),h.endpt]

end OrdinaryLieb.Walk
