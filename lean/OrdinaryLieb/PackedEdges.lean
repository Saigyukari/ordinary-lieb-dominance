module
public import OrdinaryLieb.Merge

/-! Ordered directed edges. After compression their nonzero support
is itself a matching, so at most floor(n/2) edges survive. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv Function Draw Energy
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {s : Finset (ι × ι)}

def edges (ι : Type) [Fintype ι] (k : ℕ) :=
  univ.filter fun f : Fin k → ι × ι => Pair (fun i => (f i).1) (fun i => (f i).2)
def off (ι : Type) [Fintype ι] [DecidableEq ι] :=
  univ.filter (fun p : ι × ι => p.1 ≠ p.2)

omit [DecidableEq ι] in
theorem valid_injective (f : Fin k → ι × ι) (hf : f ∈ edges ι k) : Injective f :=
  fun _ _ he => (mem_filter.mp hf).2.left (congrArg Prod.fst he)

omit [DecidableEq ι] in
theorem separate_ends (h : Sound (edges ι k) s) {x y : ι × ι} (hx : x ∈ s) (hy : y ∈ s)
    (he : x ≠ y) : x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ x.1 ≠ y.2 := by
  obtain ⟨f,hf,⟨i,rfl⟩,⟨j,rfl⟩⟩ := h x hx y hy he
  have hn : i ≠ j := fun e => he (congrArg f e)
  have hp := (mem_filter.mp hf).2
  exact ⟨hp.left.ne hn,hp.right.ne hn,hp.apart i j⟩

theorem edge_count (hs : s ⊆ off ι) (h : Sound (edges ι k) s) :
    s.card ≤ Fintype.card ι / 2 := by
  have ha : Set.InjOn Prod.fst s :=
    fun _ hx _ hy he => Classical.byContradiction fun hn => (separate_ends h hx hy hn).1 he
  have hb : Set.InjOn Prod.snd s :=
    fun _ hx _ hy he => Classical.byContradiction fun hn => (separate_ends h hx hy hn).2.1 he
  have hd : Disjoint (s.image Prod.fst) (s.image Prod.snd) := by
    rw [disjoint_left]
    intro i h₁ h₂
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,hy,he⟩ := mem_image.mp h₂
    by_cases hn : x = y
    · subst y; exact (mem_filter.mp (hs hx)).2 he.symm
    exact (separate_ends h hx hy hn).2.2 he.symm
  have ht := card_le_univ (s.image Prod.fst ∪ s.image Prod.snd)
  rw [card_union_of_disjoint hd,card_image_of_injOn ha,card_image_of_injOn hb] at ht
  omega

def charge (A : Matrix ι ι ℂ) (p : ι × ι) : ℝ :=
  if p.1 = p.2 then 0 else ‖A p.1 p.2‖^2

def cost (A : Matrix ι ι ℂ) := ∑ p, charge A p

theorem cost_nonneg (A : Matrix ι ι ℂ) : 0 ≤ cost A := by
  exact sum_nonneg fun _ _ => by unfold charge; split <;> positivity

theorem edge_bound (A : Matrix ι ι ℂ) (hk : k ≤ Fintype.card ι / 2) :
    ∑ f ∈ edges ι k, wt (charge A) f ≤ matchRatio (Fintype.card ι) k * cost A ^ k := by
  refine compress _ valid_injective hk (off ι) (fun _ => edge_count)
    (fun _ => by unfold charge; split <;> positivity) ?_
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,fun he =>
    (active_mem.mp hx) (by simp [charge,he])⟩

theorem mass_total (A : Matrix ι ι ℂ) (k : ℕ) :
    (∑ r : Fin k → ι, mass r (front A r)) = ∑ f ∈ edges ι k, wt (charge A) f := by
  rw [edges,sum_filter,← Equiv.sum_comp
    (arrowProdEquivProdArrow (Fin k) (fun _ => ι) (fun _ => ι)).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun g _ => ?_
  change (if Pair r g then ‖front A r g‖^2 else 0) =
    if Pair r g then wt (charge A) (fun i => (r i,g i)) else 0
  by_cases h : Pair r g
  · rw [ite_eq_left h,ite_eq_left h,front,norm_prod,← prod_pow]
    exact prod_congr rfl fun i _ => (ite_eq_right (h.apart i i)).symm
  simp [h]

end OrdinaryLieb.Walk
