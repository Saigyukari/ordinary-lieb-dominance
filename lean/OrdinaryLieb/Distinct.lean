module
public import OrdinaryLieb.WalkAverage

/-! Weighted sampling without replacement. On a set of size at most d,
the probability that k independent draws are distinct is at most the
one for the uniform distribution on d points. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Draw
open Finset Function Equiv
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ι} {k : ℕ}
  {w : ι → ℝ} {f : Fin k → ι}

def samples (s : Finset ι) (k : ℕ) :=
  univ.filter (fun f : Fin k → ι => Injective f ∧ ∀ i, f i ∈ s)

def wt (w : ι → ℝ) (f : Fin k → ι) := ∏ i, w (f i)
def total (s : Finset ι) (w : ι → ℝ) (k : ℕ) := ∑ f ∈ samples s k, wt w f

@[simp] theorem mem : f ∈ samples s k ↔ Injective f ∧ ∀ i, f i ∈ s := by simp [samples]

omit [Fintype ι] [DecidableEq ι] in
theorem wt_nonneg (hw : ∀ i, 0 ≤ w i) (f : Fin k → ι) : 0 ≤ wt w f :=
  prod_nonneg fun _ _ => hw _

theorem total_nonneg (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (k : ℕ) : 0 ≤ total s w k :=
  sum_nonneg fun _ _ => wt_nonneg hw _

theorem image_sub (h : f ∈ samples s k) : univ.image f ⊆ s := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (mem.mp h).2 j

theorem unused (h : f ∈ samples s k) : (s \ univ.image f).card = s.card-k := by
  rw [card_sdiff_of_subset (image_sub h),card_image_of_injective _ (mem.mp h).1,
    card_univ,Fintype.card_fin]

theorem cons_mem {x : ι} : Fin.cons x f ∈ samples s (k+1) ↔
    f ∈ samples s k ∧ x ∈ s \ univ.image f := by
  rw [mem,mem,Fin.cons_injective_iff,Fin.forall_fin_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mem_sdiff,mem_image,mem_univ,true_and,Set.mem_range]
  tauto

theorem sum_next {R : Type*} [AddCommMonoid R] (s : Finset ι)
    (F : (Fin (k+1) → ι) → R) :
    ∑ f ∈ samples s (k+1), F f =
      ∑ f ∈ samples s k, ∑ x ∈ s \ univ.image f, F (Fin.cons x f) := by
  rw [sum_sigma' (samples s k) (fun f => s \ univ.image f)]
  symm
  refine sum_bij' (fun p _ => Fin.cons p.2 p.1) (fun f _ => ⟨Fin.tail f,f 0⟩) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · exact fun _ hp => cons_mem.mpr (mem_sigma.mp hp)
  · exact fun f hf => mem_sigma.mpr (cons_mem.mp (by simpa using hf))
  · rintro ⟨f,x⟩ _
    simp
  · exact fun f _ => Fin.cons_self_tail f

omit [Fintype ι] [DecidableEq ι] in
theorem cons_wt (w : ι → ℝ) (f : Fin k → ι) (x : ι) :
    wt w (Fin.cons x f) = w x * wt w f := by
  rw [wt,Fin.prod_univ_succ]
  simp [wt]

def used (s : Finset ι) (w : ι → ℝ) (i : Fin k) :=
  ∑ f ∈ samples s k, w (f i) * wt w f

theorem split (s : Finset ι) (w : ι → ℝ) (k : ℕ) :
    (∑ x ∈ s, w x) * total s w k = total s w (k+1) + ∑ i : Fin k, used s w i := by
  rw [total,total,sum_next,mul_sum]
  unfold used
  rw [sum_comm (s := univ),← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  rw [← sum_sdiff (image_sub hf),sum_image (mem.mp hf).1.injOn,add_mul,sum_mul,sum_mul]
  simp_rw [cons_wt]

end OrdinaryLieb.Draw
