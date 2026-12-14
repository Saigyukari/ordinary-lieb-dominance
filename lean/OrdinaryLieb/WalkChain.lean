module
public import OrdinaryLieb.WalkBound
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! An open chain of distinct labels becomes a cycle when the last
label is sent back to the first. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Matrix Equiv
variable {ι : Type} {r q : ι} {l : List ι}

def last (r : ι) (l : List ι) := l.getLast?.getD r
def chain (A : Matrix ι ι ℂ) : ι → List ι → ℂ
  | _, [] => 1
  | x, y::t => A x y * chain A y t

@[simp] theorem last_cons (x y : ι) (l : List ι) : last x (y::l) = last y l := by
  simp [last,List.getLast?_cons]

@[simp] theorem last_add (x y : ι) (l : List ι) : last x (l++[y]) = y := by simp [last]

theorem last_mem (x : ι) (l : List ι) : last x l ∈ x::l := by
  induction l generalizing x with
  | nil => simp [last]
  | cons y l ih => rw [last_cons]; exact List.mem_cons_of_mem _ (ih y)

theorem chain_add (A : Matrix ι ι ℂ) (r q : ι) (l : List ι) :
    chain A r (l++[q]) = chain A r l * A (last r l) q := by
  induction l generalizing r with
  | nil => simp [chain,last]
  | cons y l ih => simp [chain,ih,mul_assoc]

variable [DecidableEq ι]

theorem chain_open (A : Matrix ι ι ℂ) (z : ι) (h : (r::l).Nodup) :
    (∏ i ∈ (r::l).toFinset,
      A i (if (r::l).formPerm i = r then z else (r::l).formPerm i)) =
      chain A r l * A (last r l) z := by
  induction l generalizing r with
  | nil => simp [chain,last]
  | cons q l ih =>
    obtain ⟨hr,ht⟩ := List.nodup_cons.mp h
    have hq : q ≠ r := fun e => hr (e ▸ List.mem_cons_self ..)
    rw [List.toFinset_cons,prod_insert (by simpa using hr),List.formPerm_apply_head _ _ _ h,
      ite_eq_right hq,chain,last_cons,mul_assoc,← ih ht]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hh : (q::l).formPerm i ≠ r := fun e =>
      hr (e ▸ List.formPerm_apply_mem_of_mem (List.mem_toFinset.mp hi))
    rw [List.formPerm_cons_cons,Perm.mul_apply]
    by_cases he : (q::l).formPerm i = q
    · rw [he,swap_apply_right,ite_eq_left rfl,ite_eq_left rfl]
    · rw [swap_apply_of_ne_of_ne hh he,ite_eq_right hh,ite_eq_right he]

theorem chain_cycle (A : Matrix ι ι ℂ) (h : (r::l).Nodup) :
    (∏ i ∈ (r::l).toFinset, A i ((r::l).formPerm i)) =
      chain A r l * A (last r l) r := by
  rw [← chain_open A r h]
  exact prod_congr rfl fun _ _ => by split <;> simp_all

end OrdinaryLieb.Walk
