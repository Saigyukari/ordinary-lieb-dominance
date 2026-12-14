module
public import OrdinaryLieb.SlotSplit

/-! Deletion of the last letter of a tensor permutation, with the two
cases of a fixed letter and a swap into the preceding block. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

abbrev push (i : Words n D) (a : D) : Words (n+1) D := Fin.snoc i a
@[simp] theorem push_in (i : Words n D) (a : D) (j : Fin n) :
    push i a j.castSucc = i j := Fin.snoc_castSucc (α:=fun _ => D) a i j
@[simp] theorem push_out (i : Words n D) (a : D) :
    push i a (Fin.last n) = a := Fin.snoc_last (α:=fun _ => D) a i

theorem push_ext {α : Type*} {u v : Words (n+1) D → α}
    (h : ∀ i a, u (push i a) = v (push i a)) : u = v := by
  funext w
  obtain ⟨⟨a,i⟩,rfl⟩ := (Fin.snocEquiv (n:=n) fun _ => D).surjective w
  exact h i a

theorem push_inj {i j : Words n D} {a b : D} : push i a = push j b ↔ i=j ∧ a=b := by
  constructor
  · intro h
    exact ⟨funext fun t => by simpa only [push_in] using congrFun h t.castSucc,
      by simpa only [push_out] using congrFun h (Fin.last n)⟩
  rintro ⟨rfl,rfl⟩
  rfl

def jump (i : Fin n) : SG (n+1) := swap (Fin.last n) i.castSucc
@[simp] theorem jump_last (i : Fin n) : jump i (Fin.last n) = i.castSucc := swap_apply_left _ _
@[simp] theorem jump_i (i : Fin n) : jump i i.castSucc = Fin.last n := swap_apply_right _ _
@[simp] theorem jump_sq (i : Fin n) : jump i * jump i = 1 := swap_mul_self _ _

theorem push_jump (w : Words n D) (a : D) (i : Fin n) :
    push w a ∘ jump i = push (Function.update w i a) (w i) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j =>
    by_cases h : j=i
    · subst j;simp
    rw [Function.comp_apply,jump,swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
      (Fin.castSucc_injective _ |>.ne h),push_in,push_in,Function.update_of_ne h]

theorem push_extend (w : Words n D) (a : D) (g : SG n) :
    push w a ∘ extend (Nat.le_succ n) g = push (w ∘ g) a := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [Function.comp_apply,ext_last,push_out,push_out]
  | cast j =>
    have he : extend (Nat.le_succ n) g j.castSucc = (g j).castSucc := extend_in _ _ _
    rw [Function.comp_apply,he,push_in,push_in];rfl

theorem perm_cases (g : SG (n+1)) :
    (∃ a, g = extend (Nat.le_succ n) a) ∨
    ∃ i : Fin n, ∃ a, g = jump i * extend (Nat.le_succ n) a := by
  by_cases h : g (Fin.last n) = Fin.last n
  · obtain ⟨a,ha⟩ := exists_parent_perm h
    exact .inl ⟨a,ha.symm⟩
  have hi : (g (Fin.last n)).val < n := by
    simp only [Fin.ext_iff,Fin.val_last] at h
    omega
  let i := (⟨_,hi⟩:Fin n)
  have e : g (Fin.last n) = i.castSucc := rfl
  obtain ⟨a,ha⟩ := exists_parent_perm (g:=jump i*g) (by rw [Perm.mul_apply,e,jump_i])
  exact .inr ⟨i,a,by rw [ha,← mul_assoc,jump_sq,one_mul]⟩

theorem J_jumps (n : ℕ) : J n = ∑ i : Fin n, U (jump i) := by
  rw [Exchange.J,Exchange.Z,Fin.sum_univ_castSucc,T_diag,add_zero]
  exact sum_congr rfl fun i _ => T_swap (Fin.castSucc_ne_last i).symm

variable [Fintype D]
theorem sum_push {M : Type*} [AddCommMonoid M] (f : Words (n+1) D → M) :
    ∑ i, f i = ∑ i : Words n D, ∑ a, f (push i a) := by
  rw [← (Fin.snocEquiv (n:=n) fun _ => D).sum_comp f,Fintype.sum_prod_type,sum_comm]
  rfl

variable [DecidableEq D]
theorem run_next (x : A n) (w : Ket (n+1) D) (i : Words n D) (a : D) :
    run (nextAlg x) w (push i a) = run x (fun j => w (push j a)) i := by
  simpa only [push,Fin.snoc_eq_append] using run_incl x w i (Fin.cons a Fin.elim0)

theorem ptr_fixed (g : SG n) (i j : Words n D) :
    ∑ a, act D (nextAlg (U g)) (push i a) (push j a) =
      (Fintype.card D : ℂ) * act D (U g) i j := by
  simp only [nextAlg,incl_U,act_U,push_extend,push_inj,and_true,sum_const,card_univ,nsmul_eq_mul]

theorem ptr_jump (g : SG n) (i j : Words n D) (p : Fin n) :
    ∑ a, act D (U (jump p) * nextAlg (U g)) (push i a) (push j a) = act D (U g) i j := by
  rw [sum_eq_single_of_mem (i p) (mem_univ _)]
  · rw [nextAlg,incl_U,← map_mul,act_U,show push i (i p) ∘ ⇑(jump p * extend (Nat.le_succ n) g) =
      (push i (i p) ∘ jump p) ∘ extend (Nat.le_succ n) g from rfl,push_jump,
      Function.update_eq_self,push_extend,act_U]
    simp only [push_inj,and_true]
  intro a _ ha
  rw [nextAlg,incl_U,← map_mul,act_U,ite_eq_right]
  intro he
  exact ha (by simpa only [Function.comp_apply,Perm.mul_apply,ext_last,jump_last,push_in,push_out]
    using (congrFun he (Fin.last n)).symm)

end OrdinaryLieb.Slots
