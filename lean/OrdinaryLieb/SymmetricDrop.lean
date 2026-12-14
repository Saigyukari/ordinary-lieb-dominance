module
public import OrdinaryLieb.LastRow
public import OrdinaryLieb.Forgetting

/-! Deleting the last label from the trace of a symmetric block.
An exchange into the preceding block cannot return the last label. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {l m n : ℕ}

theorem sym_segment (k : l ≤ m) (h : m ≤ n) :
    incl h (symmOn (unseen k)) = symmOn (segment k h) := by
  have he : symmOn (segment k h) * incl h (symmOn (unseen k)) = incl h (symmOn (unseen k)) := by
    apply sym_fix_left
    intro g hg
    obtain ⟨v,hv,rfl⟩ := inside_segment k h hg
    rw [← incl_U,← map_mul,sym_left hv]
  exact he.symm.trans (incl_sym_fix' _ _ fun _ hv => sym_right (extend_inside k h hv))

theorem sym_erase (h : m ≤ n) :
    symmOn ((unseen (h.trans (Nat.le_succ n))).erase (Fin.last n)) =
      nextAlg (symmOn (unseen h)) := by
  rw [nextAlg,sym_segment]
  congr 1
  ext i
  simp only [mem_segment,mem_erase,mem_unseen,ne_eq,Fin.ext_iff,Fin.val_last]
  omega

theorem reg_sym_step (h : m ≤ n) (x : A n) :
    ((n-m:ℕ)+1:ℝ) * reg (symmOn (unseen (h.trans (Nat.le_succ n))) * nextAlg x) =
    reg (symmOn (unseen h) * x) := by
  let k := h.trans (Nat.le_succ n)
  let b := Fin.last n
  have hb : b ∈ unseen k := (mem_unseen _ _).mpr h
  have he := insert_sum (x := symmOn ((unseen k).erase b)) hb (fun _ hg => sym_left hg)
  rw [sym_subset' (erase_subset _ _),card_unseen,show n+1-m=n-m+1 by omega,
    Nat.cast_add,Nat.cast_one,show symmOn ((unseen k).erase b) = _ from sym_erase h] at he
  change _ * reg (symmOn (unseen k)*nextAlg x) = _
  rw [← smul_eq_mul,← map_smul,← smul_mul_assoc,← he,mul_assoc,← map_mul,sum_mul,map_sum,
    sum_eq_single_of_mem b hb]
  · rw [show swap b b = (1:SG (n+1)) from swap_self _,map_one,one_mul,nextAlg,reg_incl]
  intro j _ hn
  rw [reg_comm]
  apply reg_moving
  exact (show swap b j b ≠ b by rw [swap_apply_left];exact hn)

theorem reg_cross_field (k : m ≤ n+1) {j : Fin (n+1)} (hj : j.val < m)
    (hb : m≤n) (x : A n) :
    reg (T (Fin.last n) j * symmOn (unseen k) * nextAlg x) = 0 := by
  have hh : Fin.last n ≠ j := fun e => by rw [← e,Fin.val_last] at hj;omega
  rw [T_swap hh,symmOn,mul_smul_comm,smul_mul_assoc,map_smul]
  apply smul_eq_zero_of_right
  rw [mul_sum,sum_mul,map_sum]
  refine sum_eq_zero fun g hg => ?_
  rw [← map_mul,reg_comm]
  apply reg_moving
  intro he
  have hv := (mem_groupOn.mp hg).fixes.out (i := Fin.last n) hb
  rw [Perm.mul_apply,swap_apply_eq_iff] at he
  rw [he,swap_apply_left] at hv
  omega

theorem reg_field_step (h : m ≤ n) (x : A n) :
    reg (J n * symmOn (unseen (h.trans (Nat.le_succ n))) * nextAlg x) =
    ((n-m:ℕ):ℝ) * reg (symmOn (unseen (h.trans (Nat.le_succ n))) * nextAlg x) := by
  let k := h.trans (Nat.le_succ n)
  let b := Fin.last n
  have hb : b ∈ unseen k := (mem_unseen _ _).mpr h
  have hh (j) (hj : j ∈ (unseen k).erase b) :
      T b j * symmOn (unseen k) = symmOn (unseen k) := by
    rw [T_swap (Ne.symm (mem_erase.mp hj).1)]
    exact sym_left (Inside.swap hb (mem_erase.mp hj).2)
  rw [J,Z,sum_split k,add_mul,add_mul,map_add]
  conv_lhs => rhs; rw [sum_mul,sum_mul,map_sum,sum_eq_zero (fun i _ => reg_cross_field k (j := i.castLE k) i.isLt h x)]
  rw [add_zero,← sum_erase_add _ _ hb,T_diag,add_zero,sum_mul,sum_congr rfl hh,sum_const,
    card_erase_of_mem hb,card_unseen,show n+1-m-1=n-m by omega,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_mul_assoc,map_smul,smul_eq_mul]

end OrdinaryLieb.Exchange
