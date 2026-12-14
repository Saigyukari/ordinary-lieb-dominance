module
public import OrdinaryLieb.SymmetricInsertion

/-! The canonical matching reverses the suffix. Removing its outside
pair leaves exactly the same matching on the shorter suffix. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {l m n : ℕ}

def reversePos (l : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val < l then i.val else l+n-1-i.val,by split <;> omega⟩

theorem reverse_sq (l : ℕ) (i : Fin n) : reversePos l (reversePos l i) = i := by
  apply Fin.ext
  simp only [reversePos]
  split_ifs <;> omega

def matching (l n : ℕ) : SG n where
  toFun := reversePos l
  invFun := reversePos l
  left_inv := reverse_sq l
  right_inv := reverse_sq l

def blockSwap (l n : ℕ) : A n := U (matching l n)
@[simp] theorem matching_val (l : ℕ) (i : Fin n) : (matching l n i).val =
    if i.val < l then i.val else l+n-1-i.val := rfl
@[simp] theorem matching_inv (l n : ℕ) : (matching l n)⁻¹=matching l n := rfl
@[simp] theorem matching_sq (l n : ℕ) : matching l n*matching l n=1 := Equiv.ext (reverse_sq _)
@[simp] theorem matching_twice (l : ℕ) (i : Fin n) :
    matching l n (matching l n i) = i := reverse_sq _ _
theorem matching_fixes (l n : ℕ) : Fixes l (matching l n) :=
  fun _ hi => Fin.ext (ite_eq_left hi)
theorem blockSwap_fixed (h : l ≤ n) : Fixed h (blockSwap l n) :=
  fun _ => ((matching_fixes _ _).comm h _).symm
@[simp] theorem blockSwap_self (l n : ℕ) : dag (blockSwap l n) = blockSwap l n := by rw [blockSwap,dag_U,matching_inv]
@[simp] theorem blockSwap_square (l n : ℕ) : blockSwap l n * blockSwap l n = 1 := by rw [blockSwap,← map_mul,matching_sq,map_one]
@[simp] theorem blockSwap_empty (n : ℕ) : blockSwap n n = 1 := by
  have he : matching n n = 1 := Equiv.ext fun i => matching_fixes _ _ _ i.isLt
  rw [blockSwap,he,map_one]

theorem matching_last (a : l ≤ n) :
    matching l (n+1) (Fin.last n) = marked (Nat.succ_le_succ a) := by
  ext
  simp only [matching_val,Fin.val_last,val_marked]
  split <;> omega

theorem matching_mark (a : l ≤ n) :
    matching l (n+1) (marked (Nat.succ_le_succ a)) = Fin.last n := by
  rw [← matching_last a,matching_twice]

theorem matching_step (a : l < n) :
    matching l (n+1) * swap (Fin.last n) (marked (Nat.succ_le_succ a.le)) =
    extend (Nat.le_succ n) (matching (l+1) n) := by
  apply Equiv.ext
  intro i
  rw [Perm.mul_apply]
  by_cases hi : i = Fin.last n
  · rw [hi,swap_apply_left,matching_mark a.le,extend_out (Nat.le_succ n) _ (i := Fin.last n) le_rfl]
  have hx : i.val < n := by
    have : i.val ≠ n := fun e => hi (Fin.ext e)
    omega
  let j : Fin n := ⟨_,hx⟩
  have he : extend (Nat.le_succ n) (matching (l+1) n) i =
      (matching (l+1) n j).castSucc := extend_in _ _ j
  rw [he]
  by_cases hh : i = marked (Nat.succ_le_succ a.le)
  · rw [hh,swap_apply_right,matching_last a.le]
    have : j.val = l := congrArg Fin.val hh
    exact Fin.ext (by simp [this])
  rw [swap_apply_of_ne_of_ne hi hh]
  have : i.val ≠ l := fun e => hh (Fin.ext e)
  apply Fin.ext
  simp only [Fin.val_castSucc,matching_val,j]
  split_ifs <;> omega

theorem blockSwap_step (a : l < n) :
    blockSwap l (n+1) * T (Fin.last n) (marked (Nat.succ_le_succ a.le)) =
      nextAlg (blockSwap (l+1) n) := by
  have he : Fin.last n ≠ marked (Nat.succ_le_succ a.le) :=
    fun e => a.ne' (congrArg Fin.val e)
  rw [blockSwap,blockSwap,T_swap he,← map_mul,matching_step a,nextAlg,incl_U]

theorem matching_cross (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (i : Fin n) :
    matching l n i ∈ segment k h ↔ i ∈ unseen h := by
  rw [mem_segment,mem_unseen,matching_val]
  split <;> omega

theorem matching_cross' (k : l ≤ m) (h : m ≤ n) (e : l+n=m+m) (i : Fin n) :
    matching l n i ∈ unseen h ↔ i ∈ segment k h := by
  rw [← matching_cross k h e,matching_twice]

theorem match_transport {s t : Finset (Fin n)}
    (hc : ∀ i, matching l n i ∈ s ↔ i ∈ t)
    {x : A n} (hx : SymmetricOn x t) {g : SG n} (hg : Inside s g) :
    U g*(blockSwap l n*x) = blockSwap l n*x := by
  have he : Inside t (matching l n*g*matching l n) := by
    intro i hi
    rw [Perm.mul_apply,Perm.mul_apply,hg _ (mt (hc _).mp hi),matching_twice]
  have hh := hx.left _ he
  rw [map_mul,map_mul] at hh
  change blockSwap l n*U g*blockSwap l n*x=x at hh
  have ht := congrArg (blockSwap l n * ·) hh
  simpa only [← mul_assoc,blockSwap_square,one_mul] using ht

end OrdinaryLieb.Exchange
