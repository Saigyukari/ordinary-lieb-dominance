module
public import OrdinaryLieb.SymmetricDrop

/-! The normalized Jucys product on a symmetric strip is consistent
under restriction of the regular trace, up to the factorial of the block. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {l m n : ℕ}

def falling (x : ℝ) (r : ℕ) := ∏ i ∈ range r, (x-i)
@[simp] theorem falling_zero (x : ℝ) : falling x 0 = 1 := by simp [falling]
theorem falling_succ (x : ℝ) (r : ℕ) :
    falling x (r+1) = falling x r * (x-r) := prod_range_succ _ _

theorem falling_ne {x : ℝ} (h : ∀ i < n, x ≠ i) : falling x n ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (h i (mem_range.mp hi))

theorem falling_nat (k : n ≤ m) : falling m n = (m.descFactorial n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [falling_succ,ih (by omega),Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),
      mul_comm]

theorem falling_le {t : ℝ} (h : falling t n ≠ 0) (k : m ≤ n) : falling t m ≠ 0 := by
  apply falling_ne
  intro i hi e
  exact h (prod_eq_zero (mem_range.mpr (hi.trans_le k)) (sub_eq_zero.mpr e))

def normalized (h : m ≤ n) (t : ℝ) : A n := (falling t (n-m))⁻¹ • jm h t
def normEigen (μ : m.Partition) (ν : n.Partition) (t : ℝ) := charPoly μ ν t / falling t (n-m)
def normBlock (h : m ≤ n) (t : ℝ) : A n := normalized h t * symmOn (unseen h)

theorem normalized_scalar (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (t : ℝ) :
    normalized h t * strip h μ ν = normEigen μ ν t • strip h μ ν := by
  rw [normalized,smul_mul_assoc,jm_absorb,smul_smul,normEigen,div_eq_inv_mul]

theorem norm_fixed (h : m ≤ n) (t : ℝ) : Fixed h (normalized h t) :=
  fun _ => (jm_fixed _ _ _).smul_left _

theorem normBlock_fixed (h : m ≤ n) (t : ℝ) : Fixed h (normBlock h t) :=
  (norm_fixed h t).mul (sym_fixed _)

theorem reg_jm_step (h : m ≤ n) (x : A n) (t : ℝ) :
    (((n-m:ℕ):ℝ)+1) * reg (jm (h.trans (Nat.le_succ n)) t *
      symmOn (unseen (h.trans (Nat.le_succ n))) * nextAlg x) =
    (t-((n-m:ℕ):ℝ)) * reg (jm h t * symmOn (unseen h) * x) := by
  let k := h.trans (Nat.le_succ n)
  have hc := ((Commute.smul_left (Commute.one_left (nextAlg (jm h t))) t).sub_left
    (J_comm _)).eq
  rw [jm_last h,hc,mul_assoc (nextAlg _),mul_assoc (nextAlg _),reg_comm (nextAlg _),
    mul_assoc _ (nextAlg x),← map_mul,sub_mul,sub_mul,map_sub,smul_mul_assoc,one_mul,
    smul_mul_assoc,map_smul,smul_eq_mul,reg_field_step h,← sub_mul,
    mul_left_comm,reg_sym_step h,mul_assoc (jm h t),reg_comm (jm h t),mul_assoc]

theorem reg_norm_step (h : m ≤ n) (x : A n) {t : ℝ}
    (ht : falling t (n+1-m) ≠ 0) :
    (((n-m:ℕ):ℝ)+1) * reg (normBlock (h.trans (Nat.le_succ n)) t * nextAlg x) =
    reg (normBlock h t * x) := by
  rw [show n+1-m=n-m+1 by omega,falling_succ] at ht
  simp only [normBlock,normalized,smul_mul_assoc,map_smul,smul_eq_mul]
  rw [mul_left_comm,reg_jm_step h,show n+1-m=n-m+1 by omega,falling_succ,mul_inv_rev,
    mul_left_comm,mul_assoc,mul_inv_cancel_left₀ (right_ne_zero_of_mul ht)]

theorem reg_drop (k : l ≤ m) (h : m ≤ n) (x : A m) {t : ℝ}
    (ht : falling t (n-l) ≠ 0) :
    ((n-l).factorial:ℝ) * reg (normBlock (k.trans h) t * incl h x) =
    ((m-l).factorial:ℝ) * reg (normBlock k t * x) := by
  induction h with
  | refl => rw [incl_refl]
  | @step r h ih =>
    have he := reg_norm_step (k.trans h) (incl h x) ht
    simp only [nextAlg,incl_comp] at he
    have : l ≤ r := k.trans h
    rw [show r+1-l=r-l+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      mul_comm _ ((r-l).factorial:ℝ),mul_assoc,he]
    exact ih (falling_le ht (by omega))

end OrdinaryLieb.Exchange
