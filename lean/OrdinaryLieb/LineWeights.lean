module
public import OrdinaryLieb.PieriScalar

/-! Relative trace of a full-width symmetric strip after fixing the
shape at an intermediate cut. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {l m n : ℕ} {α : l.Partition} {μ : m.Partition} {ν : n.Partition}

theorem line_vol (h : m ≤ n) (a : Horizontal μ ν) :
    reg (strip h μ ν) = (degree μ:ℝ) * degree ν / n.factorial := by
  rw [(strip_line h a).size,pl,fraction]
  field_simp [(pos ν).ne']

theorem choose_fact (h : m ≤ n) :
    (n.choose (n-m):ℝ)*(n-m).factorial*m.factorial = n.factorial := by
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n m)
  rw [Nat.sub_sub_self h] at he
  exact_mod_cast he

theorem falling_self (n : ℕ) : falling n n ≠ 0 := by
  rw [falling_nat le_rfl,Nat.descFactorial_self];positivity

theorem full_eigen (h : m ≤ n) (a : Horizontal μ ν) (hw : width ν ≤ n-m) :
    normEigen μ ν (n-m:ℕ) = (n.choose (n-m):ℝ) * degree μ / degree ν := by
  have he := reg_normBlock h (P μ) (falling_self (n-m))
  rw [← rowFilter,full_filter h a hw,map_smul,smul_eq_mul,line_vol h a,reg_P,pl] at he
  have hn := choose_fact h
  have hp : (n.choose (n-m):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.sub_le _ _)).ne'
  have := pos ν
  have := pos μ
  rw [← hn] at he
  field_simp at he ⊢
  linarith only [he]

theorem strip_middle (h : m ≤ n) (a : Horizontal α ν) (k : l ≤ m) (μ : m.Partition) :
    strip h μ ν * strip (k.trans h) α ν =
    incl h (P μ) * strip (k.trans h) α ν := by
  have hp := strip_line (k.trans h) a
  have hs : symmOn (unseen h) * strip (k.trans h) α ν = strip (k.trans h) α ν := by
    conv_lhs => rhs; rw [← strip_sym' (k.trans h) α ν]
    rw [← mul_assoc,sym_subset (unseen_mono _ _ k),strip_sym']
  conv_lhs => lhs; rw [strip]
  rw [filterBlock,mul_assoc,mul_assoc,hs,← mul_assoc,(P_comm _ _).eq,mul_assoc,hp.terminal]

theorem drop_rowFilter (k : l ≤ m) (h : m ≤ n) (α : l.Partition) (x : A m)
    {t : ℝ} (ht : falling t (n-l) ≠ 0) :
    ((n-l).factorial:ℝ) * reg (rowFilter (k.trans h) α t * incl h x) =
    ((m-l).factorial:ℝ) * reg (rowFilter k α t * x) := by
  rw [rowFilter,rowFilter,mul_assoc,mul_assoc _ (incl k _),← incl_comp h k,← map_mul,
    reg_drop k h _ ht]

theorem line_weight (k : l ≤ m) (h : m ≤ n) (a : Horizontal α ν) (hw : width ν ≤ n-l)
    (hμ : Horizontal μ ν) (hα : Horizontal α μ) :
    reg (strip h μ ν * strip (k.trans h) α ν) / reg (strip h μ ν) =
    normEigen α μ (n-l:ℕ) / (m.choose (m-l):ℝ) := by
  have he := drop_rowFilter k h α (P μ) (falling_self (n-l))
  rw [full_filter _ a hw,smul_mul_assoc,map_smul,smul_eq_mul,reg_comm,
    ← strip_middle h a k,reg_comm _ (P μ),rowFilter_P,map_smul,smul_eq_mul,line_vol _ hα,
    full_eigen (k.trans h) a hw] at he
  rw [line_vol h hμ]
  have hn := choose_fact (k.trans h)
  have hm := choose_fact k
  have hp : 0 < (n.choose (n-l):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  have hq : 0 < (m.choose (m-l):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  have := pos α
  have := pos μ
  have := pos ν
  rw [← hn]
  rw [← hm] at he
  field_simp at he ⊢
  linarith only [he]

end OrdinaryLieb.Exchange
