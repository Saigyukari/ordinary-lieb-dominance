module
public import LiebFurther.OneSite

/-! Strictness of the first-row comparison for two rows. The coefficient
of the first contraction is strictly positive even when the two rows have the same length. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical ComplexOrder
variable {m k n b s : ℕ}

variable {D : Type} [Fintype D] [DecidableEq D]
open Spectral

theorem negative_fall (n : ℕ) : falling (-1) n = (-1:ℝ)^n * (n.factorial:ℝ) := by
  simpa only [show (n:ℝ)-1-n = -1 by ring,falling_nat (le_refl n),Nat.descFactorial_self]
    using fall_rev (n:ℝ) n

theorem norm_raw (y : Ket m D) (V : Fin b → D → ℂ) (t : ℝ) :
    normTest y (built V) t = raw b (B y V) (b-1-t) / falling (b-1-t) b := by
  rw [raw_B,fall_rev,sub_sub_cancel,mul_div_mul_left _ _ (by simp)]
  rfl

theorem norm_alt (y : Ket m D) (V : Fin b → D → ℂ) :
    normTest y (built V) b = ∑ j ∈ range (b+1), (-1:ℝ)^j * B y V j := by
  rw [norm_raw,show (b:ℝ)-1-b= -1 by ring,raw,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_div_right_comm,negative_fall,negative_fall]
  congr 1
  rw [div_eq_iff (by positivity : (-1:ℝ)^b * (b.factorial:ℝ) ≠ 0),
    ← Nat.factorial_mul_descFactorial h,Nat.cast_mul]
  have he : (-1:ℝ)^j*(-1)^b = (-1:ℝ)^(b-j) := by
    rw [← pow_add,show j+b=(b-j)+2*j by omega,pow_add,pow_mul]
    norm_num
  rw [← he]
  ring

theorem norm_sym (y : Ket m D) (V : Fin b → D → ℂ) :
    normTest y (built V) (-1) = ∑ j ∈ range (b+1), (b.choose j : ℝ) * B y V j := by
  rw [norm_raw,show (b:ℝ)-1- -1=b by ring,raw,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_div_right_comm,falling_nat (Nat.sub_le _ _),falling_nat le_rfl,Nat.descFactorial_self]
  congr 1
  rw [div_eq_iff (by positivity : (b.factorial:ℝ) ≠ 0)]
  norm_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose b j,mul_comm j.factorial,mul_assoc,
    show j.factorial*b.descFactorial (b-j) = b.factorial by
      simpa only [Nat.sub_sub_self h] using Nat.factorial_mul_descFactorial (Nat.sub_le b j)]

theorem sym_gap {y : Ket m D} {V : Fin b → D → ℂ} (hb : 0 < b) (h : 0 < B y V 1) :
    normTest y (built V) b < normTest y (built V) (-1) := by
  rw [norm_alt,norm_sym]
  refine sum_lt_sum (fun j hj => ?_) ⟨1,mem_range.mpr (by omega),?_⟩
  · have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine mul_le_mul_of_nonneg_right ?_ (B_nonneg y V hj')
    have he : |(-1:ℝ)^j| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
    exact ((le_abs_self _).trans_eq he).trans (by exact_mod_cast Nat.choose_pos hj')
  apply mul_lt_mul_of_pos_right _ h
  rw [pow_one]
  linarith [Nat.cast_nonneg (α:=ℝ) (b.choose 1)]


theorem one_row_projection (μ : m.Partition) (hh : height μ ≤ 1) :
    P μ = symmOn (univ : Finset (Fin m)) := by
  let ι : Nat.Partition 0 := default
  have a : Horizontal ι μ := by
    refine horiz_columns.mpr fun i => ?_
    rw [(col_zero ι i).mpr ((width_bound ι).trans (Nat.zero_le i)),zero_add]
    exact ⟨Nat.zero_le _,(col_anti μ (Nat.zero_le i)).trans hh⟩
  have hu : P ι = 1 := by simpa only [Fintype.sum_unique] using sum_P 0
  have hv : unseen (Nat.zero_le m) = univ :=
    eq_univ_of_forall fun i => (mem_unseen _ _).mpr (Nat.zero_le _)
  have he (ν : m.Partition) :
      tr ν (symmOn univ) = if Horizontal ι ν then fraction ι ν else 0 := by
    simpa only [filterBlock,hu,map_one,one_mul,hv] using pieri (Nat.zero_le m) ι ν
  have hc (z : A m) : Commute (symmOn univ) z := by
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      have hi : Inside univ g := fun i h => False.elim (h (mem_univ _))
      exact (sym_right hi).trans (sym_left hi).symm
    | add _ _ h₁ h₂ => exact h₁.add_right h₂
    | smul _ _ h => exact h.smul_right _
  have hn : tr μ (symmOn univ) ≠ 0 := by
    rw [he,ite_eq_left a];exact (fraction_pos _ _).ne'
  have ht : tr μ (symmOn univ) = 1 := by
    apply mul_left_cancel₀ hn
    rw [mul_one,← tr_central μ hc,(sym_proj _).square]
  conv_rhs => rw [← one_mul (symmOn univ),← sum_P m,sum_mul]
  rw [sum_eq_single_of_mem μ (mem_univ _)]
  · rw [P_central μ hc,ht,one_smul]
  intro ν _ hν
  have hx : ¬ Horizontal ι ν :=
    fun h => hν (full_unique h a (width_bound ν) (width_bound μ))
  rw [P_central ν hc,he,ite_eq_right hx,zero_smul]

theorem run_one_row (μ : m.Partition) (hh : height μ ≤ 1) (V : Fin m → D → ℂ) :
    run (P μ) (productKet V) = built V := by
  have hu : groupOn (univ : Finset (Fin m)) = univ :=
    eq_univ_of_forall fun _ => mem_groupOn.mpr fun i h => False.elim (h (mem_univ _))
  funext w
  simp only [one_row_projection μ hh,symmOn,hu,card_univ,Fintype.card_perm,Fintype.card_fin,
    run_smul,run_sum,Pi.smul_apply,Complex.real_smul,Finset.sum_apply,run_U,
    Complex.ofReal_inv,Complex.ofReal_natCast,built,sym]

end OrdinaryLieb.Slots
