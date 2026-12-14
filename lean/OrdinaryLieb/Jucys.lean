module
public import OrdinaryLieb.Compression

/-! Total transposition field, the central sum and its difference at a
branching step. The field on a single label is generally not central. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
variable {m n : ℕ}

def T (i j : Fin n) : A n := if i = j then 0 else U (swap i j)
def Z (i : Fin n) : A n := ∑ j, T i j
def C (n : ℕ) : A n := (2:ℝ)⁻¹ • ∑ i : Fin n, Z i

@[simp] theorem T_diag (i : Fin n) : T i i = 0 := by simp [T]
theorem T_swap {i j : Fin n} (h : i ≠ j) : T i j = U (swap i j) := ite_eq_right h
theorem T_comm (i j : Fin n) : T i j = T j i := by
  by_cases h : i = j
  · rw [h]
  rw [T_swap h,T_swap (Ne.symm h), swap_comm]

@[simp] theorem dag_T (i j : Fin n) : dag (T i j) = T i j := by
  by_cases h : i = j
  · rw [h,T_diag,map_zero]
  rw [T_swap h,dag_U,swap_inv]

@[simp] theorem dag_Z (i : Fin n) : dag (Z i) = Z i := by simp only [Z,map_sum,dag_T]

@[simp] theorem dag_C (n : ℕ) : dag (C n) = C n := by simp only [C,map_smul,map_sum,dag_Z]

theorem T_mul {i j : Fin n} (h : i ≠ j) : T i j * T i j = 1 := by
  rw [T_swap h,← map_mul,swap_mul_self,map_one]

theorem incl_T (h : m ≤ n) (i j : Fin m) :
    incl h (T i j) = T (i.castLE h) (j.castLE h) := by
  by_cases he : i = j
  · rw [he,T_diag,T_diag,map_zero]
  rw [T_swap he,T_swap ((Fin.castLE_injective h).ne he),incl_U,extend_swap]

theorem U_T (g : SG n) (i j : Fin n) : U g * T i j = T (g i) (g j) * U g := by
  by_cases h : i = j
  · rw [h,T_diag,T_diag,mul_zero,zero_mul]
  rw [T_swap h,T_swap (g.injective.ne h),← map_mul,← map_mul,mul_swap_eq_swap_mul]

theorem U_Z (g : SG n) (i : Fin n) : U g * Z i = Z (g i) * U g := by
  rw [Z,Z,mul_sum,sum_mul]
  exact Fintype.sum_equiv g _ _ (U_T g i)

theorem C_comm (n : ℕ) (x : A n) : Commute (C n) x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change C n * U g = U g * C n
    rw [C,smul_mul_assoc,mul_smul_comm,sum_mul,mul_sum]
    congr 1
    symm
    exact Fintype.sum_equiv g _ _ (U_Z g)
  | add _ _ hx hy => exact hx.add_right hy
  | smul _ _ hx => exact hx.smul_right _

theorem C_step (m : ℕ) : C (m+1) = nextAlg (C m) + Z (Fin.last m) := by
  have e (i : Fin m) : Z i.castSucc =
      nextAlg (Z i) + T (Fin.last m) i.castSucc := by
    rw [Z,Fin.sum_univ_castSucc,Z,map_sum,T_comm i.castSucc]
    simp only [nextAlg,incl_T]
    rfl
  have ez : (∑ i : Fin m, T (Fin.last m) i.castSucc) = Z (Fin.last m) := by
    rw [Z,Fin.sum_univ_castSucc,T_diag,add_zero]
  rw [C,Fin.sum_univ_castSucc,C]
  simp_rw [e]
  rw [sum_add_distrib,ez, ← map_sum, map_smul, smul_add, smul_add, add_assoc,
    ← add_smul,show (2:ℝ)⁻¹ + (2:ℝ)⁻¹ = 1 by norm_num,one_smul]

theorem tr_T (μ : n.Partition) {i j : Fin n} (h : i ≠ j) :
    (n:ℝ) * (n-1) * tr μ (T i j) = 2 * (contentSum μ : ℝ) := by
  apply Complex.ofReal_injective
  rw [T_swap h,tr_U,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast,psi_g,swap_ratio _ h]
  norm_cast

theorem content_small (μ : n.Partition) (h : n ≤ 1) : contentSum μ = 0 := by
  apply sum_eq_zero
  rintro ⟨i,j⟩ hc
  have he : (ofPartition μ).cells.card ≤ 1 := (card_ofPartition μ).le.trans h
  have h0 := (ofPartition μ).up_left_mem (Nat.zero_le i) (Nat.zero_le j)
    ((mem_cells _).mp hc)
  have hs := card_le_one_iff.mp he hc ((mem_cells (0,0)).mpr h0)
  rw [hs]
  simp [cellContent_mk]

theorem tr_Z (μ : n.Partition) (i : Fin n) :
    (n:ℝ) * tr μ (Z i) = 2 * (contentSum μ : ℝ) := by
  by_cases hn : n ≤ 1
  · have he (j : Fin n) : i = j := Fin.ext (by omega)
    simp only [Z,show ∀ j, T i j = 0 from fun j => by rw [he j,T_diag],
      sum_const_zero,map_zero,mul_zero,content_small μ hn,Int.cast_zero]
  have hn' : (n:ℝ) > 1 := by exact_mod_cast not_le.mp hn
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn'.ne')
  rw [Z, ← sum_erase_add _ _ (mem_univ i),T_diag, add_zero]
  rw [map_sum,← mul_assoc,mul_comm _ (n:ℝ),mul_sum]
  have he : ∀ j ∈ univ.erase i, (n:ℝ) * (n-1) * tr μ (T i j) = 2 * (contentSum μ:ℝ) :=
    fun j hj => tr_T μ (Ne.symm (mem_erase.mp hj).1)
  rw [sum_congr rfl he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]

theorem tr_C (μ : n.Partition) : tr μ (C n) = (contentSum μ : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [C,content_small]
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn)
  rw [C,map_smul,smul_eq_mul,map_sum,mul_left_comm, mul_sum]
  simp_rw [tr_Z]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem P_C (μ : n.Partition) : P μ * C n = (contentSum μ : ℝ) • P μ := by
  rw [P_central μ (C_comm n),tr_C]

end OrdinaryLieb.Exchange
