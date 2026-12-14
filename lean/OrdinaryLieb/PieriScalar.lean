module
public import OrdinaryLieb.PieriDrop

/-! Trace and support of a normalized Pieri test. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {l m n : ℕ} {μ : m.Partition} {ν : n.Partition}

theorem unseen_refl (m : ℕ) : unseen (le_refl m) = ∅ := by
  ext i
  simp only [mem_unseen,notMem_empty,iff_false]
  exact not_le.mpr i.isLt

@[simp] theorem sym_empty (m : ℕ) : symmOn (∅ : Finset (Fin m)) = 1 := by
  rw [← mul_one (symmOn _)]
  refine sym_fix_left fun g hg => ?_
  rw [show g=1 from Equiv.ext fun i => hg i (notMem_empty _),map_one,mul_one]

@[simp] theorem normBlock_refl (m : ℕ) (t : ℝ) : normBlock (le_refl m) t = 1 := by
  rw [normBlock,normalized,Nat.sub_self,falling_zero,inv_one,one_smul,jm_refl,unseen_refl,
    sym_empty,one_mul]

theorem reg_normBlock (h : m ≤ n) (x : A m) {t : ℝ}
    (ht : falling t (n-m) ≠ 0) :
    ((n-m).factorial:ℝ) * reg (normBlock h t * incl h x) = reg x := by
  simpa only [Nat.sub_self,normBlock_refl,one_mul,Nat.factorial_zero,Nat.cast_one] using
    reg_drop le_rfl h x ht

def rowFilter (h : m ≤ n) (μ : m.Partition) (t : ℝ) :=
  normBlock h t * incl h (P μ)

theorem rowFilter_eq (h : m ≤ n) (μ : m.Partition) (t : ℝ) :
    rowFilter h μ t = normalized h t * filterBlock h μ := by
  rw [rowFilter,normBlock,mul_assoc,(sym_fixed h _).eq]
  rfl

theorem rowFilter_P (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (t : ℝ) :
    P ν * rowFilter h μ t = normEigen μ ν t • strip h μ ν := by
  rw [rowFilter_eq,← mul_assoc,(P_comm _ _).eq,mul_assoc,← strip,normalized_scalar]

theorem rowFilter_trace (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (t : ℝ) :
    tr ν (rowFilter h μ t) = normEigen μ ν t * tr ν (filterBlock h μ) := by
  apply mul_left_cancel₀ (pl_pos ν).ne'
  rw [← reg_P_mul,rowFilter_P,map_smul,smul_eq_mul,strip,reg_P_mul,mul_left_comm]

theorem rowFilter_reg (h : m ≤ n) (μ : m.Partition) {t : ℝ} (ht : falling t (n-m) ≠ 0) :
    reg (rowFilter h μ t) = pl μ / (n-m).factorial := by
  rw [rowFilter,eq_div_iff (by positivity),mul_comm,reg_normBlock h _ ht,reg_P]

theorem rowFilter_sum (h : m ≤ n) (μ : m.Partition) (t : ℝ) :
    rowFilter h μ t = ∑ ν : n.Partition, normEigen μ ν t • strip h μ ν := by
  simp only [← rowFilter_P,← sum_mul,sum_P,one_mul]

theorem Horizontal.numCols (a : Horizontal μ ν) : n-m ≤ width ν := by
  have he := InterlacedBy.card_le_card_add_rowLen_zero a
  rw [card_ofPartition,card_ofPartition] at he
  unfold width
  omega

theorem Horizontal.filled (a : Horizontal μ ν) (hw : width ν ≤ n-m)
    (i : ℕ) (hi : i < n-m) : col ν i = col μ i+1 := by
  have hh := le_iff_forall_rowLen_le.mp a.sub 0
  have h0 : width μ ≤ n-m := hh.trans hw
  have h1 := cols_total h0
  have h2 := cols_total hw
  have hn : m ≤ n := by
    have he := sum_le_sum (s := range (n-m)) fun j _ => (a.profile j).1
    rwa [h1,h2] at he
  have he : (∑ j ∈ range (n-m), col ν j) = ∑ j ∈ range (n-m), (col μ j+1) := by
    rw [h2,sum_add_distrib,h1,sum_const,card_range,smul_eq_mul,mul_one]
    omega
  exact (sum_eq_sum_iff_of_le (fun j _ => (a.profile j).2)).mp he i (mem_range.mpr hi)

theorem full_unique {Λ : n.Partition} (a : Horizontal μ ν) (b : Horizontal μ Λ)
    (hw : width ν ≤ n-m) (hu : width Λ ≤ n-m) : ν=Λ := by
  apply col_ext
  intro i
  by_cases hi : i<n-m
  · rw [a.filled hw i hi,b.filled hu i hi]
  rw [(col_zero _ _).mpr (hw.trans (not_lt.mp hi)),(col_zero _ _).mpr (hu.trans (not_lt.mp hi))]

theorem wide_zero {p : ℕ} (hw : width μ ≤ p) (hv : p < width ν) :
    normEigen μ ν p = 0 := by
  have hb : (0,p) ∈ skew μ ν := by
    simp only [skew,mem_sdiff,mem_cells,mem_iff_lt_rowLen]
    exact ⟨hv,not_lt.mpr hw⟩
  rw [normEigen,charPoly,prod_eq_zero hb (by simp [cellContent_def]),zero_div]

theorem full_filter (h : m ≤ n) (a : Horizontal μ ν) (hw : width ν ≤ n-m) :
    rowFilter h μ (n-m:ℕ) = normEigen μ ν (n-m:ℕ) • strip h μ ν := by
  rw [rowFilter_sum,sum_eq_single_of_mem ν (mem_univ _)]
  intro Λ _ hn
  by_cases b : Horizontal μ Λ
  · have hp : n-m < width Λ := lt_of_not_ge fun ht => hn (full_unique b a ht hw)
    have hc : width μ ≤ n-m := (le_iff_forall_rowLen_le.mp a.sub _).trans hw
    rw [wide_zero hc hp,zero_smul]
  rw [strip_zero _ b,smul_zero]

end OrdinaryLieb.Exchange
