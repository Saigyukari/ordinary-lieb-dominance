module
public import OrdinaryLieb.LineAveraging

/-! Removing the top row gives the unique initial shape of a symmetric
strip whose size equals the terminal width. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {m n b : ℕ} {μ : m.Partition} {ν Λ : n.Partition}

theorem width_bound (Λ : n.Partition) : width Λ ≤ n := by
  have h := cols_total (le_refl (width Λ))
  apply le_trans _ h.le
  calc
    _ = ∑ _i ∈ range (width Λ), 1 := by simp
    _ ≤ _ := sum_le_sum fun i hi => (col_pos _ _).mpr (mem_range.mp hi)

theorem remove_top (Λ : n.Partition) (hw : width Λ=b) :
    ∃ μ : (n-b).Partition, Horizontal μ Λ ∧ ∀ i < b, col μ i+1=col Λ i := by
  let f := fun i => col Λ i-1
  have ha : Antitone f := fun _ _ h => Nat.sub_le_sub_right (col_anti Λ h) _
  have hb (j) (hj : b ≤ j) : f j = 0 := by
    rw [show f j = col Λ j-1 from rfl,(col_zero _ _).mpr (hw.le.trans hj),Nat.zero_sub]
  have hc (i) (hi : i < b) : f i+1 = col Λ i := by
    have := (col_pos Λ i).mpr (hi.trans_eq hw.symm)
    unfold f;omega
  have he : ∑ i ∈ range b, f i = n-b := by
    have hh := sum_congr (s₁ := range b) rfl fun i hi => hc i (mem_range.mp hi)
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,cols_total hw.le] at hh
    omega
  obtain ⟨μ,ht⟩ := col_exists ha hb he
  refine ⟨μ,horiz_columns.mpr fun i => ?_,fun i hi => by rw [ht,hc i hi]⟩
  rw [ht]
  unfold f; omega

theorem Horizontal.thin_initial (a : Horizontal μ ν) (hw : width ν ≤ n-m) :
    ∀ i, col μ i = col ν i-1 := by
  intro i
  by_cases h : i < n-m
  · rw [a.filled hw _ h,Nat.add_sub_cancel]
  have hv := (col_zero _ _).mpr (hw.trans (not_lt.mp h))
  have hc := a.profile i
  omega

theorem thin_unique {μ' : m.Partition} (a : Horizontal μ ν) (b : Horizontal μ' ν)
    (hw : width ν ≤ n-m) : μ=μ' :=
  col_ext fun i => (a.thin_initial hw i).trans (b.thin_initial hw i).symm

theorem norm_positive (hv : width ν ≤ b) (hk : n-m ≤ b) :
    0 < normEigen μ ν b := by
  unfold normEigen charPoly
  rw [falling_nat hk]
  apply div_pos _ (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk))
  apply prod_pos
  rintro ⟨i,j⟩ hj
  have hj' : j < (ofPartition ν).rowLen i := mem_iff_lt_rowLen.mp (mem_sdiff.mp hj).1
  have hi := (ofPartition ν).rowLen_anti 0 i (Nat.zero_le i)
  rw [cellContent_def]
  have hh : ((j:ℤ)-i) < (b:ℤ) := by unfold width at hv;omega
  exact sub_pos.mpr (by exact_mod_cast hh)

theorem norm_nonneg (hw : width μ ≤ b) (hk : n-m ≤ b) :
    0 ≤ normEigen μ ν b := by
  by_cases hv : width ν ≤ b
  · exact (norm_positive hv hk).le
  rw [wide_zero hw (not_le.mp hv)]

end OrdinaryLieb.Exchange
