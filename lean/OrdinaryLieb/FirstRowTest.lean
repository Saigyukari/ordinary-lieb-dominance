module
public import OrdinaryLieb.TopRemoval

/-! The first-row test reduces the remaining shape question to one
product-state inequality. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical ComplexOrder
variable {m n b s : ℕ} {μ : m.Partition} {ν Λ : n.Partition}
  {H : Matrix (Fin n) (Fin n) ℂ}

theorem falling_neg (hs : 0<s) (k : ℕ) : falling (-(s:ℝ)) k ≠ 0 :=
  falling_ne fun i _ => ne_of_lt (lt_of_lt_of_le (neg_neg_of_pos (Nat.cast_pos.mpr hs))
    (Nat.cast_nonneg i))

theorem tall_zero (hm : height μ ≤ s) (hn : s < height ν) :
    normEigen μ ν (-(s:ℝ)) = 0 := by
  have hb : (s,0) ∈ skew μ ν := by
    simp only [skew,mem_sdiff,mem_cells,mem_iff_lt_colLen]
    exact ⟨hn,not_lt.mpr hm⟩
  rw [normEigen,charPoly,prod_eq_zero hb (by simp [cellContent_def]),zero_div]

theorem ref_nonneg (a : Horizontal μ ν) (hs : 0<s) (hv : height ν ≤ s) :
    0 ≤ normEigen μ ν (-(s:ℝ)) := by
  have he : charPoly μ ν (-(s:ℝ)) = (-1:ℝ)^(n-m) *
      ∏ y ∈ cs μ ν, ((s:ℝ)+y) := by
    rw [a.poly,← a.card,← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun y _ => by ring
  have hu : falling (-(s:ℝ)) (n-m) =
      (-1:ℝ)^(n-m) * ∏ i ∈ range (n-m), ((s:ℝ)+i) := by
    rw [falling,← card_range (n-m)] 
    simp only [card_range]
    rw [← show (∏ _i ∈ range (n-m), (-1:ℝ)) = (-1:ℝ)^(n-m) by rw [prod_const,card_range],
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [normEigen,he,hu,mul_div_mul_left _ _ (by positivity : (-1:ℝ)^(n-m) ≠ 0)]
  apply div_nonneg _ (prod_nonneg fun _ _ => by positivity)
  apply prod_nonneg
  intro y hy
  obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hy
  have ha : i < col ν j := mem_iff_lt_colLen.mp (mem_sdiff.mp hj).1
  have hi : col ν j ≤ height ν := col_anti _ (Nat.zero_le _)
  rw [cellContent_def]
  have hh : (0:ℤ) ≤ s+((j:ℤ)-i) := by omega
  exact_mod_cast hh

def rowDifference (h : m ≤ n) (μ : m.Partition) (s : ℕ) :=
  rowFilter h μ (-(s:ℝ)) - rowFilter h μ (n-m:ℕ)

theorem ref_term (h : m ≤ n) (d : Least H Λ) (hs : 0 < s)
    (hl : s < height Λ) (hb : height μ ≤ s) (ν : n.Partition) :
    pl ν * tr ν (rowFilter h μ (-(s:ℝ))) * excess H ν ≤ 0 := by
  rw [rowFilter_trace,pieri]
  by_cases a : Horizontal μ ν
  · rw [ite_eq_left a]
    by_cases hv : height ν ≤ s
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pl_pos _).le (mul_nonneg (ref_nonneg a hs hv) (fraction_pos _ _).le))
        (d.smaller ν (hv.trans_lt hl))
    rw [tall_zero hb (lt_of_not_ge hv),zero_mul,mul_zero,zero_mul]
  rw [ite_eq_right a,mul_zero,mul_zero,zero_mul]

theorem full_sum (h : m ≤ n) (a : Horizontal μ Λ) (hw : width Λ = n-m)
    (v : n.Partition → ℝ) :
    (∑ ν : n.Partition, pl ν * tr ν (rowFilter h μ (n-m:ℕ)) * v ν) =
      pl Λ * (normEigen μ Λ (n-m:ℕ) * fraction μ Λ) * v Λ := by
  rw [sum_eq_single_of_mem Λ (mem_univ _)]
  · rw [rowFilter_trace,pieri,ite_eq_left a]
  intro ν _ hn
  rw [rowFilter_trace,pieri]
  by_cases b : Horizontal μ ν
  · have ht : n-m < width ν := lt_of_not_ge fun hv => hn (full_unique b a hv hw.le)
    have hh : width μ ≤ n-m := (le_iff_forall_rowLen_le.mp a.sub _).trans hw.le
    rw [wide_zero hh ht,zero_mul,mul_zero,zero_mul]
  rw [ite_eq_right b,mul_zero,mul_zero,zero_mul]

theorem Least.obstructs (d : Least H Λ) (h : m ≤ n) (a : Horizontal μ Λ)
    (hw : width Λ = n-m) (hs : 0 < s) (hl : s < height Λ) (hb : height μ ≤ s) :
    ¬ OnProducts false (rowDifference h μ s) := by
  intro hp
  have hz : reg (rowDifference h μ s) = 0 := by
    rw [rowDifference,map_sub,rowFilter_reg _ _ (falling_neg hs _),
      rowFilter_reg _ _ (falling_self _),sub_self]
  have hh := central_test d.psd hp hz
  simp only [rowDifference,map_sub,mul_sub,sub_mul,shape,Bool.false_eq_true,
    ite_false,sum_sub_distrib] at hh
  rw [full_sum h a hw] at hh
  have he := sum_nonpos (s := univ) fun ν _ => ref_term h d hs hl hb ν
  exact (mul_pos (mul_pos (pl_pos _) (mul_pos (norm_positive hw.le le_rfl) (fraction_pos _ _)))
    d.violates).not_ge ((sub_nonneg.mp hh).trans he)

end OrdinaryLieb.Exchange
