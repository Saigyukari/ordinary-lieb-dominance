module
public import OrdinaryLieb.CycleSeries

/-! The series cost in the complementary Cauchy factor. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Finset Real
variable {n a : ℕ} {x y U : ℝ}

theorem G_nonneg (n : ℕ) (hx : 0 ≤ x) : 0 ≤ G n x :=
  sum_nonneg fun _ _ => by positivity

theorem G_mono (n : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) : G n x ≤ G n y :=
  sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) (by norm_num)) (Nat.cast_nonneg j)

theorem G_log (n : ℕ) (hx : 0 < x) (hy : x < 1) :
    G n x ≤ 2*(-log (1-x)-x)/x^2 := by
  let f : ℕ → ℝ := fun i => x^(i+1)/((i:ℝ)+1)
  have he : HasSum f (-log (1-x)) := hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr
    ⟨by linarith,hy⟩)
  let s := (Icc 2 n).image (fun i => i-1)
  have hi : Set.InjOn (fun i : ℕ => i-1) (Icc 2 n) := by
    intro i hi j hj hh
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).1
    dsimp at hh; omega
  have hz : 0 ∉ s := by
    intro h
    obtain ⟨i,hi,he'⟩ := mem_image.mp h
    have := (mem_Icc.mp hi).1
    omega
  have hh := he.summable.sum_le_tsum (insert 0 s) (fun i _ => by unfold f; positivity)
  rw [he.tsum_eq,sum_insert hz,show f 0 = x by simp [f],show s = _ from rfl,sum_image hi] at hh
  rw [le_div_iff₀ (by positivity),G,sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show ∑ i ∈ Icc 2 n, f (i-1) ≤ -log (1-x)-x by linarith only [hh]) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i hi => le_of_eq ?_
  have hj := (mem_Icc.mp hi).1
  have hk : 1 ≤ i := by omega
  rw [div_mul_eq_mul_div,mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  simp only [f,Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one,sub_add_cancel,mul_div_assoc]

def seriesTest (x U : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 2*(-LogBound.low (1-x)-x) ≤ U*x^2

theorem seriesTest.bound (e : seriesTest x U) (n : ℕ) (hy : 0 ≤ y) (hl : y ≤ x) :
    G n y ≤ U := by
  obtain ⟨hx,hx',hb⟩ := e
  refine ((G_mono n hy hl).trans (G_log n hx hx')).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb,LogBound.low_log (sub_pos.mpr hx')]

theorem series_step (hx : 0 ≤ x) (n a : ℕ) :
    ((a:ℝ)+1)*(∑ μ ∈ counts (Fin n) (a+1), charge x μ) ≤
      G n x/2 * ∑ μ ∈ counts (Fin n) a, charge x μ := by
  have hsum : ∑ j ∈ Icc 2 n, x^(j-2)/(j:ℝ) = G n x/2 := by
    rw [G,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hsum,sum_mul,mul_sum]
  refine le_trans ?_ (sum_le_sum fun j _ => sum_erase_le hx j n a)
  rw [sum_comm]
  refine sum_le_sum fun μ hμ => le_of_eq ?_
  rw [← sum_mul,← Nat.cast_sum,Multiset.sum_count_eq_card (sizes (mem_filter.mp hμ).1).2.2,
    (mem_filter.mp hμ).2,Nat.cast_succ]

theorem series_upper (hx : 0 ≤ x) (n a : ℕ) :
    ∑ μ ∈ counts (Fin n) a, charge x μ ≤ G n x ^ a/(2^a*(a.factorial:ℝ)) := by
  induction a with
  | zero => simp [charge,extra,zFactor]
  | succ a ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℝ)+1)
    refine ((series_step hx n a).trans (mul_le_mul_of_nonneg_left ih
      (div_nonneg (G_nonneg _ hx) (by norm_num)))).trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,pow_succ]
    field_simp

end OrdinaryLieb.Energy
