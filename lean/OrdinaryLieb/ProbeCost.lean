module
public import OrdinaryLieb.RowEvaluation

/-! Uniform shifted-test comparison at the actual column profile. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


open Gauss (energy energy_nonneg)
variable {μ : m.Partition} {α : k.Partition} {ν : n.Partition}

theorem term_bound {i : ℕ} {c x : ℝ} (hi : i < q) (hp : q ≤ p)
    (hu : c < q) (hx : (i:ℝ)-x ≤ c) :
    ((q:ℝ)-c)/(p-c) * ((p-i)/(q-i)) ≤ factor q p i x := by
  have ha : (q:ℝ) ≤ p := by exact_mod_cast hp
  have hb : (i:ℝ) < q := by exact_mod_cast hi
  unfold factor
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]

theorem norm_product (h : Horizontal α ν) (t : ℝ) :
    normEigen α ν t = ∏ i ∈ range (n-k),
      ((t-nextContent α (pick (added α ν) i))/(t-i)) := by
  rw [normEigen,added_poly h,prod_pick,added_card h,prod_div_distrib];rfl

theorem norm_compare (h : Horizontal α ν) (hw : width α ≤ q)
    (hx : ∀ i, col α i ≤ short μ i) (hq : n-k ≤ q) (hp : q ≤ p) :
    normEigen α ν q ≤ (∏ i ∈ range (n-k), factor q p i (short μ i)) * normEigen α ν p := by
  by_cases hv : q < width ν
  · rw [wide_zero hw hv]
    exact mul_nonneg (prod_nonneg fun _ hi => (factor_pos ((mem_range.mp hi).trans_le hq) hp
      (by positivity)).le) (norm_nonneg (hw.trans hp) (hq.trans hp))
  rw [← div_le_iff₀ (norm_positive ((not_lt.mp hv).trans hp) (hq.trans hp)),norm_product h,
    norm_product h,← prod_div_distrib]
  have hb i (hi : i ∈ range (n-k)) : (nextContent α (pick (added α ν) i) : ℝ) < q := by
    have hi' : i < (added α ν).card := by rw [added_card h];exact mem_range.mp hi
    have : pick (added α ν) i < width ν := mem_range.mp (mem_filter.mp (pick_mem hi')).1
    have ht : nextContent α (pick (added α ν) i) < (q:ℤ) := by unfold nextContent;omega
    exact_mod_cast ht
  have ha : (q:ℝ) ≤ p := by exact_mod_cast hp
  refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
  · have hh := hb i hi
    have ht : (i:ℝ) < q := by exact_mod_cast (mem_range.mp hi).trans_le hq
    exact div_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))
  rw [div_div_div_comm,div_eq_mul_inv _ (_/_),inv_div]
  have hi' : i < (added α ν).card := by rw [added_card h];exact mem_range.mp hi
  have h₁ := le_pick hi'
  have h₂ := (col_anti α h₁).trans (hx i)
  have h₃ : (i:ℤ)-short μ i ≤ nextContent α (pick (added α ν) i) := by unfold nextContent;omega
  exact term_bound ((mem_range.mp hi).trans_le hq) hp (hb i hi) (by exact_mod_cast h₃)


theorem short_bounds (hh : height μ < b) (hl : l ≤ q) :
    ShortBounds (Fin b) μ q l (cost b q l μ) := by
  intro k α hw hx y f hy hf
  have ht : height α < b := (hx 0).trans_lt (short_lt hh _)
  set p := upper b q l
  have hp : q ≤ p := Nat.le_add_right _ _
  have he : b+q+(q-l) ≤ 2*p+2 := by unfold p upper slack;omega
  have h₁ := norm_shifted ht hw hy hf ((Nat.sub_le q l).trans hp) he
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (cost_pos ..).le)
  rw [norm_sum hy hf,norm_sum hy hf,mul_sum]
  refine sum_le_sum fun ν _ => ?_
  by_cases hv : Horizontal α ν
  · have h := norm_compare hv hw hx (by omega) hp
    rw [Nat.add_sub_cancel_left] at h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (energy_nonneg _)
  rw [off_mass hy hf hv,mul_zero,mul_zero,mul_zero]

theorem profile_bound {y : Ket m (Fin b)} (hy : run (P μ) y = y)
    (hh : height μ < b) (hw : width μ ≤ b) (hb : q ≤ b) (hl : l ≤ q)
    (V : Fin b → Fin b → ℂ) :
    B y V q ≤ (b.choose q:ℝ) * cost b q l μ * B y V l :=
  contraction hy hw hb hl (short_bounds hh hl) (cost_pos ..) V

end OrdinaryLieb.Spectral
