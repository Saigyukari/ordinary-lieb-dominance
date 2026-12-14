module
public import OrdinaryLieb.FirstStep

/-! Bounds on the total content. The column estimate uses the same
row-pair inequality as the unused-label estimate. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open Finset YoungDiagram Rows Exchange
variable {m n h w : ℕ} {Λ : n.Partition}

theorem content_transpose (Λ : n.Partition) : contentSum Λ.conjugate = -contentSum Λ := by
  rw [contentSum,contentSum,ofPartition_conjugate,← sum_neg_distrib]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_
  · simp
  · simp
  · simp

theorem Window.core_column (a : Window Λ h w) {j : ℕ} (hj : j < h) :
    rows Λ.conjugate j = h := by
  rw [rows,ofPartition_conjugate,rowLen_transpose]
  have ht := colLen_le_of_le (fits_core a) j
  rw [colLen_rect,ite_eq_left hj] at ht
  exact congrArg Nat.cast (le_antisymm
    (((ofPartition Λ).colLen_anti 0 j (Nat.zero_le _)).trans a.height) ht)

def extraColumn (Λ : n.Partition) (h i : ℕ) := rows Λ.conjugate (h+i)

theorem Window.extra_area (a : Window Λ h w) :
    area (w-h) (extraColumn Λ h) = (n:ℝ)-(h:ℝ)^2 := by
  have he : (ofPartition Λ.conjugate).colLen 0 ≤ h+(w-h) := by
    rw [Nat.add_sub_of_le a.hw,ofPartition_conjugate,colLen_transpose]; exact a.width
  have ha := area_rows he
  rw [area,sum_range_add,sum_congr rfl
    (fun i hi => a.core_column (mem_range.mp hi)),sum_const,card_range,nsmul_eq_mul] at ha
  unfold area extraColumn
  linarith

theorem Window.extra_moment (a : Window Λ h w) :
    moment (w-h) (extraColumn Λ h) =
      2*(h:ℝ)*((n:ℝ)-(h:ℝ)^2) - 2*(contentSum Λ:ℝ) := by
  have he : (ofPartition Λ.conjugate).colLen 0 ≤ h+(w-h) := by
    rw [Nat.add_sub_of_le a.hw,ofPartition_conjugate,colLen_transpose]; exact a.width
  have hb : moment h (rows Λ.conjugate) = 0 := by
    have ht := pair_difference h (fun _ => (h:ℝ))
    simp only [pairs,sub_self,sum_const_zero] at ht
    refine Eq.trans ?_ ht.symm
    exact sum_congr rfl fun i hi => by rw [a.core_column (mem_range.mp hi),mul_comm]
  have ha := moment_rows he
  rw [moment,sum_range_add,show (∑ i ∈ range h, rows Λ.conjugate i *
    (rows Λ.conjugate i - 1 - 2*(i:ℝ))) = 0 from hb,zero_add,
    content_transpose,Int.cast_neg] at ha
  have hc : moment (w-h) (extraColumn Λ h) - 2*(h:ℝ)*area (w-h) (extraColumn Λ h) =
      2 * -(contentSum Λ:ℝ) := by
    rw [← ha,moment,area,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold extraColumn; push_cast; ring
  rw [a.extra_area] at hc
  linarith

theorem Window.upper_content (a : Window Λ h w) {D : ℝ}
    (hd : (w:ℝ)-h ≤ D) :
    2*(contentSum Λ:ℝ) ≤ ((n:ℝ)-(h:ℝ)^2)*(2*h+D-((n:ℝ)-(h:ℝ)^2)/D) := by
  have hm := minimum (h := w-h) (a := extraColumn Λ h)
    (fun i j hi _ => rows_anti _ _ _ (Nat.add_lt_add_left hi h))
  rw [a.extra_area,a.extra_moment,Nat.cast_sub a.hw] at hm
  have hs : 0 ≤ (n:ℝ)-(h:ℝ)^2 := sub_nonneg.mpr (by exact_mod_cast a.size.1)
  have hc : 0 ≤ (w:ℝ)-h := sub_nonneg.mpr (Nat.cast_le.mpr a.hw)
  rcases hc.eq_or_lt with he | he
  · have hw : w = h := Nat.cast_injective (sub_eq_zero.mp he.symm)
    have hx : (n:ℝ) = (h:ℝ)^2 := by
      exact_mod_cast le_antisymm (a.size.2.trans_eq (by rw [hw,sq])) a.size.1
    have ht := a.extra_moment
    rw [hw,Nat.sub_self,moment,range_zero,sum_empty,hx] at ht
    rw [hx,sub_self,zero_mul]
    linarith
  have hu : 2*(contentSum Λ:ℝ) ≤ ((n:ℝ)-(h:ℝ)^2)*(2*h+(w-h:ℝ)-
      ((n:ℝ)-(h:ℝ)^2)/(w-h:ℝ)) := by
    field_simp
    linarith
  exact hu.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (by linarith) (div_le_div_of_nonneg_left hs he hd)) hs)

theorem Window.content_nonneg (a : Window Λ h w) : 0 ≤ 2*(contentSum Λ:ℝ) := by
  have he : (h:ℝ)^2 ≤ n := by exact_mod_cast a.size.1
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr a.pos
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith [content_lower a.height,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n (α := ℝ))]

end OrdinaryLieb.Young
