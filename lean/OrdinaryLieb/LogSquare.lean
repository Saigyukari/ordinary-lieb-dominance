module
public import OrdinaryLieb.LogCenter
public import OrdinaryLieb.ColorProduct

/-! Sum the local error by diagonals and telescope the main terms. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open Real Finset YoungDiagram
variable {h n : ℕ}

theorem harmonic (hn : 1 ≤ n) :
    ∑ i ∈ range n, 1/((i:ℝ)+1) ≤ 1+log n := by
  induction hn with
  | refl => simp
  | @step k hk ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have he := log_le_sub_one_of_pos (show 0 < (k:ℝ)/(k+1) by positivity)
    rw [log_div hp.ne' (by positivity)] at he
    rw [show (k:ℝ)/(k+1)-1 = -(1/(k+1)) by field_simp; ring] at he
    linarith

theorem square_error (hh : 0 < h) :
    ∑ i ∈ range h, ∑ j ∈ range h, 1/(((i+j:ℕ):ℝ)+1)^2 ≤ 1+log (2*(h:ℝ)) := by
  let r := fun i j : ℕ => 1/(((i+j:ℕ):ℝ)+1)^2
  have hs : ∑ i ∈ range h, ∑ j ∈ range h, r i j ≤
      ∑ i ∈ range (2*h), ∑ j ∈ range (2*h-i), r i j := by
    refine le_trans (sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
      (range_mono (show h ≤ 2*h-i by have := mem_range.mp hi; omega))
      (fun _ _ _ => by unfold r; positivity)) ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => sum_nonneg (fun _ _ => by unfold r; positivity))
  rw [← sum_range_diag_flip] at hs
  refine hs.trans ?_
  have he := harmonic (show 1 ≤ 2*h by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ => ?_
  have hh' (j : ℕ) (hj : j ∈ range (i+1)) : r j (i-j) = 1/((i:ℝ)+1)^2 := by
    have := mem_range.mp hj
    rw [show r j (i-j) = 1/(((j+(i-j):ℕ):ℝ)+1)^2 by rfl,Nat.add_sub_of_le (by omega)]
  rw [sum_congr rfl hh',sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  field_simp

def diff (f : ℕ → ℝ) (m : ℕ) := f (m+1)-f m

theorem telescope (f : ℕ → ℝ) (h : ℕ) :
    ∑ i ∈ range h, ∑ j ∈ range h, diff (diff f) (i+j) = f (h+h)-2*f h+f 0 := by
  have hr (i : ℕ) :
      ∑ j ∈ range h, diff (diff f) (i+j) = diff f (i+h)-diff f i := by
    simpa [diff,Nat.add_assoc] using sum_range_sub (fun j => diff f (i+j)) h
  rw [sum_congr rfl (fun i _ => hr i),sum_sub_distrib]
  have he : ∑ i ∈ range h, diff f (i+h) = f (h+h)-f h := by
    simpa [diff,Nat.succ_add] using sum_range_sub (fun i => f (i+h)) h
  rw [he,show (∑ i ∈ range h, diff f i) = f h - f 0 from sum_range_sub f h]
  ring

theorem square_estimate (hh : 0 < h) :
    2*(∑ i ∈ range h, ∑ j ∈ range h, log (((i+j:ℕ):ℝ)+1)) ≤
      (h:ℝ)^2*(2*log h+4*log 2-3)+0.23*(1+log (2*(h:ℝ))) := by
  let f := fun k : ℕ => primitive k
  have he (l : ℕ) :
      2*log ((l:ℝ)+1) ≤ diff (diff f) l-3+0.23*(1/((l:ℝ)+1)^2) := by
    have ht := center l
    dsimp only at ht
    rw [add_sub_cancel_right] at ht
    simp only [f,diff,Nat.cast_succ]
    rw [← mul_div_assoc,mul_one]
    linarith
  rw [mul_sum]
  simp only [mul_sum]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he (i+j)))).trans ?_
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    telescope]
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  simp only [f,primitive,Nat.cast_add,Nat.cast_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_mul,add_zero,← two_mul (h:ℝ),log_mul (by norm_num : (2:ℝ)≠0) hp.ne']
  have ht := square_error hh
  simp only [Nat.cast_add,log_mul (by norm_num : (2:ℝ)≠0) hp.ne'] at ht
  linear_combination 0.23*ht

end OrdinaryLieb.Colors
