module
public import OrdinaryLieb.Branching

/-! A pairwise identity for row sums. It applies to a skew complement
with no assumption on how the deleted boxes are distributed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Rows
open Finset

def pairs (h : ℕ) (f : ℕ → ℕ → ℝ) := ∑ j ∈ range h, ∑ i ∈ range j, f i j
def area (h : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range h, a i
def moment (h : ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ range h, a i * (a i - 1 - 2 * (i:ℝ))

theorem pair_step (h : ℕ) (f : ℕ → ℕ → ℝ) :
    pairs (h+1) f = pairs h f + ∑ i ∈ range h, f i h := sum_range_succ _ h

theorem pair_add (h : ℕ) (f g : ℕ → ℕ → ℝ) :
    pairs h (fun i j => f i j + g i j) = pairs h f + pairs h g := by
  simp only [pairs,sum_add_distrib]

theorem pair_sub (h : ℕ) (f g : ℕ → ℕ → ℝ) :
    pairs h (fun i j => f i j - g i j) = pairs h f - pairs h g := by
  simp only [pairs,sum_sub_distrib]

theorem pair_mul (h : ℕ) (t : ℝ) (f : ℕ → ℕ → ℝ) :
    pairs h (fun i j => t * f i j) = t * pairs h f := by simp only [pairs,mul_sum]

theorem pair_fst (h : ℕ) (a : ℕ → ℝ) :
    pairs h (fun i _ => a i) = ∑ i ∈ range h, ((h:ℝ)-1-i) * a i := by
  induction h with
  | zero => simp [pairs]
  | succ h ih =>
    rw [pair_step,ih,← sum_add_distrib,sum_range_succ]
    push_cast
    rw [add_sub_cancel_right,sub_self,zero_mul,add_zero]
    exact sum_congr rfl fun _ _ => by ring

theorem pair_snd (h : ℕ) (a : ℕ → ℝ) :
    pairs h (fun _ j => a j) = ∑ j ∈ range h, (j:ℝ) * a j := by
  simp [pairs]

theorem pair_difference (h : ℕ) (a : ℕ → ℝ) :
    pairs h (fun i j => a i - a j) = ∑ i ∈ range h, ((h:ℝ)-1-2*i) * a i := by
  rw [pair_sub,pair_fst,pair_snd,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_both (h : ℕ) (a : ℕ → ℝ) :
    pairs h (fun i j => a i + a j) = ((h:ℝ)-1) * ∑ i ∈ range h, a i := by
  rw [pair_add,pair_fst,pair_snd,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_square (h : ℕ) (a : ℕ → ℝ) :
    pairs h (fun i j => (a i - a j)^2) =
    (h:ℝ) * (∑ i ∈ range h, a i ^ 2) - (area h a)^2 := by
  induction h with
  | zero => simp [pairs,area]
  | succ h ih =>
    rw [pair_step,ih,area,area,sum_range_succ (fun i => a i ^ 2),
      sum_range_succ a h]
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    ring

theorem pair_nonneg {h : ℕ} {f : ℕ → ℕ → ℝ}
    (he : ∀ i j : ℕ, i < j → j < h → 0 ≤ f i j) : 0 ≤ pairs h f :=
  sum_nonneg fun j hj => sum_nonneg fun i hi => he i j (mem_range.mp hi) (mem_range.mp hj)

theorem minimum {h : ℕ} {a : ℕ → ℝ} (hd : ∀ i j : ℕ, i < j → j < h → a j ≤ a i) :
    (area h a)^2 ≤ (h:ℝ) * (moment h a + h * area h a) := by
  have he := pair_nonneg (h := h) (f := fun i j => a i - a j)
    (fun i j hi hj => sub_nonneg.mpr (hd i j hi hj))
  have hs := pair_nonneg (h := h) (f := fun i j => (a i - a j)^2)
    (fun _ _ _ _ => sq_nonneg _)
  rw [pair_square] at hs
  have ha : moment h a + (h:ℝ) * area h a =
      (∑ i ∈ range h, a i^2) + pairs h (fun i j => a i - a j) := by
    rw [moment,area,pair_difference,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ha,mul_add]
  exact le_add_of_le_of_nonneg (sub_nonneg.mp hs) (mul_nonneg (by positivity) he)


theorem two_rows (x y u v h : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ h) (h₁ : y+v ≤ x+u) (h₂ : h ≤ y+v) :
    0 ≤ (x-y)^2 + h*(x-y) + (x*u+y*v) := by
  rcases le_total y x with hl | hl
  · have hz : 0 ≤ x-y := by linarith
    positivity
  have hi : y-x ≤ u := by linarith
  have hm : h-(y-x) ≤ v+x := by linarith
  have hf : (y-x)*(h-(y-x)) ≤ (y-x)*(v+x) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hi hx, mul_nonneg hx hv]

theorem skew {h : ℕ} {r u : ℕ → ℝ}
    (hr : ∀ i, i < h → 0 ≤ r i) (hu : ∀ i, i < h → 0 ≤ u i)
    (hd : ∀ i j, i < j → j < h → r j+u j ≤ r i+u i)
    (hp : ∀ j, j < h → (h:ℝ) ≤ r j+u j) :
    ((h:ℝ)+1) * (∑ i ∈ range h, r i*u i) ≤
      h * (moment h (fun i => r i+u i) - moment h u + h * area h r) - (area h r)^2 := by
  have hb := pair_nonneg (h := h) (f := fun i j =>
      (r i-r j)^2 + h*(r i-r j) + (r i*u i+r j*u j)) fun i j hi hj =>
    two_rows _ _ _ _ _ (hr i (lt_trans hi hj)) (hr j hj) (hu i (lt_trans hi hj))
      (hu j hj) (by positivity) (hd i j hi hj) (hp j hj)
  rw [pair_add,pair_add,pair_square,pair_mul,pair_both h (fun i => r i*u i)] at hb
  have ha : moment h (fun i => r i+u i) - moment h u + (h:ℝ)*area h r =
      (∑ i ∈ range h, r i^2) + 2 * (∑ i ∈ range h, r i*u i) +
      pairs h (fun i j => r i-r j) := by
    simp only [moment,area,pair_difference,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ha]
  linarith

theorem skew_abs {h : ℕ} {r u : ℕ → ℝ}
    (hr : ∀ i, i < h → 0 ≤ r i) (hu : ∀ i, i < h → 0 ≤ u i)
    (hd : ∀ i j, i < j → j < h → r j+u j ≤ r i+u i)
    (hp : ∀ j, j < h → (h:ℝ) ≤ r j+u j)
    (hs : ∀ i j, i < j → j < h → u j ≤ u i)
    (hh : 0 < h) :
    |moment h u| ≤ moment h (fun i => r i+u i) + area h r * (h - area h r / h) := by
  have hhr : 0 < (h:ℝ) := by positivity
  have hb := skew hr hu hd hp
  have hc : 0 ≤ (∑ i ∈ range h, r i*u i) :=
    sum_nonneg fun i hi => mul_nonneg (hr i (mem_range.mp hi)) (hu i (mem_range.mp hi))
  have hA : area h (fun i => r i+u i) = area h r + area h u := sum_add_distrib
  have hB : (h:ℝ)^2 ≤ area h (fun i => r i+u i) := by
    have hf := sum_le_sum (s := range h) (fun i hi => hp i (mem_range.mp hi))
    simpa only [area,sum_const,card_range,nsmul_eq_mul,← pow_two] using hf
  have hC : 0 ≤ area h u := sum_nonneg fun i hi => hu i (mem_range.mp hi)
  have he := minimum (a := fun i => r i+u i) hd
  rw [hA] at he hB
  apply abs_le.mpr
  constructor
  · field_simp
    nlinarith [minimum hs, mul_le_mul_of_nonneg_left hB hC]
  · field_simp
    linarith [mul_nonneg (show 0 ≤ (h:ℝ)+1 by positivity) hc]

end OrdinaryLieb.Rows
