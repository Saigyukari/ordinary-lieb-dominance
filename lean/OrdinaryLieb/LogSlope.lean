module
public import OrdinaryLieb.DistinctMarks

/-! Both profile comparisons follow from one logarithmic tangent inequality. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


open Real
variable {a c e y : ℝ}
def bump (a c : ℝ) := 1+c/a
def slope (a c : ℝ) := c/(a*(a+c))

theorem bump_eq (ha : 0 < a) (c : ℝ) : bump a c = (a+c)/a := one_add_div ha.ne'
theorem bump_pos (ha : 0 < a) (hc : 0 ≤ c) : 0 < bump a c := by unfold bump;positivity
theorem bump_le (ha : 0 < a) (he : a ≤ e) (hc : 0 ≤ c) : bump e c ≤ bump a c :=
  add_le_add_right (div_le_div_of_nonneg_left hc ha he) _
theorem slope_nonneg (ha : 0 < a) (hc : 0 ≤ c) : 0 ≤ slope a c := by unfold slope;positivity
theorem slope_pos (ha : 0 < a) (hc : 0 < c) : 0 < slope a c := by unfold slope;positivity
theorem slope_le (ha : 0 < a) (he : a ≤ e) (hc : 0 ≤ c) : slope e c ≤ slope a c :=
  div_le_div_of_nonneg_left hc (by positivity)
    (mul_le_mul he (by linarith) (by positivity) (by linarith))

theorem log_lower (hx : 0 < x) (hy : 0 < y) :
    log x + (1-x/y) ≤ log y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

theorem log_bump (ha : 0 < a) (he : 0 < e) (hc : 0 ≤ c) :
    log (bump a c) - slope a c * (e-a) ≤ log (bump e c) := by
  refine le_trans ?_ (log_lower (bump_pos ha hc) (bump_pos he hc))
  rw [bump_eq ha,bump_eq he,slope]
  field_simp
  nlinarith only [mul_nonneg hc (sq_nonneg (e-a))]

theorem log_line (hx : 0 < x) (hy : 0 < y) (h : log x + t ≤ log y) :
    x * (1+t) ≤ y := by
  have ha := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at ha
  rw [mul_comm,← le_div_iff₀ hx];linarith

def payBase (q i : ℕ) := (q:ℝ)-i
theorem payBase_pos (hi : i < q) : 0 < payBase q i := sub_pos.mpr (by exact_mod_cast hi)

theorem factor_bump (hi : i < q) (hx : 0 ≤ x) (s : ℕ) :
    factor q (q+s) i x = bump (payBase q i) s / bump (payBase q i + x) s := by
  have ha := payBase_pos hi
  rw [bump_eq ha,bump_eq (by linarith)]
  unfold factor payBase
  push_cast
  rw [show (q:ℝ)+s-i=(q:ℝ)-i+s by ring,add_right_comm _ (s:ℝ) x]
  rw [div_eq_mul_inv _ (_/_),inv_div,mul_comm]

theorem factor_le (hi : i < q) (hx : 0 ≤ x) (he : x ≤ y) (s : ℕ) :
    factor q (q+s) i x ≤ factor q (q+s) i y := by
  have ha := payBase_pos hi
  rw [factor_bump hi hx,factor_bump hi (hx.trans he)]
  exact div_le_div_of_nonneg_left (bump_pos ha (by positivity)).le
    (bump_pos (by linarith) (by positivity)) (bump_le (by linarith) (by linarith) (by positivity))

end OrdinaryLieb.Spectral
