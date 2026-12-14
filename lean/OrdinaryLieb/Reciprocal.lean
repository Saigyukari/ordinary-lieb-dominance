module
public import OrdinaryLieb.Projection

/-! The reciprocal-moment estimate as a second radial occupation test. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset Filter
open Radial (Mean)

def V (r : ℝ) := 1+r^2/2
def ell (r : ℝ) := 1/(1+r)+r/3
def weight (r x : ℝ) := 1-r+r*x

theorem weight_pos {r x : ℝ} (hr : 0 ≤ r) (hu : r < 1) (hx : 0 ≤ x) : 0 < weight r x :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hu) (mul_nonneg hr hx)

theorem recip_moments {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    Moments γ (fun z => (factor r z)⁻¹) := by
  intro p hp
  apply (Moments.const (μ:=γ) ((1-r)⁻¹) p hp).mono
  · apply Measurable.aestronglyMeasurable
    unfold factor
    fun_prop
  refine Eventually.of_forall fun g => ?_
  have hf := factor_pos hr hu g
  have hd : 0 < 1-r := by linarith
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← one_div,← one_div]
  exact one_div_le_one_div_of_le hd (le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _)))

def reciprocal (k : ℕ) (r : ℝ) := ∫ x, x^k * (weight r x)⁻¹ ∂Radial.ν

theorem mean_recip {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (k : ℕ) :
    Mean (fun x => x^k * (weight r x)⁻¹) (reciprocal k r) := by
  refine ⟨((Radial.pow_ok k).mul_const ((1-r)⁻¹)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold weight;fun_prop) ?_, rfl⟩
  filter_upwards [Radial.pos_ae] with x hx
  have h1 := weight_pos hr hu hx.le
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (le_add_of_nonneg_right (by positivity))

theorem mean_weight (r : ℝ) (k : ℕ) :
    Mean (fun x => x^k * weight r x) ((1+k*r)*k.factorial) := by
  have h := ((Mean.pow k).mul (1-r)).add ((Mean.pow (k+1)).mul r)
  have he : (1+(k:ℝ)*r)*k.factorial = (1-r)*k.factorial+r*(k+1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [he]
  exact h.congr fun x _ => by unfold weight;ring

theorem Jensen_recip {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (k : ℕ) :
    (k.factorial:ℝ)/(1+k*r) ≤ reciprocal k r := by
  let a := 1/(1+(k:ℝ)*r)
  have h := ((Mean.pow k).mul (2*a)).sub ((mean_weight r k).mul (a^2))
  apply le_trans (le_of_eq ?_) (h.le (mean_recip hr hu k) ?_)
  · unfold a;field_simp;ring
  intro x hx
  have hh := weight_pos hr hu hx.le
  rw [← div_eq_mul_inv, le_div_iff₀ hh]
  nlinarith only [mul_nonneg (pow_nonneg hx.le k) (sq_nonneg (1-a*weight r x))]

theorem affine_recip {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (k : ℕ) (a b : ℝ) :
    2*a*k.factorial + 2*b*(k+1).factorial -
    (a^2*((1+k*r)*k.factorial) + 2*a*b*((1+(k+1:ℕ)*r)*(k+1).factorial) +
      b^2*((1+(k+2:ℕ)*r)*(k+2).factorial)) ≤ reciprocal k r := by
  have h1 := ((Mean.pow k).mul (2*a)).add ((Mean.pow (k+1)).mul (2*b))
  have h2 := (((mean_weight r k).mul (a^2)).add ((mean_weight r (k+1)).mul (2*a*b))).add
    ((mean_weight r (k+2)).mul (b^2))
  apply (h1.sub h2).le (mean_recip hr hu k)
  intro x hx
  have hh := weight_pos hr hu hx.le
  rw [← div_eq_mul_inv, le_div_iff₀ hh]
  rw [pow_succ x (k+1),pow_succ x k]
  linarith only [mul_nonneg (pow_nonneg hx.le k) (sq_nonneg (1-(a+b*x)*weight r x))]

theorem reciprocal_le {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (k : ℕ) :
    (V r-(k:ℝ)*r*ell r)*k.factorial ≤ reciprocal k r := by
  match k with
  | 0 =>
    let D := 1+2*r-r^2
    have hD : 0 < D := by unfold D;nlinarith
    apply le_trans _ (affine_recip hr hu 0 ((1+3*r)/D) (-r/D))
    norm_num [V,Nat.factorial]
    field_simp
    unfold D
    nlinarith only [mul_nonneg hD.le (mul_nonneg (sq_nonneg r) (sq_nonneg (r-1)))]
  | 1 =>
    let D := 1+4*r+r^2
    have hD : 0 < D := by unfold D;positivity
    apply le_trans _ (affine_recip hr hu 1 ((1+5*r)/D) (-r/D))
    norm_num [V,ell,Nat.factorial]
    field_simp
    unfold D
    nlinarith only [mul_nonneg hD.le (mul_nonneg (sq_nonneg r)
      (mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ r^2+6*r+11 by positivity)))]
  | k+2 =>
    apply le_trans _ (Jensen_recip hr hu _)
    rw [div_eq_mul_one_div,mul_comm (V _ - _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : (2:ℝ) ≤ ((k+2:ℕ):ℝ) := by push_cast;linarith
    have hn : 1-((k+2:ℕ):ℝ)*r/(1+r) ≤ 1/(1+((k+2:ℕ):ℝ)*r) := by
      field_simp
      nlinarith only [mul_nonneg (show 0 ≤ ((k+2:ℕ):ℝ)*(((k+2:ℕ):ℝ)-1) by nlinarith)
        (sq_nonneg r)]
    apply le_trans _ hn
    unfold V ell
    rw [mul_add,← mul_div_assoc,mul_one]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg r),sq_nonneg r]

end OrdinaryLieb.Gauss
