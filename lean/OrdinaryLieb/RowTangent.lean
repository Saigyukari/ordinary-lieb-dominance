module
public import OrdinaryLieb.RowPrimitives

/-! An explicit tangent to the reciprocal. Its error is controlled by a
single square, so no cubic moment integral is needed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real

def Z (t : ℝ) := 1+0.468*scale t
def credit (t s r : ℝ) :=
  t*s/Z t * ((mass r-penalty t s*second r) +
    scale t/Z t*(0.468*mass r-mixed r+penalty t s*0.468*(second r-0.468*first r)))
def slope (t s r : ℝ) :=
  t*s/Z t * (net r t s +
    scale t/Z t*(0.468*R r-U r*R r+penalty t s*0.468*((U r)^2-0.468*U r)))

variable {r t s : ℝ}

theorem Z_pos (ht : 0 ≤ t) : 0 < Z t := by
  have := scale_nn ht
  unfold Z
  positivity

theorem credit_deriv (t s : ℝ) (hr : 0 ≤ r) : HasDerivAt (credit t s) (slope t s r) r := by
  have h := mass_deriv hr
  have hh := second_deriv hr
  exact ((h.sub (hh.const_mul (penalty t s))).add
    ((((h.const_mul 0.468).sub (mixed_deriv hr)).add
      ((hh.sub ((first_deriv hr).const_mul 0.468)).const_mul (penalty t s*0.468))).const_mul
      (scale t/Z t))).const_mul (t*s/Z t)

theorem tangent_Y (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    1/Z t*(1+scale t/Z t*(0.468-U r)) ≤ Y r t := by
  have := Z_pos ht
  have := U_nn hr hu
  have := scale_nn ht
  unfold Y
  field_simp
  unfold Z
  linarith only [sq_nonneg (scale t*(0.468-U r))]

theorem slope_le (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ ρ)
    (hs : 0 ≤ s) (hs' : s ≤ ρ) : slope t s r ≤ edgePrice r t s := by
  have hc := (penalty_bounds ht ht' hs hs').1
  have hh : 0.468*R r-U r*R r+penalty t s*0.468*((U r)^2-0.468*U r) ≤
      (0.468-U r)*net r t s := by
    unfold net
    linarith only [mul_nonneg (mul_nonneg hc (U_nn hr hu)) (sq_nonneg (U r-0.468))]
  unfold slope edgePrice
  have := scale_nn ht
  have := Z_pos ht
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ scale t/Z t)) (net r t s))
    (by positivity : 0 ≤ t*s/Z t))
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tangent_Y hr hu ht)
    (mul_nonneg ht hs)) (net_nn hr hu ht ht' hs hs')
  exact le_trans (le_of_eq (by ring)) he

def fee (t s : ℝ) := t*s*(23/120-0.066675*t*s)

theorem fee_nn (ht : 0 ≤ t) (ht' : t ≤ ρ) (hs : 0 ≤ s) (hs' : s ≤ ρ) : 0 ≤ fee t s := by
  have hh := mul_le_mul ht' hs' hs rho_pos.le
  unfold ρ at hh
  exact mul_nonneg (mul_nonneg ht hs) (by linarith)

theorem credit_value (ht : 0 ≤ t) (ht' : t ≤ ρ) (hs : 0 ≤ s) (hs' : s ≤ ρ) :
    fee t s/Z t ≤ credit t s 1-credit t s 0 := by
  have hc := (penalty_bounds ht ht' hs hs').1
  have := Z_pos ht
  have he : 0 ≤ (0.468*mass 1-mixed 1+penalty t s*0.468*(second 1-0.468*first 1))-
      (0.468*mass 0-mixed 0+penalty t s*0.468*(second 0-0.468*first 0)) := by
    have hh : 0 ≤ second 1-second 0-0.468*(first 1-first 0) :=
      by linarith only [second_value.1,first_value]
    linarith only [mul_nonneg hc hh,mass_value,mixed_value]
  have hm : 23/120-0.066675*t*s ≤
      (mass 1-penalty t s*second 1)-(mass 0-penalty t s*second 0) := by
    have hh := mul_le_mul_of_nonneg_left second_value.2 hc
    unfold penalty d at *
    linarith only [hh,mass_value,mul_nonneg ht hs]
  have hk := mul_nonneg (div_nonneg (scale_nn ht) (Z_pos ht).le) he
  rw [credit,credit,← mul_sub,fee,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ t*s/Z t)
  linarith only [hk,hm]

theorem pair_credit (ht : 0 ≤ t) (ht' : t ≤ ρ) (hs : 0 ≤ s) (hs' : s ≤ ρ) :
    2*Radial.J t s ≤ credit t s 1-credit t s 0+(credit s t 1-credit s t 0) := by
  apply le_trans _ (add_le_add (credit_value ht ht' hs hs') (credit_value hs hs' ht ht'))
  have h1 := Z_pos ht
  have h2 := Z_pos hs
  have hh : 2*(1+0.39312*(t+s)) = Z t + Z s := by unfold Z scale d ρ;ring
  rw [show fee s t = fee t s by unfold fee;ring]
  change 2*(fee t s/(1+0.39312*(t+s))) ≤ _
  rw [show 1+0.39312*(t+s)=(Z t+Z s)/2 by linarith only [hh]]
  field_simp
  linarith only [mul_nonneg (fee_nn ht ht' hs hs') (sq_nonneg (Z t-Z s))]

end OrdinaryLieb.Gauss
