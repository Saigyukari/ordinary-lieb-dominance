module
public import OrdinaryLieb.RowScalar

/-! Directed weights for summing row inequalities without a worst-site loss. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss

def scale (t : ℝ) := d*ρ*t/2
def Y (r t : ℝ) := 1/(1+U r*scale t)
def penalty (t s : ℝ) := 0.313*d*t*s/4
def net (r t s : ℝ) := R r-penalty t s*(U r)^2
def edgePrice (r t s : ℝ) := t*s*Y r t*net r t s
def spare (r t x : ℝ) := x-Y r t*(x-correction r x)

variable {r t s x : ℝ}

theorem scale_nn (ht : 0 ≤ t) : 0 ≤ scale t := by unfold scale d ρ; positivity

theorem Y_pos (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) : 0 < Y r t := by
  have := scale_nn ht
  have := U_nn hr hu
  unfold Y
  positivity

theorem Y_eq (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    Y r t*(1+U r*scale t) = 1 := by
  have := scale_nn ht
  have := U_nn hr hu
  exact one_div_mul_cancel (by positivity)

theorem spare_eq (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    spare r t x = Y r t*(U r*scale t*x+correction r x) := by
  unfold spare
  linear_combination -x * Y_eq hr hu ht

theorem spare_nn (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ spare r t x := by
  rw [spare_eq hr hu ht]
  exact mul_nonneg (Y_pos hr hu ht).le
    (add_nonneg (mul_nonneg (mul_nonneg (U_nn hr hu) (scale_nn ht)) hx) (corr_nn hr hu hx))

theorem penalty_bounds (ht : 0 ≤ t) (ht' : t ≤ ρ) (hs : 0 ≤ s) (hs' : s ≤ ρ) :
    0 ≤ penalty t s ∧ penalty t s ≤ 0.211 := by
  unfold penalty d
  constructor
  · positivity
  have hh := mul_le_mul ht' hs' hs rho_pos.le
  unfold ρ at hh
  linarith only [hh]

theorem net_nn (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ ρ)
    (hs : 0 ≤ s) (hs' : s ≤ ρ) : 0 ≤ net r t s := by
  unfold net
  have hh := mul_le_mul_of_nonneg_right (penalty_bounds ht ht' hs hs').2 (sq_nonneg (U r))
  linarith only [hh,U_sq hr hu,R_nn hr hu]

theorem B_balance (hr : 0 ≤ r) (hu : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ ρ) :
    B r*d*ρ*s*Y r s ≤ 1 := by
  have hc : (B r-U r/2)*d*ρ*ρ ≤ 1 := by rw [mul_assoc _ ρ ρ,← sq];exact U_gap hr hu
  have h : (B r-U r/2)*d*ρ*s ≤ 1 := by
    rcases le_total ((B r-U r/2)*d*ρ) 0 with hh|hh
    · exact (mul_nonpos_of_nonpos_of_nonneg hh hs).trans zero_le_one
    exact (mul_le_mul_of_nonneg_left hs' hh).trans hc
  have he := Y_eq hr hu hs
  unfold scale at he
  linarith only [he,mul_le_mul_of_nonneg_right h (Y_pos hr hu hs).le]

theorem weighted_shift (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ ρ)
    (hs : 0 ≤ s) (hs' : s ≤ ρ) :
    B r*s*(Y r s-Y r t) ≤ U r/2*(ρ-s)*Y r t := by
  have hd : Y r s-Y r t = Y r t*Y r s*U r*d*ρ/2*(t-s) := by
    have h1 := Y_eq hr hu ht
    have h2 := Y_eq hr hu hs
    unfold scale at h1 h2
    linear_combination -Y r s*h1+Y r t*h2
  rw [hd]
  have hh := B_balance hr hu hs hs'
  have hB := B_nn hr hu
  have hY := Y_pos hr hu hs
  have h0 := rho_pos
  have h1 := d_pos
  have he : B r*d*ρ*s*Y r s*(t-s) ≤ ρ-s := by
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ht' s) (by positivity :
      0 ≤ B r*d*ρ*s*Y r s)).trans (mul_le_of_le_one_left (sub_nonneg.mpr hs') hh)
  linarith only [mul_le_mul_of_nonneg_left he
    (mul_nonneg (U_nn hr hu) (Y_pos hr hu ht).le)]

theorem edge_estimate (hr : 0 < r) (hu : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ ρ)
    (hs : 0 ≤ s) (hs' : s ≤ ρ) (hx : 0 ≤ x) :
    r*edgePrice r t s ≤
      t*s*(Y r t*r*R r-(A r*Y r t+B r*Y r s)*x) + spare r t x/d := by
  have h0 := d_pos
  have h1 := U_nn hr.le hu
  have hY := Y_pos hr.le hu ht
  have hk : (1-r)*(U r*d*t*s/2) ≤ 0.37632 := by
    have he := mul_le_mul (U_res hr.le hu) (mul_le_mul ht' hs' hs rho_pos.le)
      (mul_nonneg ht hs) (by norm_num)
    unfold d ρ at *
    linarith only [he]
  have hh := loss_square hr hu hx (by positivity) hk
  have hB := weighted_shift hr.le hu ht ht' hs hs'
  have hA : A r = U r-B r := by unfold U;ring
  rw [spare_eq hr.le hu ht,edgePrice,net,penalty,scale,hA]
  apply le_of_mul_le_mul_left _ h0
  rw [mul_add d, mul_div_cancel₀ _ h0.ne']
  linarith only [mul_le_mul_of_nonneg_left hh hY.le,
    mul_le_mul_of_nonneg_left hB (show 0 ≤ d*t*x by positivity)]

end OrdinaryLieb.Gauss
