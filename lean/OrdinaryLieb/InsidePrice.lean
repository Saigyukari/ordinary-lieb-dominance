module
public import OrdinaryLieb.RationalMoments
public import OrdinaryLieb.Thinning

/-! A uniform lower price for selected labels from a single affine trial. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real

def adjusted (y z x t : ℝ) := log ((1+x)/(1+y))+log (1+z) +
  reward (1/(1+z)) (y/(1+z)) x - t*z/(26/5) + log t

def inside (c : ℝ) := 0.014*(4/5-c)+0.15*(4/5-c)^2

def checkGap (z : ℝ) :=
  let b := (1/4)/(1+z)
  let x := 1/4+z
  (1-1.3408/4+(1/4-b)*lowerR b)/(1+z)-1+1.3408/4+z*lowerR x

def checkPrice (z : ℝ) :=
  let b := (1/4)/(1+z)
  let x := 1/4+z
  let q := 1/(1+x)
  let m := 1.3408+(1/4-b)*lowerD b
  m+q*((1-b*m)/(1+z)-1-1.3408+z*lowerD x)-LogBound.up (5*x/(1+x))
    -z/(26/5)-4.2*inside q

theorem inside_gap_test {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 16/9) : 0 ≤ checkGap z := by
  obtain ⟨u,v,hu,hv,hh,he⟩ := homogeneous (by norm_num : (0:ℝ)<16/9) hz hz'
  rw [he]
  unfold checkGap lowerR
  dsimp only
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
theorem inside_price_test {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 16/9) : 0 ≤ checkPrice z := by
  obtain ⟨u,v,hu,hv,hh,he⟩ := homogeneous (by norm_num : (0:ℝ)<16/9) hz hz'
  rw [he]
  unfold checkPrice lowerD inside LogBound.up LogBound.P LogBound.Q
  dsimp only
  field_simp
  ring_nf
  positivity

theorem inside_gap {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 16/9) :
    D 0 (1/4+z) ≤ 1/(1+z)*D 0 ((1/4)/(1+z)) := by
  let x := 1/4 + z
  let b := (1/4)/(1+z)
  have hx : 0 < x := by unfold x; positivity
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1/4 := div_le_self (by norm_num) (by linarith)
  have hu : 0 ≤ e - 1.3408 := sub_nonneg.mpr anchor.1
  have hp : 0 ≤ 1-1/(1+z) := sub_nonneg.mpr (div_le_self zero_le_one (by linarith))
  rw [D_zero hx,D_zero hb,A_shift' hx,A_shift' hb]
  rw [show x-1/4 = z by unfold x;ring]
  have hc := inside_gap_test hz hz'
  change 0 ≤ (1-1.3408/4+(1/4-b)*lowerR b)/(1+z)-1+1.3408/4+z*lowerR x at hc
  rw [div_eq_inv_mul] at hc
  simp only [one_div] at hp ⊢
  linarith only [hc,mul_nonneg hu hp,mul_le_mul_of_nonneg_left (lowerR_le hx) hz,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lowerR_le hb) (sub_nonneg.mpr hb'))
      (show 0 ≤ (1+z)⁻¹ by positivity)]

theorem adjusted_inside {z : ℝ} (hz : 0 ≤ z) :
    let x := 1/4+z
    let b := (1/4)/(1+z)
    let q := 1/(1+x)
    adjusted (1/4) z x 1 =
      A b+q*((1-b*A b)/(1+z)-1-A x)-log (5*x/(1+x))-z/(26/5) := by
  let x := 1/4 + z
  let b := (1/4)/(1+z)
  have hx : 0 < x := by unfold x; positivity
  have hb : 0 < b := by unfold b; positivity
  have hl : log ((1+x)/(1+1/4))+log (1+z)+log b - log x =
      -log (5*x/(1+x)) := by
    rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) hb.ne',
      ← log_div (by positivity) hx.ne',← log_inv]
    congr 1
    unfold b
    field_simp
    ring
  dsimp only
  unfold adjusted reward
  rw [L_zero hb,L_zero hx,D_zero hx,D_zero hb,log_one]
  apply sub_eq_zero.mp
  rw [show log ((1+(1/4+z))/(1+1/4)) + log (1+z) =
    -log (5*x/(1+x))-log b+log x by linarith only [hl]]
  change _ + (log b + A b - (log x + A x) + (1/(1+z)*(1-b*A b)-(1-x*A x))/(1+x))
    - _ + 0 - (A b + 1/(1+x)*((1-b*A b)/(1+z)-1-A x)-log (5*x/(1+x))-z/(26/5)) = 0
  field_simp
  ring

theorem inside_price {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 16/9) :
    4.2 * inside (1/(1+(1/4+z))) ≤ adjusted (1/4) z (1/4+z) 1 := by
  let x := 1/4 + z
  let b := (1/4)/(1+z)
  let q := 1/(1+x)
  have hx : 0 < x := by unfold x; positivity
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1/4 := div_le_self (by norm_num) (by linarith)
  have hq : 0 ≤ q := by unfold q; positivity
  have he : 0 ≤ 1-q*b/(1+z)-q := by
    have hx' : b/(1+z) ≤ x :=
      (div_le_self hb.le (by linarith)).trans (hb'.trans (le_add_of_nonneg_right hz))
    unfold q
    field_simp at hx' ⊢
    linarith
  have ha := add_nonneg he hq
  have hc := inside_price_test hz hz'
  dsimp only [checkPrice] at hc
  rw [adjusted_inside hz, A_shift hb, A_shift hx]
  have h1 := mul_nonneg he (sub_nonneg.mpr (show 1.3408 ≤ e from anchor.1))
  have h2 := mul_le_mul_of_nonneg_left (lowerD_le hb) (mul_nonneg ha (sub_nonneg.mpr hb'))
  have h3 := mul_le_mul_of_nonneg_left (lowerD_le hx) (mul_nonneg hq hz)
  have h4 := LogBound.log_up (show 0 < 5*x/(1+x) by positivity)
  unfold q at *
  unfold x b at *
  simp only [div_eq_mul_inv] at h1 h2 h3 hc h4 ⊢
  linarith only [h1,h2,h3,h4,hc]

end OrdinaryLieb.Radial
