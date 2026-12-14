module
public import OrdinaryLieb.InsidePrice

/-! Outside the selected set the trial has no positive offset in the
target. Two elementary reciprocal estimates suffice for both tests. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real

def slope := ((0.065:ℝ)-0.039)/(0.416-0.2285)
def line (c : ℝ) := 0.065+slope*(0.2285-c)
def outside (c : ℝ) := max 0.039 (line c)

def checkOuter (z t : ℝ) :=
  let x := z-3/8
  let q := 1/(1+x)
  LogBound.low (t*(1+z)*(1+x)/x)-0.5773+q/(1+z)
    -q*(1+(1+x)/(x*(x+2)))-t*z/(26/5)

theorem outer_param {z : ℝ} (hl : 16/9 ≤ z) (hu : z < 15/4) :
    ∃ v : ℝ, 0 ≤ v ∧ z = (16/9+15/4*v)/(1+v) ∧ z-3/8 = (101/72+27/8*v)/(1+v) := by
  let v := (z-16/9)/(15/4-z)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have hh : (15/4-z)*v = z-16/9 := mul_div_cancel₀ _ (by linarith)
  exact ⟨v,hv,by field_simp;linarith,by field_simp;linarith⟩

set_option maxHeartbeats 4500000 in
theorem outer_line {z : ℝ} (hl : 16/9 ≤ z) (hu : z ≤ 15/4) :
    4.2 * line (1/(1+(z-3/8))) ≤ checkOuter z 1 := by
  rcases hu.eq_or_lt with h|h
  · subst z
    norm_num [checkOuter,line,slope,LogBound.low,LogBound.up,LogBound.P,LogBound.Q]
  obtain ⟨v,hv,he,he'⟩ := outer_param hl h
  apply sub_nonneg.mp
  unfold checkOuter line slope LogBound.low LogBound.up LogBound.P LogBound.Q
  dsimp only
  rw [he',he]
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 4500000 in
theorem outer_const {z : ℝ} (hl : 16/9 ≤ z) (hu : z ≤ 15/4) :
    4.2 * 0.039 ≤ checkOuter z 1 := by
  rcases hu.eq_or_lt with h|h
  · subst z
    norm_num [checkOuter,line,slope,LogBound.low,LogBound.up,LogBound.P,LogBound.Q]
  obtain ⟨v,hv,he,he'⟩ := outer_param hl h
  apply sub_nonneg.mp
  unfold checkOuter LogBound.low LogBound.up LogBound.P LogBound.Q
  dsimp only
  rw [he',he]
  field_simp
  ring_nf
  positivity

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4500000 in
theorem outer_full {t z : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : t*z = 15/4) :
    t*(26/5-t)*0.065 ≤ checkOuter z t := by
  let v := z - 15/4
  have hv : 0 ≤ v := by unfold v;nlinarith
  have hj : z = 15/4+v := by unfold v;ring
  have hj' : z-3/8 = 27/8+v := by unfold v;ring
  have h1 : t = 15/(15+4*v) := by field_simp;unfold v;nlinarith
  apply sub_nonneg.mp
  unfold checkOuter LogBound.low LogBound.up LogBound.P LogBound.Q
  dsimp only
  rw [hj',hj,h1]
  field_simp
  ring_nf
  positivity

theorem outside_gap {z : ℝ} (hl : 16/9 ≤ z) :
    D 0 (z-3/8) ≤ 1/(1+z)*D 0 (0/(1+z)) := by
  have hz : 0 < z := by linarith
  have hx : 0 < z-3/8 := by linarith
  rw [D_zero hx,zero_div,D_origin,mul_one]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (A_minor hx) hx.le) 1)
  generalize h : z-3/8 = x at hx ⊢
  field_simp
  linarith [congrArg (fun a : ℝ => x*a) h]

theorem adjusted_outside {z t : ℝ} (hl : 16/9 ≤ z) (ht : 0 < t) :
    checkOuter z t ≤ adjusted 0 z (z-3/8) t := by
  let x := z-3/8
  have hz : 0 < z := by linarith
  have hx : 0 < x := by unfold x;linarith
  have hu := @LogBound.low_log (t*(1+z)*(1+x)/x) (by positivity)
  have he := A_major hx
  rw [log_div (by positivity) hx.ne',log_mul (by positivity) (by positivity),
    log_mul ht.ne' (by positivity)] at hu
  unfold adjusted reward
  rw [zero_div,L_origin,D_origin,D_zero hx,L_zero hx,add_zero,div_one]
  unfold checkOuter
  dsimp only
  change LogBound.low (t*(1+z)*(1+x)/x)-0.5773+1/(1+x)/(1+z)-
    1/(1+x)*(1+(1+x)/(x*(x+2)))-t*z/(26/5) ≤ log (1+x)+log (1+z) +
    (-eulerMascheroniConstant-(log x+A x)+(1/(1+z)*1-(1-x*A x))/(1+x))-
      t*z/(26/5)+log t
  have hc := euler_bounds.2
  rw [show -eulerMascheroniConstant-(log x+A x)+(1/(1+z)*1-(1-x*A x))/(1+x) =
    -eulerMascheroniConstant-log x+1/(1+x)/(1+z)-1/(1+x)*(1+A x) by field_simp;ring]
  rw [add_comm (1:ℝ) x] at *
  linarith only [hc,hu,mul_le_mul_of_nonneg_left he (show 0 ≤ 1/(x+1) by positivity)]

structure Scaled (z t : ℝ) : Prop where
  nonneg : 0 ≤ z
  pos : 0 < t
  le : t ≤ 1
  cap : t*z ≤ 15/4
  active : t < 1 → t*z = 15/4

theorem outer_floor {z t : ℝ} (ht : Scaled z t) (hl : 16/9 ≤ z) :
    0.2285 ≤ 1/(1+(z-3/8))/t := by
  have hx : 0 < z-3/8 := by linarith
  have := ht.pos
  rw [le_div_iff₀ ht.pos, le_div_iff₀ (by positivity)]
  linarith [ht.cap,ht.le]

theorem outside_price {z t : ℝ} (ht : Scaled z t) (hl : 16/9 ≤ z) :
    t*(26/5-t)*outside (1/(1+(z-3/8))/t) ≤ adjusted 0 z (z-3/8) t := by
  apply le_trans _ (adjusted_outside hl ht.pos)
  rcases ht.le.eq_or_lt with he|he
  · subst t
    have hu := ht.cap
    rw [one_mul] at hu
    rw [one_mul,div_one,show (26/5:ℝ)-1 = 4.2 by norm_num,outside,
      mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le (outer_const hl hu) (outer_line hl hu)
  · apply le_trans _ (outer_full ht.pos ht.le (ht.active he))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht.pos.le (by linarith))
    unfold outside line slope
    apply max_le (by norm_num)
    linarith [outer_floor ht hl]

end OrdinaryLieb.Radial
