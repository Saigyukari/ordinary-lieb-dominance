module
public import OrdinaryLieb.LogChoose
public import OrdinaryLieb.EightLines

/-! One tangent in the relative area z controls the full range of
the content product. The two endpoints suffice. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy.Line
open Real Colors
variable {p : Line} {x H : ℝ}

def coef (p : Line) := (2+p.t)*0.6932
def fee (p : Line) := p.coef*p.h₀ - 0.549 - 0.918 + 0.23*(1+0.6932) -
  1.27*(LogBound.low (p.h₀/16)+4*0.6931)
def surplus (p : Line) (x : ℝ) :=
  (1+x)*(1-log 2-p.U-(1+p.δ)*log (1+x)) + 4*log 2-3+p.fee/p.N + 2*x*log (mean p.t x)
def plane (p : Line) (x : ℝ) :=
  (1+x)*(1-log 2-p.U-(1+p.δ)*log (1+p.z)) - (1+p.δ)*(x-p.z) +
    4*log 2-3+p.fee/p.N + 2*x*log (mean p.t p.z)+p.z*(p.z-x)/(p.t*mean p.t p.z)
def testPlane (p : Line) (x : ℝ) :=
  (1+x)*(1-0.6931-p.U-(1+p.δ)*LogBound.low (1+p.z)) - (1+p.δ)*(x-p.z) +
    4*0.6932-3+p.fee/p.N + 2*x*LogBound.up (mean p.t p.z)+p.z*(p.z-x)/(p.t*mean p.t p.z)

structure PlaneTest (p : Line) : Prop where
  tp : 0 < p.t
  zp : 0 ≤ p.z
  zt : p.z ≤ p.t
  correction : p.coef*p.h₀ ≤ 2*p.fee
  start : p.testPlane 0 ≤ 0
  stop : p.testPlane p.t ≤ 0

set_option maxHeartbeats 2000000 in
theorem Listed.test (e : p.Listed) : PlaneTest p := by
  cases e <;> constructor <;> norm_num [testPlane,coef,fee,N,mean,LogBound.low,LogBound.up,
    LogBound.P,LogBound.Q,row13,row14,row15,row16,row17,row18,row22,row25]

theorem Listed.fee_bound (e : p.Listed) (hH : p.h₀ ≤ H) :
    (2+p.t)*H*log 2 - log H/2 - 0.549 - log H - 0.918 + 0.23*(1+log (2*H))
      ≤ H^2*(p.fee/p.N) := by
  have hh : 0 < p.h₀ := by linarith [e.analytic.H]
  have hp := hh.trans_le hH
  have ht := e.test.tp
  have hc : 0 < p.coef := by unfold coef; positivity
  have hu := e.test.correction
  have hf : 0 ≤ p.fee := by linarith [mul_pos hc hh]
  have hl : LogBound.low (p.h₀/16)+4*0.6931 ≤ log H := by
    have ha := LogBound.low_log (show 0 < p.h₀/16 by positivity)
    rw [log_div hh.ne' (by norm_num),show (16:ℝ) = 2^4 by norm_num,log_pow] at ha
    push_cast at ha
    linarith only [ha,log_two.1,log_le_log hh hH]
  have hg : (2+p.t)*H*log 2 ≤ p.coef*H := by
    unfold coef
    linarith only [mul_le_mul_of_nonneg_left log_two.2 (show 0 ≤ (2+p.t)*H by positivity)]
  rw [log_mul (by norm_num) hp.ne']
  refine le_trans (b := p.fee+p.coef*(H-p.h₀)) ?_ ?_
  · unfold fee
    linarith only [hg,hl,log_two.2]
  unfold N
  field_simp
  linear_combination (H-p.h₀)*p.h₀*hu+ p.fee*sq_nonneg (H-p.h₀)

theorem Listed.plane_bound (e : p.Listed) (hx : 0 ≤ x) (hr : x ≤ p.t) :
    p.surplus x ≤ p.plane x := by
  have d := e.test
  have ha := d.zp
  have hb := d.tp
  have hm := mean_pos hb d.zt
  have hg := ent_tangent (show 0 ≤ 1+x by positivity) (show 0 < 1+p.z by positivity)
  unfold ent at hg
  have hv := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+p.δ by linarith [e.analytic.min])
  have hl : 2*x*log (mean p.t x) ≤
      2*x*log (mean p.t p.z)+p.z*(p.z-x)/(p.t*mean p.t p.z) := by
    have he := log_tangent (mean_pos hb hr) hm
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*x)).trans ?_
    rw [mul_add,add_le_add_iff_left]
    field_simp
    unfold mean
    field_simp
    nlinarith [sq_nonneg (p.z-x)]
  unfold surplus plane
  linarith only [hv,hl]

theorem Listed.test_bound (e : p.Listed) (hx : 0 ≤ x) : p.plane x ≤ p.testPlane x := by
  have h₁ := e.test.zp
  have h₂ := e.analytic.dpos
  have hl := LogBound.low_log (show 0 < 1+p.z by positivity)
  have hu := LogBound.log_up (mean_pos e.test.tp e.test.zt)
  unfold plane testPlane
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (1+x)*(1+p.δ) by positivity),
    mul_le_mul_of_nonneg_left hu hx,mul_le_mul_of_nonneg_left log_two.1
      (show 0 ≤ 1+x by positivity),log_two.2]

theorem Listed.surplus_le (e : p.Listed) (hx : 0 ≤ x) (hr : x ≤ p.t) :
    p.surplus x ≤ 0 := by
  refine ((e.plane_bound hx hr).trans (e.test_bound hx)).trans ?_
  apply nonpos_of_mul_nonpos_right _ e.test.tp
  have ha := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) e.test.start
  have hb := mul_nonpos_of_nonneg_of_nonpos hx e.test.stop
  unfold testPlane at *
  linear_combination ha+hb

end OrdinaryLieb.Energy.Line
