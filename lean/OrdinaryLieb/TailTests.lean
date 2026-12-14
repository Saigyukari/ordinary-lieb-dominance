module
public import OrdinaryLieb.ColorLines

/-! One rational test for the two ends of the middle interval and
the affine majorant after the middle interval. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy.Line
open Real
variable {p : Line} {x : ℝ}

def smallLog (x : ℝ) := LogBound.up (8*x)-3*0.6931

theorem log_small (hx : 0 < x) : log x ≤ smallLog x := by
  have he := LogBound.log_up (show 0 < 8*x by positivity)
  rw [log_mul (by norm_num) hx.ne',show (8:ℝ) = 2^3 by norm_num,log_pow] at he
  norm_num at he
  unfold smallLog
  linarith only [log_two.1,he]

def midTest (p : Line) (x : ℝ) :=
  let y := 1-2*x
  let φ := 0.78-y+y*LogBound.up (y/0.78)
  p.N*(p.U+φ+x*(smallLog (p.g*x/(p.N*rate^2))-1))+
    ((splitLog (p.N*p.δ/y) 5+(x-p.δ)/p.δ)/2+0.94)
def slopeTest (p : Line) := smallLog (p.g*reserve^2/(0.25*p.N*rate^2))
def highTest (p : Line) :=
  p.U+0.035-2*reserve+0.25+0.22*p.slopeTest+
    (splitLog p.N 8+0.6932/2+0.94)/p.N

def Test (p : Line) :=
  (13 ≤ p.h₀ ∧ 0.11 ≤ p.δ ∧ p.δ ≤ 0.125 ∧ 0 < p.g ∧ seriesTest (radius (p.N/2) 0.78) p.g) ∧
  p.midTest p.δ ≤ -1.5 ∧ p.midTest 0.22 ≤ -1.5 ∧
  p.slopeTest ≤ -1.25 ∧ p.highTest ≤ -0.08

theorem Basic.mid_test (d : Basic p) (hx : 0 < x) (hr : x ≤ 0.22) :
    p.mid x ≤ p.midTest x := by
  have hy : 0 < 1-2*x := by linarith
  have hg := d.pos
  have hn := d.Npos
  have hd := d.dpos
  have ht := rate_pos
  have he : p.R+log x ≤ smallLog (p.g*x/(p.N*rate^2)) := by
    refine le_trans ?_ (log_small (by positivity))
    rw [R,log_div hg.ne' (by positivity),log_div (by positivity) (by positivity),
      log_mul hg.ne' hx.ne']
    exact le_of_eq (by ring)
  unfold mid midTest
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hn.le) ?_
  · unfold midBody
    rw [penalty_ratio (by norm_num) hy,ent]
    have hh := LogBound.log_up (show 0 < (1-2*x)/0.78 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh hy.le,mul_le_mul_of_nonneg_left he hx.le]
  · unfold midFee
    linarith only [log_split (by positivity : 0 < p.N*p.δ/(1-2*x)) 5]

theorem Basic.slope_test (d : Basic p) : p.highSlope ≤ p.slopeTest := by
  have hn := d.Npos
  have hg := d.pos
  have hc := rate_pos
  have hr : 0 < reserve := by norm_num [reserve]
  unfold highSlope R slopeTest
  refine le_trans ?_ (log_small (by positivity))
  rw [log_div hg.ne' (by positivity),log_div (by positivity) (by positivity),
    log_mul hg.ne' (by positivity),log_pow,mul_assoc (0.25:ℝ),
    log_mul (by norm_num : (0.25:ℝ) ≠ 0) (by positivity)]
  push_cast
  exact le_of_eq (by ring)

theorem Basic.high_test (d : Basic p) : p.highBody 0.22 + p.highFee/p.N ≤ p.highTest := by
  unfold highBody highTest highFee
  exact add_le_add (by linarith only [d.slope_test]) (div_le_div_of_nonneg_right
    (by linarith only [log_split d.Npos 8,log_two.2]) d.Npos.le)

theorem Test.check (e : Test p) : Analytic p := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hl,hr,hs,hh⟩ := e
  have d : Basic p := ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨d,(d.mid_test d.dpos (by linarith)).trans hl,
    (d.mid_test (by norm_num) le_rfl).trans hr,d.slope_test.trans hs,d.high_test.trans hh⟩

end OrdinaryLieb.Energy.Line
