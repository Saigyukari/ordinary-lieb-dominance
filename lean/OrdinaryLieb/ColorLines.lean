module
public import OrdinaryLieb.Few

/-! Scalar comparison for many cycles. Each line records a lower
height, a width bound, a cycle fraction and two costs. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy

structure Line where
  h₀ : ℝ
  t : ℝ
  δ : ℝ
  U : ℝ
  g : ℝ
  z : ℝ

def reserve : ℝ := 0.1485
def I (x : ℝ) := ent x-x*Real.log reserve-x+reserve

namespace Line
open Real

def N (p : Line) := p.h₀^2
def logW (p : Line) (n : ℝ) := n*(p.U+p.δ*log (n/p.N))
def R (p : Line) := log (p.g/(p.N*rate^2))
def midBody (p : Line) (x : ℝ) :=
  p.U+penalty 0.78 (1-2*x)+ent x+x*(p.R-1)
def midFee (p : Line) (x : ℝ) :=
  (log (p.N*p.δ/(1-2*x))+(x-p.δ)/p.δ)/2+0.94
def mid (p : Line) (x : ℝ) := p.N*p.midBody x + p.midFee x
def highSlope (p : Line) := p.R+2*log reserve-log 0.25
def highBody (p : Line) (x : ℝ) :=
  p.U+0.035+1.25*(x-0.22)-2*reserve+0.25+x*p.highSlope
def highFee (p : Line) := log p.N+log 2/2+0.94

structure Basic (p : Line) : Prop where
  H : 13 ≤ p.h₀
  min : 0.11 ≤ p.δ
  max : p.δ ≤ 0.125
  pos : 0 < p.g
  series : seriesTest (radius (p.N/2) 0.78) p.g

structure Analytic (p : Line) : Prop extends Basic p where
  left : p.mid p.δ ≤ -1.5
  right : p.mid 0.22 ≤ -1.5
  slope : p.highSlope ≤ -1.25
  high : p.highBody 0.22+p.highFee/p.N ≤ -0.08

variable {p : Line} {n x y : ℝ}

theorem Basic.low (d : Basic p) : 169 ≤ p.N := by
  unfold N; nlinarith [d.H]

theorem Basic.Npos (d : Basic p) : 0 < p.N := by linarith [d.low]

theorem Basic.dpos (d : Basic p) : 0 < p.δ := by linarith [d.min]

theorem Basic.growth (d : Basic p) (hn : p.N ≤ n) (m : ℕ) :
    G m (radius (n/2) 0.78) ≤ p.g := by
  have hh := d.Npos
  have := hh.trans_le hn
  exact d.series.bound m (by unfold radius; positivity)
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)))

theorem fee_scale {N c a : ℝ} (hp : 0 < N) (hn : N ≤ n) (ha : 0 ≤ a) (hc : a ≤ c) :
    c+a*log (n/N) ≤ n*(c/N) := by
  have he := log_le_sub_one_of_pos (div_pos (hp.trans_le hn) hp)
  have hi : 0 ≤ n/N-1 := sub_nonneg.mpr ((one_le_div hp).mpr hn)
  have ht := (mul_le_mul_of_nonneg_left he ha).trans (mul_le_mul_of_nonneg_right hc hi)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem Basic.mid_fee_lower (d : Basic p) (hl : p.δ ≤ x) (hr : x ≤ 0.22) :
    0.5 ≤ p.midFee x := by
  have hd := d.dpos
  have he : 1 ≤ p.N*p.δ/(1-2*x) := by
    rw [one_le_div (by linarith)]
    linarith [mul_le_mul d.low d.min (by norm_num) d.Npos.le]
  unfold midFee
  linarith [log_nonneg he,div_nonneg (sub_nonneg.mpr hl) hd.le]

theorem Basic.high_fee_lower (d : Basic p) : 1 ≤ p.highFee := by
  unfold highFee
  linarith [log_two.1,log_nonneg (show 1 ≤ p.N by linarith [d.low])]

end Line
end OrdinaryLieb.Energy
