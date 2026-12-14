module
public import OrdinaryLieb.TailConvex
public import OrdinaryLieb.EightLines

/-! Taking s=n/2 in the two-color sum. The factor n/N from its growth
is absorbed by the number of cycles. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy.Line
open Real Young
variable {p : Line} {a n : ℕ} {x j q : ℝ} {Λ : n.Partition}

def raw (p : Line) (n x j q : ℝ) :=
  n*(p.U+q+ent x+x*(p.R-1))+log (n*x)/2+0.94+log j

structure Colored (p : Line) (Λ : n.Partition) : Prop where
  check : Analytic p
  size : p.N ≤ n
  color : coloredReturns (S Λ) (1/2) 2 ≤ exp (p.logW n)

theorem Colored.nmin (d : Colored p Λ) : 169 ≤ (n:ℝ) := d.check.low.trans d.size
theorem Colored.npos (d : Colored p Λ) : 0 < (n:ℝ) := d.check.Npos.trans_le d.size

theorem Basic.raw_bound (d : Basic p) (hn : p.N ≤ (n:ℝ)) (hx : p.δ ≤ x)
    (he : (a:ℝ) = n*x) (hj : 0 < j) (q : ℝ) :
    exp (p.logW n) * (j*exp (n*q)*(a.factorial:ℝ) *
    (p.g/(2*multiplier ((n:ℝ)/2) 2))^a) ≤ exp (p.raw n x j q) := by
  have hp := d.Npos.trans_le hn
  have ht := d.dpos.trans_le hx
  have hg := d.pos
  have hc := rate_pos
  have h5 : 5 ≤ a := by
    have h₁ := mul_le_mul d.low (d.min.trans hx) (by norm_num) d.Npos.le
    have h₂ := mul_le_mul_of_nonneg_right hn ht.le
    exact_mod_cast (show (5:ℝ) ≤ a by linarith)
  have hm : 0 < (a.factorial:ℝ) := by positivity
  have hs : 0 < p.g/(rate^2*(n:ℝ)^2) := by positivity
  rw [show 2*multiplier ((n:ℝ)/2) 2 = rate^2*(n:ℝ)^2 by unfold multiplier; ring,
    ← log_le_log_iff (by positivity) (exp_pos _),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp,
    log_mul (by positivity) (pow_pos hs a).ne',
    log_mul (by positivity) hm.ne',log_mul hj.ne' (exp_pos _).ne',log_exp,log_pow]
  have hu := stirling_up h5
  rw [he,log_mul hp.ne' ht.ne'] at hu
  have hh := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hx))
    (log_nonneg ((one_le_div d.Npos).mpr hn))
  rw [log_div hp.ne' d.Npos.ne'] at hh
  rw [he,logW,raw,ent,R,log_div hp.ne' d.Npos.ne',
    log_div hg.ne' (by positivity),log_div hg.ne' (mul_pos d.Npos (sq_pos_of_pos hc)).ne',
    log_mul d.Npos.ne' (sq_pos_of_pos hc).ne',log_mul (sq_pos_of_pos hc).ne' (sq_pos_of_pos hp).ne',
    log_mul hp.ne' ht.ne',log_pow,log_pow]
  push_cast
  linarith only [hu,hh]

theorem Colored.bound (d : Colored p Λ) (hx : p.δ ≤ x) (he : (a:ℝ) = n*x)
    (hj : 0 < j) (hm : matchCost n a ≤ j)
    (hq : ∀ l, l ≤ n-2*a → log (adjust (n-2*a) l (0.78*n)) ≤ n*q) :
    D (S Λ) a ^ 2 ≤ exp (p.raw n x j q) := by
  have ht := d.npos
  have hs : 0 < (n:ℝ)/2 := by positivity
  have ha : 0 < a := Nat.cast_pos.mp (he.symm ▸ mul_pos ht (d.check.dpos.trans_le hx))
  have hc : coloredReturns (S Λ) (((n:ℝ)/2)/n) 2-1 ≤ exp (p.logW n) := by
    rw [show ((n:ℝ)/2)/n = 1/2 by field_simp]
    linarith only [d.color]
  refine (color_bound (S Λ) ha ht hs (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) < 0.78) (exp_pos ((n:ℝ)*q)).le ?_
    (d.check.growth d.size n) hm hc).trans (d.check.raw_bound d.size hx he hj q)
  exact fun l hl => (log_le_iff_le_exp (adjust_pos hl (by positivity))).mp (hq l hl)

end OrdinaryLieb.Energy.Line
