module
public import OrdinaryLieb.FixedCycles
public import OrdinaryLieb.Stirling

/-! Three samples proportional to the square root of the number of
cycles. The log loss after Stirling needs only a tangent at the left end. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Real Young Tilt
variable {S L Q U y k x : ℝ} {j n a : ℕ} {Λ : n.Partition}

def splitLog (x : ℝ) (j : ℕ) :=
  LogBound.up (x/2^j)+(j:ℝ)*0.6932

theorem log_split (hx : 0 < x) (j : ℕ) : log x ≤ splitLog x j := by
  have ht := LogBound.log_up (show 0 < x/2^j by positivity)
  rw [log_div hx.ne' (by positivity),log_pow] at ht
  unfold splitLog
  linarith only [ht,mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg (α := ℝ) j)]

def gain (Q U k : ℝ) := k-1+LogBound.up (U/(2*rate^2*Q))

def ScaledTest (Q L y k S U : ℝ) (j : ℕ) : Prop :=
  0 < Q ∧ 5 ≤ L ∧ 0 < y ∧ 0 < S ∧ S^2 ≤ Q*L ∧ 0 < U ∧ seriesTest (radius S y) U ∧
  gain Q U k+0.5/L ≤ 0 ∧ L*gain Q U k +1.74+splitLog (L/y) j/2 ≤ 0

theorem ScaledTest.log_cost (e : ScaledTest Q L y k S U j) (hl : L ≤ x) :
    x*(k-1+log (U/(2*rate^2*Q))) +1.74+log (x/y)/2 ≤ 0 := by
  obtain ⟨hq,hL,hy,_,_,hu,_,hg,he⟩ := e
  have hp : 0 < L := by linarith
  have hx := hp.trans_le hl
  have ht := log_tangent hx hp
  have hh := log_split (div_pos hp hy) j
  rw [log_div hp.ne' hy.ne'] at hh
  rw [log_div hx.ne' hy.ne']
  have hb := LogBound.log_up (by unfold rate; positivity : 0 < U/(2*rate^2*Q))
  unfold gain at hg he
  have hi := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hg
  simp only [div_eq_mul_inv] at ht hi he hb hh ⊢
  linarith only [ht,hi,he,hh,mul_le_mul_of_nonneg_left hb hx.le]

theorem ScaledTest.cost (e : ScaledTest Q L y k S U j) (hl : L ≤ a) :
    exp (k*a+0.8)*(1/√y * (a.factorial:ℝ) *
      (U/(2*rate^2*(√(Q*a))^2))^a) ≤ 1 := by
  obtain ⟨hq,hL,hy,_,_,hu,_⟩ := id e
  have h5 : 5 ≤ a := by exact_mod_cast (hL.trans hl)
  have ha : 0 < (a:ℝ) := by linarith
  have ht : 0 < U/(2*rate^2*Q) := by unfold rate; positivity
  rw [sq_sqrt (mul_pos hq ha).le,show U/(2*rate^2*(Q*a)) = U/(2*rate^2*Q)/a by ring]
  have hp := div_pos ht ha
  have hf : 0 < (a.factorial:ℝ) := by positivity
  have hh := one_div_pos.mpr (sqrt_pos_of_pos hy)
  have hb := mul_pos (mul_pos hh hf) (pow_pos hp a)
  rw [← log_le_log_iff (mul_pos (exp_pos _) hb) one_pos,log_one,
    log_mul (exp_pos _).ne' hb.ne',log_exp,log_mul (mul_pos hh hf).ne' (pow_pos hp a).ne',
    log_mul hh.ne' hf.ne',log_pow,log_div ht.ne' ha.ne',one_div,log_inv,log_sqrt hy.le]
  have he := e.log_cost hl
  rw [log_div ha.ne' hy.ne'] at he
  linarith only [he,stirling_up h5]

theorem ScaledTest.use (e : ScaledTest Q L y k S U j)
    (h : Bound Λ (√(Q*a)) (k*a+0.8)) (hl : L ≤ a) (hy' : 2*(a:ℝ) ≤ (1-y)*n) :
    D (Young.S Λ) a ≤ 1 := by
  obtain ⟨hq,hL,hy,hs,hq',hu,hg,_⟩ := id e
  have ha : 0 < (a:ℝ) := by linarith
  have ht := sqrt_pos_of_pos (mul_pos hq ha)
  have hh : S ≤ √(Q*a) := le_sqrt_of_sq_le
    (hq'.trans (mul_le_mul_of_nonneg_left hl hq.le))
  have hm : radius (√(Q*a)) y ≤ radius S y :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hs hy) (mul_le_mul_of_nonneg_right hh hy.le)
  have he := plain_bound (Young.S Λ) (Nat.cast_pos.mp ha) h.1.size ht hy hy'
    (hg.bound n (by unfold radius; positivity) hm) h.2
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  refine he.trans (le_trans ?_ (e.cost hl))
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold rate; positivity)

local macro "check_scaled" : tactic =>
  `(tactic| norm_num [ScaledTest,gain,rate,radius,seriesTest,splitLog,
    LogBound.low,LogBound.up,LogBound.P,LogBound.Q])

theorem scaled_one : ScaledTest 216 26 0.78 0.73 74.9 1.481 5 := by check_scaled
theorem scaled_two : ScaledTest 172 63 0.75 0.695 104 1.315 6 := by check_scaled
theorem scaled_three : ScaledTest 138 150 0.75 0.595 143.8 1.207 7 := by check_scaled

end OrdinaryLieb.Energy
