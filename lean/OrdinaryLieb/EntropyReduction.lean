module
public import OrdinaryLieb.GainEntropy

/-! All discrete shifts have favorable signs. A scalar entropy gap on a fixed box suffices for every large width. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def margin (x r z : ℝ) :=
  hRate (1-x) + gainRate x r z + markRate r + vRate x - entropy x - costRate x r z
def Gap : Prop := ∀ x r z : ℝ, 0 ≤ x → x ≤ 0.04 → 0.32 ≤ r → r ≤ 0.375 →
  0 ≤ z → z ≤ 0.37 → 0 ≤ margin x r z

variable {m : ℕ} {μ : m.Partition} {S : Finset ℕ}

theorem Fractions.pay (a : Fractions b q l x r) (h : Bounds b (wideRef b) μ)
    (hg : Gap) (hs : Valid b μ S) (he : S.card = q) :
    1 ≤ baseline b (wideRef b) (unitRow b μ S) * payout b (wideRef b) μ q l := by
  let y := average μ (overlap b q l)
  let z := y/b
  have hp := a.pos
  have hy : 0 ≤ y := avg_nonneg .. 
  have hz : 0 ≤ z := by unfold z;positivity
  have hu : y ≤ wideRef b := h.avg_le _
  have ht : z ≤ 0.37 := (div_le_iff₀ hp).mpr (by unfold wideRef at hu;linarith)
  have hq := a.upper
  have hl := a.order.2.1.le.trans hq
  have hd := a.order.2.2.le
  have hn := h.nonneg
  have h₁ := h.amplified_le hs l
  rw [he] at h₁
  have h₂ := h.cost_le hd
  have hR := R_pos h.size hn hq
  have hB := h.boost_pos hu q l
  have hW := weight_pos hl hn
  have hV := V_pos h.size hq
  have hc : (0:ℝ) < b.choose q := Nat.cast_pos.mpr (Nat.choose_pos hq)
  have hA := (h.amplified_pos hu hq l).trans_le h₁
  rw [← log_le_log_iff zero_lt_one (mul_pos hA (payout_pos h.size hn μ hq hl)),log_one,
    log_mul hA.ne' (payout_pos h.size hn μ hq hl).ne',payout,
    log_div (mul_pos hW hV).ne' (mul_pos hc (cost_pos ..)).ne',
    log_mul hW.ne' hV.ne',log_mul hc.ne' (cost_pos ..).ne']
  have hn₁ := log_le_log (h.amplified_pos hu hq l) h₁
  rw [amplified,log_mul hR.ne' hB.ne'] at hn₁
  have hn₂ := log_le_log (cost_pos ..) h₂
  have hyz : (b:ℝ)*z=y := mul_div_cancel₀ _ hp.ne'
  have h₃ := a.boost_lower hz ht
  have h₄ := a.cost_upper hz
  rw [hyz] at h₃ h₄
  have hr := reference_full a.big hq
  rw [a.qeq] at hr
  have hm := mul_nonneg hp.le (hg x r z a.x0 a.x4 a.r0 a.r4 hz ht)
  unfold margin at hm
  unfold y at h₃ h₄ hn₁
  linarith only [hn₁,hn₂,h₃,h₄,hm,hr,a.weight_lower,a.v_lower,a.choose_le]

theorem wide_of_gap (hg : Gap) (hb : 68 ≤ b) (h : Bounds b (wideRef b) μ) :
    Certificate b (wideRef b) μ :=
  wide_certificate hb h (initial_rate hb) (threshold_rate hb) fun _ _ hw _ hs he => hw.frac.pay h hg hs he

end OrdinaryLieb.Spectral
