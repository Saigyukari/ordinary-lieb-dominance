module
public import OrdinaryLieb.ExteriorMoment

/-! The elementary cost of an addition beyond the square. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Chains
variable {h w a b t H : ℝ}

def ceiling (h w : ℝ) :=
  max ((h+w)^2/4) (2*h*(w-h)+(w-h)^2/8)

theorem ceiling_pos (hp : 0 < h) (ht : h ≤ w) : 0 < ceiling h w := by
  have := hp.trans_le ht
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem rate_ceiling (h w a : ℝ) : (h+a)*(w-a) ≤ ceiling h w := by
  apply le_trans _ (le_max_left _ _)
  nlinarith [sq_nonneg (2*a+h-w)]

theorem cost_polynomial (hb : 0 ≤ b) (ht : 0 ≤ t) (hh : 4*t ≤ 7*h) :
    0 ≤ (2*h*t+t^2/8)*b^2 - (h+b)*(t-b)*((2*h+b)*t-(2*h*t+t^2/8)) := by
  let u := b-t/4
  let p := 3*b^2-9/8*b*t+t^2/8
  let q := 7/4*b*u^2 + t*(34/16*u^2+3/64*u*t+t^2/256)
  have hr : 0 ≤ p := by
    unfold p
    nlinarith [sq_nonneg (b-3/16*t),sq_nonneg t]
  have hs : 0 ≤ q := by
    have hs' : 0 ≤ 34/16*u^2+3/64*u*t+t^2/256 := by
      nlinarith [sq_nonneg (u+3/128*t),sq_nonneg u,sq_nonneg t]
    unfold q
    positivity
  have hh' : 0 ≤ h-4/7*t := by linarith
  refine (show 0 ≤ t*((h-4/7*t)*p+4/7*q) by positivity).trans_eq ?_
  unfold p q u
  ring

theorem pay (hp : 0 < h) (ht : 4*w ≤ 11*h) (ha : h < a) (hw : a ≤ w) :
    (h+a)*(w-a)*max 0 ((h+a)*(w-h)-ceiling h w) ≤ ceiling h w * exterior h a := by
  have ha' := hp.trans ha
  have hb := sub_nonneg.mpr ha.le
  have hd := sub_nonneg.mpr (ha.le.trans hw)
  have hc := ceiling_pos hp (ha.le.trans hw)
  rw [exterior]
  rcases le_total ((h+a)*(w-h)-ceiling h w) 0 with he | he
  · rw [max_eq_left he,mul_zero]
    positivity
  rw [max_eq_right he,← mul_div_assoc,le_div_iff₀ ha']
  have hg : 2*h*(w-h)+(w-h)^2/8 ≤ ceiling h w := le_max_right _ _
  have hn : 0 ≤ w-a := sub_nonneg.mpr hw
  apply le_of_mul_le_mul_left _ (show 0 < (h+a)⁻¹ by positivity)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),
    one_mul,mul_assoc (h+a)⁻¹,add_comm a h,mul_left_comm _ (ceiling h w),
    ← mul_assoc (h+a)⁻¹,inv_mul_cancel₀ (by positivity),one_mul]
  have hf := cost_polynomial hb hd (by linarith : 4*(w-h) ≤ 7*h)
  have hx := mul_le_mul_of_nonneg_right hg (show 0 ≤ (a-h)^2 + a*(w-a) by positivity)
  linarith

theorem cost_estimate (hp : 0 < h) (hT : 4*w ≤ 11*h)
    {W V : ℝ} (hW : 0 ≤ W) (hV : V ≤ W) (hr : W ≤ (h+a)*(w-a))
    (ha : a ≤ w) (h₀ : a ≤ h → V ≤ h^2-a^2) (h₁ : h < a → V = 0) :
    W*(W+a^2-h^2) ≤ ceiling h w*(W-V) +
      (if h < a then ceiling h w * exterior h a else 0) := by
  split
  next he =>
    rw [h₁ he,sub_zero]
    have hf : W*(W+a^2-h^2-ceiling h w) ≤ (h+a)*(w-a)*max 0 ((h+a)*(w-h)-ceiling h w) :=
      calc
        _ ≤ W*max 0 ((h+a)*(w-h)-ceiling h w) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_right _ _)) hW
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (le_max_left _ _)
    linarith [pay hp hT he ha]
  next he =>
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [h₀ (not_lt.mp he)] :
      W+a^2-h^2 ≤ W-V) hW).trans
        (mul_le_mul_of_nonneg_right (hr.trans (rate_ceiling ..)) (sub_nonneg.mpr hV))

end OrdinaryLieb.Chains
