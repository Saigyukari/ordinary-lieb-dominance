module
public import OrdinaryLieb.ExtraColumns

/-! Scalar estimates for a distribution in an asymmetric spectral interval.
A chord near the origin and a different chord near the outer edge
bound the quadratic price of its second moment. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
variable {s l e f e₀ s₀ α L : ℝ}

def penalty (f e s : ℝ) := (1/4:ℝ)*max 0 (1/4-e) + f*max 0 (1-e)*s^2

theorem penalty_nonneg (hf : 0 ≤ f) (e s : ℝ) : 0 ≤ penalty f e s := by
  unfold penalty
  positivity

theorem chord (hf : 0 ≤ f) (hl : 0 ≤ l) (hv : l ≤ 1/4+s^2) (hm : l ≤ L)
    {r : ℝ} (hr : 0 < r) (ha : r ≤ L-1/4)
    (hc : L*(L-e) ≤ f*max 0 (1-e)*r) :
    l*(l-e) ≤ penalty f e s := by
  have hg : 0 ≤ f*max 0 (1-e) := by positivity
  have hb : 0 ≤ (1/4:ℝ)*max 0 (1/4-e) := by positivity
  have hx : (1/4:ℝ)*(1/4-e) ≤ 1/4*max 0 (1/4-e) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  unfold penalty
  rcases le_total l (1/4:ℝ) with ht | ht
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hg (sq_nonneg _))
    rcases le_total l e with he | he
    · exact (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr he)).trans hb
    exact (mul_le_mul ht (sub_le_sub_right ht _) (sub_nonneg.mpr he) (by norm_num)).trans hx
  have hu : L*(L-e) ≤ f*max 0 (1-e)*(L-1/4) :=
    hc.trans (mul_le_mul_of_nonneg_left ha hg)
  apply le_of_mul_le_mul_left _ (show 0 < L-1/4 by linarith)
  have hleft := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hm)
  have hright := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht)
  have ht₁ := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)
  have ht₂ := mul_le_mul_of_nonneg_left (show l-1/4 ≤ s^2 by linarith)
    (mul_nonneg hg (show 0 ≤ L-1/4 by linarith))
  linarith only [hleft,hright,mul_nonneg ht₁ (show 0 ≤ L-1/4 by linarith),ht₂,mul_nonneg hb (sub_nonneg.mpr ht)]

theorem chord_rough (hl : 0 ≤ l) (hv : l ≤ 1/4+s^2) (hu : l ≤ 1) :
    l*(l-e) ≤ penalty (4/3) e s := by
  apply chord (by norm_num) hl hv hu (r := 3/4) (by norm_num) (by norm_num)
  linarith [le_max_right (0:ℝ) (1-e)]

/-- Data for a sharper chord when the negative end of the spectrum
is shorter. The hypotheses involve only the two splitting points. -/
structure Sharp (f α e₀ s₀ L : ℝ) : Prop where
  f_nonneg : 0 ≤ f
  e_lt : e₀ < 1
  e_le : e₀ ≤ α
  a_le : α ≤ 1
  s_pos : 0 < s₀
  cap : L ≤ 1
  first : 1/4 + s₀^2 ≤ L
  second : α+(1-α)*s₀ ≤ L
  price : L*(L-e₀) ≤ f*(1-e₀)*s₀^2

theorem enlarge_e (hf : 0 ≤ f) (h₀ : e₀ < 1) (he : e₀ ≤ e)
    (hl : 0 ≤ l) (hu : l ≤ 1) (hp : l*(l-e₀) ≤ f*(1-e₀)*s^2) :
    l*(l-e) ≤ f*max 0 (1-e)*s^2 := by
  by_cases h : e ≤ 1
  · rw [max_eq_right (sub_nonneg.mpr h)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀)
    have hh := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)
    have hg := mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hl (sub_nonneg.mpr hu))
    linarith only [hh,hg]
  exact (mul_nonpos_of_nonneg_of_nonpos hl (by linarith)).trans (by positivity)

theorem chord_sharp (hs : Sharp f α e₀ s₀ L) (he₀ : 0 ≤ e₀) (he : e₀ ≤ e)
    (hz : 0 ≤ s) (hl : 0 ≤ l) (hu : l ≤ 1) (hv : l ≤ 1/4+s^2)
    (hw : l ≤ α+(1-α)*s) : l*(l-e) ≤ penalty f e s := by
  have ha : 0 ≤ α := he₀.trans hs.e_le
  have hp : 0 < L := by linarith [hs.first,sq_nonneg s₀]
  rcases le_total s s₀ with ht | ht
  · exact chord hs.f_nonneg hl hv (hv.trans
      ((add_le_add_right (pow_le_pow_left₀ hz ht 2) _).trans hs.first))
      (sq_pos_of_pos hs.s_pos) (by linarith [hs.first])
      (enlarge_e hs.f_nonneg hs.e_lt he hp.le hs.cap hs.price)
  unfold penalty
  apply le_add_of_nonneg_of_le (by positivity)
  apply enlarge_e hs.f_nonneg hs.e_lt he hl hu
  have hy := hs.s_pos.trans_le ht
  have hij : l*s₀ ≤ L*s := by
    nlinarith only [mul_le_mul_of_nonneg_right hw hs.s_pos.le,
      mul_le_mul_of_nonneg_right hs.second hy.le, mul_le_mul_of_nonneg_left ht ha]
  have hik : (l-e₀)*s₀ ≤ (L-e₀)*s := by
    nlinarith only [mul_le_mul_of_nonneg_right hw hs.s_pos.le,
      mul_le_mul_of_nonneg_right hs.second hy.le, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs.e_le)]
  by_cases hx : l ≤ e₀
  · exact (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hx)).trans
      (mul_nonneg (mul_nonneg hs.f_nonneg (sub_nonneg.mpr hs.e_lt.le)) (sq_nonneg _))
  have hc := mul_le_mul hij hik (mul_nonneg (by linarith) hs.s_pos.le) (mul_nonneg hp.le hy.le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs.s_pos)
  linarith only [hc,mul_le_mul_of_nonneg_right hs.price (sq_nonneg s)]

end OrdinaryLieb.Envelope
