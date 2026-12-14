module
public import OrdinaryLieb.LogMoment

/-! Estimating one Stieltjes transform needs only a short Taylor inequality. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real MeasureTheory Set Filter Topology intervalIntegral

def ein (x : ℝ) := (1-exp (-x))/x

theorem ein_range {x : ℝ} (hx : 0 < x) : 0 ≤ ein x ∧ ein x ≤ 1 := by
  unfold ein
  constructor
  · exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) hx.le
  · rw [div_le_iff₀ hx]
    linarith [Real.add_one_le_exp (-x)]

theorem ein_ok {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable ein volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hc : IntegrableOn (fun _ => (1:ℝ)) (Ioc (0:ℝ) t) := integrableOn_const
  refine hc.mono' (by unfold ein; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (ein_range hx.1).1]
  exact (ein_range hx.1).2

theorem ein_cont (t : ℝ) : ContinuousOn (fun x : ℝ => (1-exp (-x))*log x) (Icc 0 t) := by
  intro x hx
  rcases hx.1.eq_or_lt with he|he
  · subst x
    unfold ContinuousWithinAt
    simp only [log_zero,mul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have h : Tendsto (fun x : ℝ => |x*log x|) (𝓝[ Icc (0:ℝ) t ] 0) (𝓝 0) := by
      have h' := (continuous_mul_log.abs).continuousWithinAt (x := 0) (s := Icc 0 t)
      simpa [ContinuousWithinAt] using h'
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (show 0 ≤ 1-exp (-x) from
      sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)))]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (abs_nonneg _)
  · exact ContinuousAt.continuousWithinAt ((by fun_prop :
      ContinuousAt (fun x : ℝ => 1-exp (-x)) x).mul (continuousAt_log he.ne'))

theorem log_tail {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi t, exp (-x)*log x) = exp (-t)*(log t + A t) := by
  rw [← L_zero ht, L]
  simp only [Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,one_mul]
  rw [ν_int,← MeasureTheory.integral_const_mul,← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ t, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  apply MeasureTheory.integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : 0 < x
  · dsimp only
    rw [indicator_of_mem (show t+x ∈ Ioi t from by simpa using hx),indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    rw [neg_add,exp_add,mul_assoc]
  · simp [indicator,hx]

theorem A_ein {t : ℝ} (ht : 0 < t) :
    exp (-t)*A t = -eulerMascheroniConstant-log t+∫ x in (0:ℝ)..t, ein x := by
  have hi := ν_integrable.mp log_ok
  have ht' := integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht.le))
  rw [log_tail ht, ← ν_int,log_int] at ht'
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have hd : ∀ x ∈ Ioo (0:ℝ) t, HasDerivAt (fun x : ℝ => (1-exp (-x))*log x)
      (exp (-x)*log x+ein x) x := by
    intro x hx
    have H := (((hasDerivAt_id' x).neg.exp).const_sub 1).mul (hasDerivAt_log hx.1.ne')
    convert H using 1
    simp [ein,div_eq_mul_inv]
  have he := integral_eq_sub_of_hasDerivAt_of_le ht.le (ein_cont t) hd (hi'.add (ein_ok ht.le))
  rw [intervalIntegral.integral_add hi' (ein_ok ht.le)] at he
  simp only [log_zero,mul_zero,sub_zero] at he
  linarith

def poly (a x : ℝ) := 1-x/2+x^2/6-x^3/24+a*x^4

theorem poly_int (a : ℝ) :
    (∫ x in (0:ℝ)..1/4, poly a x) =
      1/4-(1/4)^2/4+(1/4)^3/18-(1/4)^4/96+a*(1/4)^5/5 := by
  let F := fun x : ℝ => x-x^2/4+x^3/18-x^4/96+a*x^5/5
  have hd : ∀ x ∈ Ioo (0:ℝ) (1/4), HasDerivAt F (poly a x) x := by
    intro x _
    have i := hasDerivAt_id' x
    have h := ((((i.sub ((i.fun_pow 2).div_const 4)).add ((i.fun_pow 3).div_const 18)).sub
      ((i.fun_pow 4).div_const 96)).add (((i.fun_pow 5).const_mul a).div_const 5))
    convert h using 1
    norm_num [poly]
    ring
  rw [integral_eq_sub_of_hasDerivAt_of_le (by norm_num) (by unfold F; fun_prop) hd
    (Continuous.intervalIntegrable (by unfold poly; fun_prop) _ _)]
  norm_num [F]

theorem ein_point {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/4)) :
    poly (-1/100) x ≤ ein x ∧ ein x ≤ poly (1/100) x := by
  have hp := hx.1
  have he := Real.exp_bound (show |-x| ≤ 1 by rw [abs_neg,abs_of_pos hp]; linarith [hx.2])
    (by decide : 0 < 5)
  rw [abs_neg,abs_of_pos hp, abs_le] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  unfold poly ein
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem ein_bounds :
    0.23519 ≤ (∫ x in (0:ℝ)..1/4, ein x) ∧ (∫ x in (0:ℝ)..1/4, ein x) ≤ 0.23521 := by
  have h := (by norm_num : (0:ℝ) ≤ 1/4)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp (ein_ok h)
  have hp (a : ℝ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le h (μ:=volume)).mp
    (Continuous.intervalIntegrable (show Continuous (poly a) by unfold poly; fun_prop) _ _)
  have l := setIntegral_mono_on (hp (-1/100)) hi measurableSet_Ioc (fun _ hx => (ein_point hx).1)
  have u := setIntegral_mono_on hi (hp (1/100)) measurableSet_Ioc (fun _ hx => (ein_point hx).2)
  rw [← integral_of_le h, ← integral_of_le h,poly_int] at l u
  exact ⟨le_trans (by norm_num) l, le_trans u (by norm_num)⟩

theorem anchor : 1.3408 ≤ A (1/4) ∧ A (1/4) ≤ 1.341 := by
  have ht := A_ein (show (0:ℝ) < 1/4 by norm_num)
  have he := Real.exp_bound (show |-(1/4:ℝ)| ≤ 1 by norm_num) (by decide : 0 < 7)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [show log (1/4) = -(2*log 2) by
    rw [one_div,log_inv,show (4:ℝ)=2^2 by norm_num,log_pow];norm_num] at ht
  obtain ⟨h₁,h₂⟩ := euler_bounds
  obtain ⟨h₃,h₄⟩ := ein_bounds
  constructor
  · apply le_of_mul_le_mul_left _ (exp_pos (-(1/4)))
    linarith [log_two_gt_d9]
  · apply le_of_mul_le_mul_left _ (exp_pos (-(1/4)))
    linarith [log_two_lt_d9]

end OrdinaryLieb.Radial
