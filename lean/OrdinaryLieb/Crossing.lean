module
public import OrdinaryLieb.RadialKernel

/-! The translated and reference Laplace densities cross at most once.
Ordering their masses then orders every decreasing power moment. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real MeasureTheory Set Filter

def cut (p t : ℝ) := (Ioo 0 p).indicator (kernel p t)

def K (p t : ℝ) (k : ℕ) := ∫ u in Ioo (0:ℝ) 1, (1-u)^k * cut p t u

theorem cut_ok (p : ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    IntegrableOn (fun u => (1-u)^k * cut p t u) (Ioo 0 1) := by
  have hm : Measurable (cut p t) := by
    apply Measurable.indicator _ measurableSet_Ioo
    unfold kernel
    fun_prop
  have hc : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) := integrableOn_const
  refine hc.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with u hu
  by_cases hh : u ∈ Ioo 0 p
  · rw [cut,indicator_of_mem hh,kernel,Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2.le) k) (exp_pos _).le)]
    refine (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]))).trans ?_
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu.1.le) (sub_nonneg.mpr hh.2.le))
  · simp [cut,indicator_of_notMem hh]

theorem K_integral {p : ℝ} (hp : p ≤ 1) (t : ℝ) (k : ℕ) :
    K p t k = ∫ u in Ioo (0:ℝ) p, (1-u)^k * kernel p t u := by
  have hi : Ioo (0:ℝ) p ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hp
  unfold K cut
  simp_rw [← indicator_mul_right (Ioo 0 p) (fun u => (1-u)^k) (kernel p t)]
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hi]

theorem K_unit {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : K 1 t k = D k t := by
  rw [K_integral le_rfl, unit_D k ht]

theorem K_scale {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) (k : ℕ) :
    K p t k = p * ∫ u in Ioo (0:ℝ) 1, (1-p*u)^k * kernel 1 t u := by
  let f := fun u : ℝ => p*u
  have hin : InjOn f (Ioo 0 1) := fun _ _ _ _ h => mul_left_cancel₀ hp.ne' h
  have hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f p (Ioo 0 1) u := by
    intro u hu
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul p).hasDerivWithinAt
      (s := Ioo 0 1)
  have he : f '' Ioo 0 1 = Ioo 0 p := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mul_pos hp hx.1,mul_lt_of_lt_one_right hp hx.2⟩
    · intro h
      exact ⟨u/p, ⟨div_pos h.1 hp,(div_lt_one hp).mpr h.2⟩,mul_div_cancel₀ _ hp.ne'⟩
  rw [K_integral hp',← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hin,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [f,kernel]
  rw [smul_eq_mul,abs_of_pos hp, ← mul_one_sub,show -t*(p*u)/(p*(1-u)) = -t*u/(1-u) by
    rw [show -t*(p*u)=p*(-t*u) by ring,mul_div_mul_left _ _ hp.ne']]

theorem K_zero {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ t) :
    K p t 0 = p * D 0 t := by rw [K_scale hp hp', unit_D _ ht]; simp

theorem crossing {p b x : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (h : b ≤ x*p) (hx : 0 < x) :
    ∃ c ∈ Icc 0 p, ∀ u ∈ Ioo (0:ℝ) 1,
      (u < c → cut 1 x u ≤ cut p b u) ∧ (c < u → cut p b u ≤ cut 1 x u) := by
  have hbx : b ≤ x := h.trans (mul_le_of_le_one_right hx.le hp')
  have hc : ∃ c ∈ Icc 0 p, (x-b)*c = x*p-b := by
    rcases hbx.eq_or_lt with he|he
    · exact ⟨p,⟨hp.le,le_rfl⟩,by nlinarith⟩
    refine ⟨(x*p-b)/(x-b),⟨div_nonneg (sub_nonneg.mpr h) (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩,mul_div_cancel₀ _ (by linarith)⟩
  obtain ⟨c,hc,he⟩ := hc
  refine ⟨c,hc,fun u hu => ?_⟩
  rw [cut,cut,indicator_of_mem hu]
  by_cases hu' : u < p
  · rw [indicator_of_mem (show u ∈ Ioo (0:ℝ) p from ⟨hu.1,hu'⟩),kernel,kernel,
      exp_le_exp,exp_le_exp,div_le_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hu'),
      div_le_div_iff₀ (sub_pos.mpr hu') (sub_pos.mpr hu.2)]
    constructor
    · intro huc
      have hr := mul_le_mul_of_nonneg_left huc.le (sub_nonneg.mpr hbx)
      nlinarith only [mul_le_mul_of_nonneg_left (hr.trans he.le) hu.1.le]
    · intro huc
      have hr := mul_le_mul_of_nonneg_left huc.le (sub_nonneg.mpr hbx)
      nlinarith only [mul_le_mul_of_nonneg_left (he.ge.trans hr) hu.1.le]
  · rw [indicator_of_notMem (show u ∉ Ioo 0 p from fun h => hu' h.2)]
    exact ⟨fun huc => by
      exact (hu' (huc.trans_le hc.2)).elim, fun _ => (exp_pos _).le⟩

theorem kernel_order {p b x : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (h : b ≤ x*p) (hx : 0 < x) (h0 : D 0 x ≤ p * D 0 b) (k : ℕ) :
    D k x ≤ K p b k := by
  obtain ⟨c,hc,he⟩ := crossing hp hp' hb h hx
  have hc' : 0 ≤ 1-c := sub_nonneg.mpr (hc.2.trans hp')
  have hit := cut_ok 1 hx.le
  have his := cut_ok p hb
  have hs : (1-c)^k * (K p b 0 - K 1 x 0) ≤ K p b k - K 1 x k := by
    unfold K
    rw [← integral_sub (his 0) (hit 0),← integral_const_mul,← integral_sub (his k) (hit k)]
    apply setIntegral_mono_on (((his 0).sub (hit 0)).const_mul _) ((his k).sub (hit k))
      measurableSet_Ioo
    intro u hu
    simp only [Pi.sub_apply,pow_zero,one_mul]
    rw [← mul_sub]
    rcases lt_trichotomy u c with hl | rfl | hr
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc' (show 1-c ≤ 1-u by linarith) k)
        (sub_nonneg.mpr ((he u hu).1 hl))
    · exact le_rfl
    · exact mul_le_mul_of_nonpos_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.2.le) (show 1-u ≤ 1-c by linarith) k)
        (sub_nonpos.mpr ((he u hu).2 hr))
  rw [K_zero hp hp' hb,K_unit hx.le,K_unit hx.le] at hs
  exact sub_nonneg.mp ((mul_nonneg (pow_nonneg hc' k) (sub_nonneg.mpr h0)).trans hs)

end OrdinaryLieb.Radial
