module
public import OrdinaryLieb.TwoModes

/-! Rephasing and formation of independent symmetric and antisymmetric modes.
The zero mode can be resampled too, with zero amplitude. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open Real MeasureTheory Finset ComplexConjugate Fock

variable {ι : Type*} [Fintype ι] {a b : ι → ℂ}

theorem corr_plus (a b c : ι → ℂ) :
    corr (a+b) c = corr a c+corr b c := by simp [corr,add_mul,sum_add_distrib]
theorem corr_minus (a b c : ι → ℂ) :
    corr (a-b) c = corr a c-corr b c := by simp [corr,sub_mul,sum_sub_distrib]
theorem corr_plus' (a b c : ι → ℂ) :
    corr a (b+c) = corr a b+corr a c := by simp [corr,mul_add,sum_add_distrib]
theorem corr_minus' (a b c : ι → ℂ) :
    corr a (b-c) = corr a b-corr a c := by simp [corr,mul_sub,sum_sub_distrib]
theorem corr_scalar (z : ℂ) (a b : ι → ℂ) :
    corr (z • a) b = z*corr a b := by simp [corr,mul_sum,mul_assoc]
theorem corr_scalar' (z : ℂ) (a b : ι → ℂ) :
    corr a (z • b) = conj z*corr a b := by
  rw [corr_swap,corr_scalar,map_mul,← corr_swap]
theorem lin_scalar (z : ℂ) (a b : ι → ℂ) :
    lin (z • a) b = z*lin a b := by simp [lin,mul_sum,mul_assoc]
theorem lin_plus (a b c : ι → ℂ) :
    lin (a+b) c = lin a c+lin b c := by simp [lin,add_mul,sum_add_distrib]
theorem lin_minus (a b c : ι → ℂ) :
    lin (a-b) c = lin a c-lin b c := by simp [lin,sub_mul,sum_sub_distrib]

theorem rephase (a b : ι → ℂ) :
    ∃ c : ι → ℂ, energy c = energy b ∧ corr a c = (‖corr a b‖:ℂ) ∧
      ∀ g, ‖lin c g‖ = ‖lin b g‖ := by
  by_cases hz : corr a b = 0
  · exact ⟨b,rfl,by simp [hz],fun _ => rfl⟩
  let z := corr a b/(‖corr a b‖:ℂ)
  have h : ‖z‖ = 1 := by simp [z,hz]
  refine ⟨z • b,?_,?_,fun g => by rw [lin_scalar,norm_mul,h,one_mul]⟩
  · simp [energy,h]
  rw [corr_scalar']
  unfold z
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul']
  field_simp

theorem modes {m : ℝ} (ha : energy a = 1) (hb : energy b = 1)
    (hab : corr a b = (m:ℂ)) :
    energy (a+b) = 4*P m ∧ energy (a-b) = 4*Q m ∧ corr (a+b) (a-b) = 0 ∧ m ≤ 1 := by
  have hba : corr b a = (m:ℂ) := by rw [corr_swap,hab,Complex.conj_ofReal]
  have h1 : energy (a+b) = 4*P m := by
    apply Complex.ofReal_injective
    rw [← corr_self,corr_plus,corr_plus',corr_plus',corr_self,corr_self,ha,hb,hab,hba]
    unfold P
    push_cast
    ring
  have h2 : energy (a-b) = 4*Q m := by
    apply Complex.ofReal_injective
    rw [← corr_self,corr_minus,corr_minus',corr_minus',corr_self,corr_self,ha,hb,hab,hba]
    unfold Q
    push_cast
    ring
  refine ⟨h1,h2,?_,?_⟩
  · rw [corr_plus,corr_minus',corr_minus',corr_self,corr_self,ha,hb,hab,hba]
    ring
  · unfold Q at h2
    linarith [energy_nonneg (a-b)]

theorem corr_le_one (ha : energy a = 1) (hb : energy b = 1) : ‖corr a b‖ ≤ 1 := by
  obtain ⟨c,hc,hac,-⟩ := rephase a b
  exact (modes ha (hc.trans hb) hac).2.2.2

def unitize (a : ι → ℂ) (p : ℝ) : ι → ℂ := (2*(√p:ℂ))⁻¹ • a

theorem unitize_cases {p : ℝ} (ha : energy a = 4*p) :
    energy (unitize a p) = 1 ∨ (a = 0 ∧ p = 0) := by
  have hp : 0 ≤ p := by linarith [energy_nonneg a]
  rcases hp.eq_or_lt with h|h
  · subst p
    simp only [mul_zero] at ha
    refine Or.inr ⟨?_,rfl⟩
    funext i
    simpa using (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖a j‖)).mp ha i (mem_univ i)
  left
  unfold unitize energy
  simp only [Pi.smul_apply,norm_smul,mul_pow,← mul_sum]
  rw [show (∑ i, ‖a i‖^2) = 4*p from ha,norm_inv,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Complex.norm_two,inv_pow,mul_pow,sq_sqrt hp]
  field_simp
  norm_num

theorem unitize_law {p : ℝ} (ha : energy a = 4*p) :
    MeasurePreserving (fun w => refresh (unitize a p) w.1 w.2) ((law ι).prod γ) (law ι) := by
  rcases unitize_cases ha with h|⟨rfl,rfl⟩
  · exact refresh_law h
  convert (measurePreserving_fst (μ:=law ι) (ν:=γ)) using 1
  ext
  simp [refresh,unitize]

theorem unitize_lin {p : ℝ} (ha : energy a = 4*p) (g : ι → ℂ) (u : ℂ) :
    lin a (refresh (unitize a p) g u) = 2*(√p:ℂ)*u := by
  rcases unitize_cases ha with h|⟨rfl,rfl⟩
  · have hp : p ≠ 0 := by
      intro hz
      simp [hz,energy,unitize] at h
    have hu : 0 < p := lt_of_le_of_ne (by linarith [energy_nonneg a]) (Ne.symm hp)
    have hh := refresh_self h g u
    rw [unitize,lin_scalar, inv_mul_eq_iff_eq_mul₀ (by positivity)] at hh
    exact hh
  simp [lin]

end OrdinaryLieb.Gauss
