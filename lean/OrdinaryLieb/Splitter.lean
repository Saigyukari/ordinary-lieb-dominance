module
public import OrdinaryLieb.Phase

/-! The binomial splitting law in Gaussian coordinates. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss
open MeasureTheory Real Finset
open Radial (L bin)

variable {p b : ℝ}

def amp (p : ℝ) (k : ℕ) (v : ℂ) (j : ℕ) :=
  (√p:ℂ)^j * ((√(1-p):ℂ)*v)^(k-j) * (k.choose j:ℂ)

theorem amp_series (p : ℝ) (k : ℕ) (u v : ℂ) :
    series (range (k+1)) (amp p k v) u = mix p (u,v)^k := by
  unfold series amp mix
  rw [add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

theorem amp_sq (hp : 0 ≤ p) (hu : p ≤ 1) (k j : ℕ) (v : ℂ) :
    ‖amp p k v j‖^2 = p^j*(1-p)^(k-j)*(k.choose j:ℝ)^2*(‖v‖^2)^(k-j) := by
  have h : 0 ≤ 1-p := by linarith
  unfold amp
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_mul,Complex.norm_real,Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _)]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  rw [Nat.mul_comm j, Nat.mul_comm (k-j),pow_mul,pow_mul,
    sq_sqrt hp, mul_pow, sq_sqrt h,mul_pow]
  ring

theorem amp_int (hp : 0 ≤ p) (hu : p ≤ 1) (k j : ℕ) :
    (∫ v, ‖amp p k v j‖^2 ∂γ) =
      p^j*(1-p)^(k-j)*(k.choose j:ℝ)^2*((k-j).factorial:ℝ) := by
  simp_rw [amp_sq hp hu, integral_const_mul, power_mean]

theorem amp_ok (hp : 0 ≤ p) (hu : p ≤ 1) (k j : ℕ) :
    Integrable (fun v => ‖amp p k v j‖^2) γ := by
  simp_rw [amp_sq hp hu]
  exact (((scalar.norm.pow 2).pow _).int).const_mul _

theorem partial_rotated (k : ℕ) (p : ℝ) (hb : 0 ≤ b) (v : ℂ) :
    (∫ u, (‖mix p (u,v)‖^2)^k * log (b+‖u‖^2) ∂γ) =
      ∑ j ∈ range (k+1), ‖amp p k v j‖^2 * (j.factorial * L j b) := by
  have h := phase_integral scalar (Weight.of_two (log_gamma hb))
    (circular_scalar (f := fun x => log (b+x))) (range (k+1)) (amp p k v)
  simp_rw [amp_series, norm_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, fun j => log_gamma_mean j hb] at h
  exact h

theorem rotated_log (k : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b) :
    (∫ w, (‖mix p w‖^2)^k * log (b+‖w.1‖^2) ∂pair) =
      k.factorial * bin p k (fun j => L j b) := by
  have hi := (((scalar.comp (mix_gamma hp hu)).norm.pow 2).pow k).times
    ((log_gamma hb).comp_measurePreserving (measurePreserving_fst (ν:=γ)))
  dsimp only [Function.comp_apply] at hi
  unfold pair
  rw [integral_prod_symm _ hi]
  simp_rw [partial_rotated k p hb]
  rw [integral_finsetSum _ (fun j _ => (amp_ok hp hu k j).mul_const _)]
  unfold bin
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [integral_mul_const,amp_int hp hu]
  have hn := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hj))
  have hh : (k.choose j:ℝ)*j.factorial*(k-j).factorial = (k.factorial:ℝ) := by exact_mod_cast hn
  rw [← hh]
  ring

theorem thinned_log (k : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b) :
    (∫ w, (‖w.1‖^2)^k * log (b+‖mix p w‖^2) ∂pair) =
      k.factorial * bin p k (fun j => L j b) := by
  have hi := ((scalar.fst (ν:=γ) |>.norm.pow 2).pow k).times
    ((log_gamma hb).comp_measurePreserving (mix_gamma hp hu))
  have h := transfer (mix_law hp hu) hi.aestronglyMeasurable
  dsimp only [Function.comp_apply] at h
  rw [← rotated_log k hp hu hb,← h]
  simp_rw [mix_rotate hp hu]
  rfl

end OrdinaryLieb.Gauss
