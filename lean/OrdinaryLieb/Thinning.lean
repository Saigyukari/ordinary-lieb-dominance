module
public import OrdinaryLieb.Crossing

/-! Mixing two complex modes gives binomial thinning of the occupation.
The increment of the thinned log moment is exactly the cut kernel. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial
open Real MeasureTheory Set Finset

def bin (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ range (k+1), p^j * (1-p)^(k-j) * (k.choose j:ℝ) * f j

@[simp] theorem bin_zero (p : ℝ) (f : ℕ → ℝ) : bin p 0 f = f 0 := by simp [bin]

theorem bin_one (p : ℝ) (k : ℕ) : bin p k (fun _ => 1) = 1 := by
  unfold bin
  simp_rw [mul_one]
  rw [← add_pow]
  simp

theorem bin_succ (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    bin p (k+1) f = p * bin p k (fun j => f (j+1)) + (1-p) * bin p k f := by
  let G := fun j => p^j * (1-p)^(k-j) * (k.choose j:ℝ) * f j
  have h : bin p k f = ∑ j ∈ range (k+1), G (j+1) + G 0 := by
    rw [← sum_range_succ',sum_range_succ]
    simp [G,bin]
  rw [h]
  unfold bin
  rw [sum_range_succ',mul_add (1-p),mul_sum,mul_sum,← add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j hj
    dsimp [G]
    rw [Nat.choose_succ_succ,Nat.add_sub_add_right,pow_succ, Nat.cast_add]
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases hj'.eq_or_lt with he|he
    · subst j
      simp
      ring
    · rw [show k-j = k-(j+1)+1 by omega, pow_succ (1-p)]
      ring
  · simp [G,pow_succ]
    ring

theorem bin_step (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    bin p (k+1) f - bin p k f = p * bin p k (fun j => f (j+1)-f j) := by
  rw [bin_succ]
  unfold bin
  simp_rw [mul_sub, sum_sub_distrib]
  ring

theorem kernel_int_ok {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    IntegrableOn (fun u => (1-u)^j * kernel 1 t u) (Ioo 0 1) := by
  apply (cut_ok 1 ht j).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with x hx
  rw [cut,indicator_of_mem hx]

theorem K_bin {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ t) (k : ℕ) :
    p * bin p k (fun j => D j t) = K p t k := by
  rw [K_scale hp hp']
  congr 1
  unfold bin
  simp_rw [fun j => unit_D j ht,← integral_const_mul]
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    dsimp only
    rw [show 1-p*u=p*(1-u)+(1-p) by ring, add_pow, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  · intro j _
    exact (kernel_int_ok ht j).const_mul _

def gain (p b x : ℝ) (k : ℕ) := bin p k (fun j => L j b) - L k x

theorem gain_step {p b x : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (hx : 0 < x) (k : ℕ) :
    gain p b x (k+1) - gain p b x k = K p b k - D k x := by
  unfold gain
  rw [sub_sub_sub_comm, bin_step, L_step _ hx.le]
  simp_rw [fun j => L_step j hb, K_bin hp hp' hb]

theorem gain_mono {p b x : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (h : b ≤ x*p) (hx : 0 < x) (h0 : D 0 x ≤ p * D 0 b) :
    Monotone (gain p b x) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [← sub_nonneg, gain_step hp hp' hb hx]
  exact sub_nonneg.mpr (kernel_order hp hp' hb h hx h0 k)

def reward (p b x : ℝ) := L 0 b - L 0 x + (p*D 0 b-D 0 x)/(1+x)

theorem reward_le {p b x : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 ≤ b)
    (h : b ≤ x*p) (hx : 0 < x) (h0 : D 0 x ≤ p * D 0 b) (k : ℕ) :
    (x+(k+1)) * reward p b x ≤ x * gain p b x k + (k+1) * gain p b x (k+1) := by
  have hm := gain_mono hp hp' hb h hx h0
  have h1 := gain_step hp hp' hb hx 0
  rw [K_zero hp hp' hb] at h1
  have he : (1+x)*reward p b x = x*gain p b x 0 + gain p b x 1 := by
    have h2 : gain p b x 0 = L 0 b-L 0 x := by simp [gain]
    unfold reward
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    nlinarith
  have hb1 : reward p b x ≤ gain p b x 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+x)
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left (hm (show 0 ≤ 1 by decide)) hx.le]
  have hl := hm (Nat.zero_le k)
  have hu := hm (show 1 ≤ k+1 by omega)
  nlinarith only [he,hu,mul_le_mul_of_nonneg_left hl hx.le,mul_le_mul_of_nonneg_left
    (hb1.trans hu) (Nat.cast_nonneg (α := ℝ) k)]

end OrdinaryLieb.Radial
