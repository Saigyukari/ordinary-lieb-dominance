module
public import OrdinaryLieb.Trial

/-! Weights for a pair of consecutive steps. Monotonicity of the
weights prevents an accumulation of logarithmic errors. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
variable {n m x y z d u v : ℝ}

def mass (n m x y : ℝ) := (n-m)*y+m*x
def share (n m x y : ℝ) := m*x/mass n m x y

theorem mass_pos (hm : 0 ≤ m) (hn : m < n) (hx : 0 < x) (hy : 0 < y) :
    0 < mass n m x y := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hn) hy) (mul_nonneg hm hx.le)

theorem share_bounds (hm : 0 ≤ m) (hn : m < n) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ share n m x y ∧ share n m x y ≤ 1 :=
  ⟨div_nonneg (mul_nonneg hm hx.le) (mass_pos hm hn hx hy).le,
    (div_le_one (mass_pos hm hn hx hy)).mpr
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hn.le) hy.le))⟩

theorem share_le (hm : 0 ≤ m) (hn : m < n) (hx : 0 < x) (hy : 0 < y)
    (hl : 2*m+1 ≤ n) (hd : x-y ≤ 1/n) (hc : 0.78 ≤ y) :
    share n m x y ≤ 1/2 := by
  have hp := hm.trans_lt hn
  have he : m*(1/n) ≤ 1/2 := by field_simp; linarith
  have hf := (mul_le_mul_of_nonneg_left hd hm).trans he
  apply (div_le_iff₀ (mass_pos hm hn hx hy)).mpr
  unfold mass
  linarith [mul_le_mul_of_nonneg_right hl hy.le]

theorem share_pair (hm : 0 ≤ m) (hn : m < n) (hx : 0 < x) (hy : 0 < y)
    (he : (n-m)*y*v+m*x*u ≤ 0) :
    (1-share n m x y)*v + share n m x y*u ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (mass_pos hm hn hx hy)
  rw [share,mul_add,← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (mass_pos hm hn hx hy).ne',
    ← mul_assoc,mul_div_cancel₀ _ (mass_pos hm hn hx hy).ne',mass,add_sub_cancel_right]
  exact he

theorem share_mono (hm : 0 ≤ m) (hn : m+1 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : 0 ≤ d) (hl : n*d ≤ y) (he : x+z ≤ 2*y+2*d) :
    share n m x y ≤ share n (m+1) y z := by
  have h₀ : 0 < n := by linarith
  have ht : x*z ≤ (y+d)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) he 2,sq_nonneg (x-z)]
  have hd' : d ≤ y := by nlinarith
  have hi : n*(x*z-y^2) ≤ 4*y^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht h₀.le, mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 2*y+d by positivity),mul_le_mul_of_nonneg_left hd' hy.le,sq_nonneg y]
  have hj := mul_le_mul_of_nonneg_left hi (mul_nonneg hm (sub_pos.mpr hn).le)
  have hk := mul_le_mul_of_nonneg_right (show m*(n-(m+1))*4 ≤ n^2 by
    nlinarith [sq_nonneg (n-2*m)]) (sq_nonneg y)
  rw [share,share,div_le_div_iff₀ (mass_pos hm (by linarith) hx hy)
    (mass_pos (by linarith) hn hy hz),mass,mass]
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hj,hk]

theorem share_near (hm : 0 ≤ m) (hn : m < n) (hx : 0.78 ≤ x) (hy : 0.78 ≤ y)
    (hd : |x-y| ≤ 0.014) : |share n m x y - m/n| ≤ 0.0045 := by
  have h₀ := hm.trans_lt hn
  have h₁ := mass_pos hm hn (by linarith : 0 < x) (by linarith : 0 < y)
  have he : share n m x y - m/n = m*(n-m)*(x-y)/(n*mass n m x y) := by
    rw [share]
    field_simp
    unfold mass
    ring
  have ht := sub_pos.mpr hn
  have hs : 0.78*n ≤ mass n m x y := by
    unfold mass
    linarith [mul_le_mul_of_nonneg_left hx hm,mul_le_mul_of_nonneg_left hy ht.le]
  rw [he,abs_div,abs_mul,abs_of_nonneg (mul_nonneg hm ht.le),
    abs_of_pos (mul_pos h₀ h₁),div_le_iff₀ (by positivity)]
  have hf := mul_le_mul_of_nonneg_left hd (mul_nonneg hm ht.le)
  nlinarith only [hf,mul_le_mul_of_nonneg_left hs h₀.le,sq_nonneg (n-2*m),sq_nonneg n]

end OrdinaryLieb.Envelope
