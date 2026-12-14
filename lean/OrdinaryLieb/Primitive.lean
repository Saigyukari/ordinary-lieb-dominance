module
public import OrdinaryLieb.MeanBarrier

/-! An elementary comparison function for the log return. The free
parameter l gives the tangent to log r. At the mean height of r on the
interval, the polynomial remainder cancels at the two endpoints. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt.Curve
open Set Real
variable {c : Curve} {M v L l : ℝ}

def base (c : Curve) (v : ℝ) :=
  v*(1-log (c.r v)) + c.N*log (1-c.X v/c.N)

def average (c : Curve) (L M : ℝ) :=
  1+(c.α-1/c.N)*(L+M)/2+c.β*(L^2+L*M+M^2)/3

def poly (c : Curve) (l v : ℝ) :=
  (1-l)*v+(c.α-1/c.N)*v^2/2+c.β*v^3/3

def tangent (c : Curve) (l v : ℝ) := v*log l+c.poly l v/l

def primitive (c : Curve) (l v : ℝ) := c.base v+c.tangent l v
def integrand (c : Curve) (v : ℝ) := c.g v*c.X' v/(1-c.X v/c.N)

@[simp] theorem base_zero (c : Curve) : c.base 0 = 0 := by simp [base]

theorem tangent_diff (c : Curve) (L M : ℝ) :
    c.tangent (c.average L M) M - c.tangent (c.average L M) L =
      (M-L)*log (c.average L M) := by
  have h : c.poly (c.average L M) M = c.poly (c.average L M) L := by
    unfold average poly
    ring
  rw [tangent,tangent,h]
  ring

theorem r_deriv (c : Curve) (v : ℝ) :
    HasDerivAt c.r (c.α+2*c.β*v-1/c.N) v :=
  ((c.g_deriv v).const_add 1).sub ((hasDerivAt_id' v).div_const _)

theorem poly_deriv (c : Curve) (l v : ℝ) :
    HasDerivAt (c.poly l) (c.r v-l) v := by
  have hi := hasDerivAt_id' v
  have he := ((hi.const_mul (1-l)).add (((hi.fun_pow 2).const_mul (c.α-1/c.N)).div_const 2)).add
    (((hi.fun_pow 3).const_mul c.β).div_const 3)
  convert he using 1
  · rfl
  unfold r g
  norm_num
  ring

theorem tangent_deriv (c : Curve) (l v : ℝ) :
    HasDerivAt (c.tangent l) (log l+(c.r v-l)/l) v := by
  have he := ((hasDerivAt_id' v).mul_const (log l)).add ((c.poly_deriv l v).div_const l)
  rw [one_mul] at he
  exact he

theorem Good.cancel (d : c.Good M) (hv : v ∈ Icc 0 M) :
    1-v*((c.α+2*c.β*v-1/c.N)/c.r v) =
    (1+c.g v)*c.X' v/(1-c.X v/c.N) := by
  have hr := d.r_pos hv
  have ht := d.remain hv
  have hn := d.N
  have hg := d.den hv.1
  have he : 1-c.X v/c.N = c.r v/(1+c.g v) := by
    rw [X,r]
    field_simp
  rw [he,X']
  field_simp
  unfold r g
  field_simp
  ring

theorem Good.base_deriv (d : c.Good M) (hv : v ∈ Icc 0 M) :
    HasDerivAt c.base (c.integrand v-log (c.r v)) v := by
  have h₁ := (hasDerivAt_id' v).mul (((c.r_deriv v).log (d.r_pos hv).ne').const_sub 1)
  have h₂ := ((((d.x_deriv hv.1).div_const c.N).const_sub 1).log
    (d.remain hv).ne').const_mul c.N
  have he := h₁.add h₂
  convert he using 1
  · rfl
  have ht : c.N*(-(c.X' v/c.N)/(1-c.X v/c.N)) = -(c.X' v/(1-c.X v/c.N)) := by
    rw [← mul_div_assoc,mul_neg,mul_div_cancel₀ _ d.N.ne',neg_div]
  rw [ht]
  unfold integrand
  have hh := d.cancel hv
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem Good.primitive_deriv (d : c.Good M) (hv : v ∈ Icc 0 M) (l : ℝ) :
    HasDerivAt (c.primitive l) (c.integrand v-log (c.r v)+(log l+(c.r v-l)/l)) v :=
  (d.base_deriv hv).add (c.tangent_deriv l v)

theorem Good.tangent_le (d : c.Good M) (hv : v ∈ Icc 0 M) (hl : 0 < l) :
    c.integrand v ≤ c.integrand v-log (c.r v)+(log l+(c.r v-l)/l) := by
  have he := log_le_sub_one_of_pos (div_pos (d.r_pos hv) hl)
  rw [log_div (d.r_pos hv).ne' hl.ne'] at he
  rw [sub_div,div_self hl.ne']
  linarith only [he]

end OrdinaryLieb.Tilt.Curve
