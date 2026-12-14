module
public import OrdinaryLieb.Integration

/-! A rational majorant for the logarithm on the entire positive axis.
Its defect has derivative (x - 1)^9 / (x * q(x)^2). -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.LogBound
open Real Set

def P (x : ℝ) := (x-1)*(6*x^4+481*x^3+1881*x^2+1281*x+131)
def Q (x : ℝ) := 5*x^4+40*x^3+60*x^2+20*x+1
def up (x : ℝ) := P x / (30*Q x)
def low (x : ℝ) := -up x⁻¹
def defect (x : ℝ) := up x-log x

variable {x : ℝ}

theorem Q_pos (h : 0 < x) : 0 < Q x := by unfold Q; positivity

theorem p_deriv (x : ℝ) :
    HasDerivAt P (30*x^4+1900*x^3+4200*x^2-1200*x-1150) x := by
  have hi := hasDerivAt_id' x
  have he := (hi.sub_const 1).mul ((((((hi.fun_pow 4).const_mul 6).add
    ((hi.fun_pow 3).const_mul 481)).add ((hi.fun_pow 2).const_mul 1881)).add
    (hi.const_mul 1281)).add_const 131)
  convert he using 1
  · rfl
  norm_num
  ring

theorem q_deriv (x : ℝ) :
    HasDerivAt Q (20*x^3+120*x^2+120*x+20) x := by
  have hi := hasDerivAt_id' x
  have he := (((((hi.fun_pow 4).const_mul 5).add ((hi.fun_pow 3).const_mul 40)).add
    ((hi.fun_pow 2).const_mul 60)).add (hi.const_mul 20)).add_const 1
  convert he using 1
  · rfl
  norm_num
  ring

theorem defect_deriv (h : 0 < x) :
    HasDerivAt defect ((x-1)^9/(x*Q x^2)) x := by
  have hh := Q_pos h
  have he := ((p_deriv x).div ((q_deriv x).const_mul 30) (by positivity)).sub
    (hasDerivAt_log h.ne')
  convert he using 1
  · rfl
  field_simp
  unfold P Q
  ring

theorem log_up (h : 0 < x) : log x ≤ up x := by
  have he : defect 1 = 0 := by simp [defect,up,P]
  apply sub_nonneg.mp -- reduce to the minimum at one
  rcases le_total 1 x with hx | hx
  · have hu : MonotoneOn defect (Icc 1 x) := by
      have dd : ∀ y ∈ Icc (1:ℝ) x, 0 < y := fun _ hy => lt_of_lt_of_le zero_lt_one hy.1
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun _ hy => (defect_deriv (dd _ hy)).continuousAt.continuousWithinAt
      · exact fun _ hy => (defect_deriv (dd _ (interior_subset hy))).differentiableAt.differentiableWithinAt
      · intro y hy
        have hh := (interior_subset hy : y ∈ Icc (1:ℝ) x)
        have := dd _ hh
        rw [(defect_deriv this).deriv]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hh.1) _) (by positivity)
    exact he.ge.trans (hu (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)
  · have hu : AntitoneOn defect (Icc x 1) := by
      have dd : ∀ y ∈ Icc x 1, 0 < y := fun _ hy => h.trans_le hy.1
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun _ hy => (defect_deriv (dd _ hy)).continuousAt.continuousWithinAt
      · exact fun _ hy => (defect_deriv (dd _ (interior_subset hy))).differentiableAt.differentiableWithinAt
      · intro y hy
        have hh := (interior_subset hy : y ∈ Icc x 1)
        have := dd _ hh
        rw [(defect_deriv this).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          ((by decide : Odd 9).pow_nonpos (sub_nonpos.mpr hh.2)) (by positivity)
    exact he.ge.trans (hu (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)

theorem low_log (h : 0 < x) : low x ≤ log x := by
  have he := log_up (inv_pos.mpr h)
  rw [log_inv] at he
  exact neg_le.mp he

end OrdinaryLieb.LogBound
