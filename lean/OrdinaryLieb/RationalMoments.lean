module
public import OrdinaryLieb.TwoTest

/-! Rational lower bounds on both Stieltjes integrals, uniform in t. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial

def lowerD (t : ℝ) := (1.66+2.51*t)/(0.20224+2.169*t+1.875*t^2)
def lowerR (t : ℝ) := (0.12459+0.13408*t)/(0.11151+0.44108*t+0.20224*t^2)

theorem homogeneous {x l r : ℝ} (h : l < r) (hl : l ≤ x) (hr : x ≤ r) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ x = (l*a+r*b)/(a+b) := by
  refine ⟨r-x,x-l,by linarith,by linarith,by linarith,?_⟩
  apply (eq_div_iff (by linarith)).mpr
  ring

theorem e_param :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ e = (1.3408*a+1.341*b)/(a+b) :=
  homogeneous (by norm_num) anchor.1 anchor.2

set_option maxHeartbeats 800000 in
theorem lowerD_le {t : ℝ} (ht : 0 < t) : lowerD t ≤ bracket (fun _ => 1) t := by
  obtain ⟨a,b,ha,hb,hh,he⟩ := e_param
  have hn : 1.66+2.51*t ≤ N e f j t := by
    apply sub_nonneg.mp
    unfold N j f
    rw [he]
    field_simp
    ring_nf
    positivity
  have hm : M e f j t ≤ 0.20224+2.169*t+1.875*t^2 := by
    apply sub_nonneg.mp
    unfold M j f
    rw [he]
    field_simp
    ring_nf
    positivity
  have hm' : 0.10 ≤ M e f j t := by
    apply sub_nonneg.mp
    unfold M j f
    rw [he]
    field_simp
    ring_nf
    positivity
  have hpos : 0 < M e f j t := by linarith
  exact (div_le_div₀ (le_trans (by positivity) hn) hn hpos hm).trans (m_left.lower ht hpos)

set_option maxHeartbeats 1200000 in
theorem lowerR_le {t : ℝ} (ht : 0 < t) : lowerR t ≤ bracket (fun x => x) t := by
  obtain ⟨a,b,ha,hb,hh,he⟩ := e_param
  have hn : 0.12459+0.13408*t ≤ N u v r t := by
    apply sub_nonneg.mp
    unfold N u v r j f
    rw [he]
    field_simp
    ring_nf
    positivity
  have hm : M u v r t ≤ 0.11151+0.44108*t+0.20224*t^2 := by
    apply sub_nonneg.mp
    unfold M u v r j f
    rw [he]
    field_simp
    ring_nf
    positivity
  have hm' : 0.10 ≤ M u v r t := by
    apply sub_nonneg.mp
    unfold M u v r j f
    rw [he]
    field_simp
    ring_nf
    positivity
  have hpos : 0 < M u v r t := by linarith
  exact (div_le_div₀ (le_trans (by positivity) hn) hn hpos hm).trans (m_right.lower ht hpos)

theorem mean_sq : Mean (fun x => x^2) 2 := by
  simpa [Nat.factorial] using Mean.pow 2
theorem mean_cube : Mean (fun x => x^3) 6 := by
  simpa [Nat.factorial] using Mean.pow 3

theorem A_minor {t : ℝ} (ht : 0 < t) : (t+3)/(t^2+4*t+2) ≤ A t := by
  let a := (t+4)/(t^2+4*t+2)
  let b := 1/(t^2+4*t+2)
  have hh := (((mean_one.mul (2*a-t*a^2)).add (mean_X.mul (2*t*a*b-a^2-2*b))).add
    (mean_sq.mul (2*a*b-t*b^2))).sub (mean_cube.mul (b^2))
  refine le_trans (le_of_eq ?_) (hh.le (mean_A ht) ?_)
  · unfold a b
    field_simp
    ring
  intro x hx
  apply sub_nonneg.mp
  convert div_nonneg (sq_nonneg (1-(t+x)*(a-b*x))) (show 0 ≤ t+x by positivity) using 1
  field_simp
  ring

theorem A_major {t : ℝ} (ht : 0 < t) : A t ≤ (t+1)/(t*(t+2)) := by
  have hh := (mean_one.sub (mean_X.mul ((t+4)/(t+2)^2))).add
    (mean_sq.mul (1/(t+2)^2))
  apply (le_div_iff₀ (by positivity : 0<t*(t+2))).mpr
  have h : t*A t ≤ 1 - (t+4)/(t+2)^2*1 + 1/(t+2)^2*2 := by
    apply ((mean_A ht).mul t).le hh
    intro x hx
    apply sub_nonneg.mp
    convert div_nonneg (mul_nonneg hx.le (sq_nonneg (x-2)))
      (show 0 ≤ (t+x)*(t+2)^2 by positivity) using 1
    field_simp
    ring
  rw [show A t*(t*(t+2)) = (t*A t)*(t+2) by ring]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ t+2)).trans (le_of_eq ?_)
  field_simp
  ring

end OrdinaryLieb.Radial
