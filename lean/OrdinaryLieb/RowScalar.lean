module
public import OrdinaryLieb.Retention

/-! Scalar control of the two directed row weights. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Gauss

def d : ℝ := 4.2
def ρ : ℝ := 4/5

theorem d_pos : 0 < d := by norm_num [d]
theorem rho_pos : 0 < ρ := by norm_num [ρ]

variable {r x y t s : ℝ}

theorem A_nn (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ A r := by
  unfold A V ell
  have : 0 ≤ 1-r := by linarith
  positivity
theorem B_nn (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ B r := by
  unfold B V ell
  have : 0 ≤ 1-r := by linarith
  positivity
theorem R_nn (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ R r := by
  unfold R V
  have : 0 ≤ 1-r := by linarith
  positivity
theorem U_nn (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ U r :=
  add_nonneg (A_nn hr hu) (B_nn hr hu)
theorem corr_nn (hr : 0 ≤ r) (hu : r ≤ 1) (hx : 0 ≤ x) : 0 ≤ correction r x :=
  div_nonneg (sq_nonneg _) (add_nonneg hr (mul_nonneg (sub_nonneg.mpr hu) hx))

theorem U_late (hr : ρ ≤ r) (hu : r ≤ 1) : U r ≤ 0.63 := by
  unfold ρ at hr
  obtain ⟨a,b,ha,hb,hh,he⟩ := Radial.homogeneous (by norm_num) hr hu
  apply sub_nonneg.mp
  rw [he]
  unfold U A B V ell
  field_simp
  ring_nf
  positivity

theorem U_gap (hr : 0 ≤ r) (hu : r ≤ 1) : (B r-U r/2)*d*ρ^2 ≤ 1 := by
  obtain ⟨a,b,ha,hb,hh,he⟩ := Radial.homogeneous (by norm_num) hr hu
  apply sub_nonneg.mp
  rw [he]
  unfold d ρ U B A V ell
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
theorem U_sq (hr : 0 ≤ r) (hu : r ≤ 1) : (U r)^2 ≤ 5/2*R r := by
  obtain ⟨a,b,ha,hb,hh,he⟩ := Radial.homogeneous (by norm_num) hr hu
  apply sub_nonneg.mp
  rw [he]
  unfold U B A R V ell
  field_simp
  ring_nf
  positivity

theorem U_res (hr : 0 ≤ r) (hu : r ≤ 1) : (1-r)*U r ≤ 0.28 := by
  apply sub_nonneg.mp
  rcases le_total r (1/2) with hl|hl
  · obtain ⟨a,b,ha,hb,hh,he⟩ := Radial.homogeneous (by norm_num) hr hl
    rw [he]
    unfold U B A V ell
    field_simp
    ring_nf
    positivity
  obtain ⟨a,b,ha,hb,hh,he⟩ := Radial.homogeneous (by norm_num) hl hu
  rw [he]
  unfold U B A V ell
  field_simp
  ring_nf
  positivity

theorem loss_square {k : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hx : 0 ≤ x)
    (hk : 0 ≤ k) (hb : (1-r)*k ≤ 0.37632) :
    k*x-correction r x ≤ 0.313*r*k^2 := by
  let D := r+(1-r)*x
  have hD : 0 < D := add_pos_of_pos_of_nonneg hr (mul_nonneg (sub_nonneg.mpr hu) hx)
  have he : 1.118*k*x - 0.312481*k^2*D ≤ correction r x := by
    apply (le_div_iff₀ hD).mpr
    linarith only [sq_nonneg (x-0.559*k*D)]
  unfold D at he
  linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ k*x by positivity),
    show 0 ≤ k*x by positivity,show 0 ≤ r*k^2 by positivity]

end OrdinaryLieb.Gauss
