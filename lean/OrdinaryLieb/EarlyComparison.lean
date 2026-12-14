module
public import OrdinaryLieb.EarlyRecursion

/-! The early comparison reduces to two endpoint tests. The potentially
unstable term in the induction is controlled by completing one square. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Young Exchange
variable {p : Profile} {n h w m : ℕ} {z v q : ℝ} {Λ : n.Partition}

def overhead (p : Profile) (q : ℝ) :=
  1+(p.rho q+(p.beta q)^2/4)/q^2

structure Early (p : Profile) (z : ℝ) : Prop where
  start : p.L z ^2 ≤ p.a*(1+z)^4
  stop : p.U z p.u ^2 + p.u*p.overhead (1+z-p.u) ≤ (1+z)*(1+z-p.u)*p.D

theorem Valid.overhead_anti (a : Valid p) {q' : ℝ} (h : 0 < q) (ht : q ≤ q') :
    p.overhead q' ≤ p.overhead q := by
  unfold overhead
  apply add_le_add le_rfl
  refine div_le_div₀ (by have := p.rho_nonneg q; positivity) ?_ (by positivity)
    (pow_le_pow_left₀ h.le ht 2)
  have hm (r : ℝ) : max 0 (r-2*q') ≤ max 0 (r-2*q) := max_le_max le_rfl (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left (hm _) (by positivity))
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (a.beta_nonneg _) (mul_le_mul_of_nonneg_left (hm _) a.f) 2)
        (by norm_num))

theorem reciprocal_chord {t z v : ℝ} (ht : t < z) (hv : 0 ≤ v) (hu : v ≤ t) :
    t/(z-v) ≤ (t-v)/z + v/(z-t) := by
  have h₁ : 0 < z := by linarith
  have h₂ : 0 < z-t := by linarith
  have h₃ : 0 < z-v := by linarith
  field_simp
  linarith only [mul_nonneg (mul_nonneg (hv.trans hu) hv) (sub_nonneg.mpr hu)]

theorem Valid.U_chord (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t)
    (hv : 0 ≤ v) (hu : v ≤ p.u) :
    p.u*(p.U z v)^2 ≤ (p.u-v)*(p.U z 0)^2+v*(p.U z p.u)^2 := by
  have h₁ := reciprocal_chord (show p.u < 1+z by linarith [a.u_cap]) hv hu
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (a.L_lower hz ht))
  have hh : p.u*p.U z v ≤ (p.u-v)*p.U z 0+v*p.U z p.u := by
    rw [a.U_form hz hu,a.U_form hz a.u.le,a.U_form hz le_rfl,sub_zero]
    simp only [div_eq_mul_inv] at *
    linarith only [h₂]
  have h₃ := a.U_nonneg hz ht hv hu
  linarith only [mul_le_mul_of_nonneg_left hh h₃,
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (p.U z 0-p.U z v)),
    mul_nonneg hv (sq_nonneg (p.U z p.u-p.U z v))]

theorem Early.scalar (hc : Early p z) (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t)
    (hv : 0 ≤ v) (hu : v ≤ p.u) :
    p.U z v ^2 + v*p.overhead (1+z-v) ≤ (1+z)*(1+z-v)*p.d v := by
  have h₀ : p.U z 0 ^2 ≤ (1+z)^2*p.a := by
    rw [U,zero_mul,add_zero,sub_zero,div_pow,div_le_iff₀ (by positivity)]
    linarith only [hc.start]
  have he := a.overhead_anti (show 0 < 1+z-p.u by linarith [a.u_cap])
    (show 1+z-p.u ≤ 1+z-v by linarith)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left hc.stop hv
  have h₃ := a.U_chord hz ht hv hu
  have h₄ := mul_le_mul_of_nonneg_left he (mul_nonneg a.u.le hv)
  have h₅ : 0 ≤ (1+z)*p.b*v*(p.u-v)*p.u :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) a.b_nonneg) hv)
      (sub_nonneg.mpr hu)) a.u.le
  apply le_of_mul_le_mul_left _ a.u
  rw [a.d_early hu]
  unfold D at h₂
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem Early.complete (hc : Early p z) (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t)
    (hv : 0 ≤ v) (hu : v ≤ p.u) {y : ℝ} (hy : 0 ≤ y)
    (hi : (1+z-v)*y ≤ (1+z)*p.P v) :
    p.rhs z v y ≤ (1+y)*((1+z)*(1+z-v)*p.d v) := by
  let q := 1+z-v
  let D := (1+z)*q*p.d v
  let b := p.beta q
  have hq : 0 < q := by unfold q; linarith [a.u_cap]
  have hj : q^2*y ≤ v*D := by
    unfold D q
    unfold P at hi
    linarith only [mul_le_mul_of_nonneg_left hi hq.le]
  have he : (b-D)*y ≤ v*(b^2/4/q^2) := by
    rcases le_total b D with hl | hl
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hy).trans (by positivity)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hl),
      mul_nonneg hv (sq_nonneg (b-2*D))]
  have hh := hc.scalar a hz ht hv hu
  dsimp [D,b,q] at he
  unfold overhead at hh
  unfold rhs
  rw [add_div] at hh
  linarith only [he,hh]

theorem early_bound (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hc : Early p z) (hl : m+1 ≤ n) (hu : scale h m ≤ p.u) :
    (1+z-scale h m)*x Λ m ≤ (1+z)*p.P (scale h m) := by
  induction m with
  | zero => rw [x_zero Λ hl]; simp [P,scale]
  | succ m ih =>
    let v := scale h (m+1)
    have ht : scale h m ≤ v := scale_mono h (Nat.le_succ _)
    have he := ih (prev hl) (ht.trans hu)
    have hx := x_nonneg Λ (prev hl)
    obtain ⟨hz,hk⟩ := s.z_bounds a
    have hv := scale_nonneg h (m+1)
    have hq := s.q_pos a hu
    have hi : (1+z-v)*x Λ m ≤ (1+z)*p.P v :=
      (mul_le_mul_of_nonneg_right (by linarith : 1+z-v ≤ 1+z-scale h m) hx).trans
      (he.trans (mul_le_mul_of_nonneg_left (mul_le_mul ht (a.d_mono ht)
        (a.d_pos (scale_nonneg ..)).le hv) (by positivity)))
    have hf := hc.complete a hz hk hv hu hx hi
    have hr := (early_recursion s a hw hl rfl hu).trans (mul_le_mul_of_nonneg_left hf hv)
    apply le_of_mul_le_mul_left _ (mul_pos (add_pos_of_pos_of_nonneg one_pos hx) hq)
    rw [P]
    linarith only [hr]

end OrdinaryLieb.Envelope.Profile
