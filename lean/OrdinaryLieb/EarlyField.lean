module
public import OrdinaryLieb.PointCost

/-! A bound on the unused-field contribution at a rescaled time. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
open Young Exchange

def scale (h m : ℕ) : ℝ := (m:ℝ)/(h:ℝ)^2

theorem scale_nonneg (h m : ℕ) : 0 ≤ scale h m := by unfold scale; positivity

theorem scale_mono (h : ℕ) : Monotone (scale h) :=
  fun _ _ hm => div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)

namespace Profile
variable {p : Profile} {n h w m : ℕ} {z v q t : ℝ} {Λ : n.Partition}

theorem Fits.time (s : Fits p n h w z) (a : Valid p) (m : ℕ) :
    scale h m * (h:ℝ)^2 = m := div_mul_cancel₀ _ (sq_pos_of_pos (s.h_pos a)).ne'

theorem Fits.remaining (s : Fits p n h w z) (a : Valid p) (m : ℕ) :
    (1+z-scale h m) * (h:ℝ)^2 = (n-m:ℝ) := by rw [sub_mul,s.time a,s.size]

theorem Fits.q_pos (s : Fits p n h w z) (a : Valid p) (ht : t ≤ p.u) :
    0 < 1+z-t := by linarith [(s.z_bounds a).1,a.u_cap]

theorem Valid.U_nonneg (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t)
    (hl : 0 ≤ v) (hv : v ≤ p.u) : 0 ≤ p.U z v := by
  have hm := (show 0 ≤ z*(1+z) by positivity).trans (a.L_lower hz ht)
  have hh : 0 ≤ 1-v := by linarith [a.u_cap]
  unfold U
  exact div_nonneg (by positivity) (by linarith)

theorem Valid.U_form (a : Valid p) (hz : 0 ≤ z) (hv : v ≤ p.u) :
    p.U z v = v+z+(p.L z-z*(1+z))/(1+z-v) := by
  have ht : 0 < 1+z-v := by linarith [a.u_cap]
  unfold U
  field_simp
  ring

theorem Valid.U_mono (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t)
    (hv : v ≤ t) (hu : t ≤ p.u) : p.U z v ≤ p.U z t := by
  rw [a.U_form hz (hv.trans hu),a.U_form hz hu]
  exact add_le_add (by linarith) (div_le_div_of_nonneg_left
    (sub_nonneg.mpr (a.L_lower hz ht)) (by linarith [a.u_cap]) (by linarith))

theorem Fy_scaled (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : m+2 ≤ n) {ν : (m+1).Partition} (hp : paths ν Λ ≠ 0)
    (ht : scale h (m+1) ≤ v) (hv : v ≤ p.u) :
    |Fy Λ hl ν| ≤ (n-(m+1):ℝ)*h*p.U z v := by
  let t := scale h (m+1)
  obtain ⟨hz,hk⟩ := s.z_bounds a
  have h₀ := s.h_pos a
  have hN : 0 < (n-(m+1):ℝ) := sub_pos.mpr (by exact_mod_cast (show m+1 < n from hl))
  have hh : 0 < 1+z-t := s.q_pos a (ht.trans hv)
  have he : t*(h:ℝ)^2 = m+1 := (s.time a (m+1)).trans (Nat.cast_succ _)
  have hn : (n-(m+1):ℝ) = (1+z-t)*(h:ℝ)^2 := by rw [s.size,sub_mul,he]
  refine (Fy_bound hw hl hp).trans ((add_le_add_left (s.content a hw) _).trans ?_)
  refine le_trans (b := (n-(m+1):ℝ)*h*p.U z t) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (a.U_mono hz hk ht hv) (by positivity))
  rw [hn,← he,U]
  field_simp

theorem avg_Fy (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : m+2 ≤ n) (ht : scale h (m+1) ≤ v) (hv : v ≤ p.u) :
    expect Λ (fun ν => Fy Λ hl ν ^ 2) ≤ (n-(m+1):ℝ)^2*(h:ℝ)^2*(p.U z v)^2 := by
  rw [← mul_pow,← mul_pow]
  refine (expect_le (g := fun _ => ((n-(m+1):ℝ)*h*p.U z v)^2) ?_).trans_eq
    (expect_const Λ (prev hl) _)
  intro ν hp
  exact sq_le_sq.mpr ((Fy_scaled s a hw hl hp ht hv).trans (le_abs_self _))

end Profile
end OrdinaryLieb.Envelope
