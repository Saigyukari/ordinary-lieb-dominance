module
public import OrdinaryLieb.EarlyComparison

/-! After the join use the exterior feedback inequality. The trial
ratios enter as a pair, with the same weights as the actual ones. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Young Exchange
variable {p : Profile} {n h w m : ℕ} {z v q : ℝ} {Λ : n.Partition}

structure Late (p : Profile) (z : ℝ) : Prop where
  start : p.u*(p.u+z)+z*(p.k-z) ≤ p.γ*(1+z)^2*p.u*p.D
  stop : (1+z)*(1+z+z)+z*(p.k-z) ≤ p.γ*(1+z)^2*(1+z)*(p.A+p.B*(1+z))

theorem Late.scalar (hc : Late p z) (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t)
    (hv : p.u ≤ v) (hu : v ≤ 1+z) :
    v*(v+z)+z*(p.k-z) ≤ p.γ*(1+z)^2*p.P v := by
  have h₁ := hc.start
  have h₂ := hc.stop
  have hh : p.D = p.A+p.B*p.u := by unfold A; ring
  rw [hh] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+z by positivity))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sub_nonneg.mpr hv) a.u.le)
  have h₅ := mul_nonneg (mul_nonneg hz (sub_nonneg.mpr (ht.trans p.k_ge)))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
      (show 0 ≤ 1+z-p.u by linarith [a.u_cap]))
  apply le_of_mul_le_mul_left _ (show 0 < (1+z-p.u)*p.u*(1+z) by
    have := a.u
    have : 0 < 1+z-p.u := by linarith [a.u_cap]
    positivity)
  rw [P,a.d_late hv]
  have hv₀ := a.u.le.trans hv
  linarith only [mul_le_mul_of_nonneg_left h₃ hv₀,mul_le_mul_of_nonneg_left h₄ hv₀,h₅]

theorem Fits.ceiling (s : Fits p n h w z) (hw : Window Λ h w) :
    Chains.ceiling h w ≤ (1+p.k)*(h:ℝ)^2 := by
  have hh : (h:ℝ) ≤ w := Nat.cast_le.mpr hw.hw
  have hh' : 0 ≤ (h:ℝ) := by positivity
  have h₁ := s.width
  apply max_le
  · have hb : 0 ≤ (h:ℝ)+w := by positivity
    have ht := pow_le_pow_left₀ hb
      (show (h:ℝ)+w ≤ (2+p.t)*(h:ℝ) by linarith) 2
    have hs : p.t+p.t^2/4 ≤ p.k := le_max_left _ _
    linarith only [ht,mul_le_mul_of_nonneg_right hs (sq_nonneg (h:ℝ))]
  · have ht := pow_le_pow_left₀ (sub_nonneg.mpr hh) h₁ 2
    have hs : 2*p.t+p.t^2/8-1 ≤ p.k := le_max_right _ _
    linarith only [ht,mul_le_mul_of_nonneg_right h₁ hh',
      mul_le_mul_of_nonneg_right hs (sq_nonneg (h:ℝ))]

theorem Valid.d_scale (a : Valid p) {u v : ℝ} (hu : 0 ≤ u) (ht : u ≤ v) :
    u*p.d v ≤ v*p.d u := by
  have hv := hu.trans ht
  rcases le_total u p.u with h | h
  · rw [a.d_early h]
    exact (mul_le_mul_of_nonneg_left (show p.d v ≤ p.a+p.b*v from min_le_left _ _) hu).trans
      (by linarith [mul_le_mul_of_nonneg_right ht a.a.le])
  rw [a.d_late h,a.d_late (h.trans ht)]
  linarith [mul_le_mul_of_nonneg_right ht (a.a.le.trans a.A_ge)]

theorem Valid.P_prev (a : Valid p) (h m : ℕ) :
    (m+1:ℝ)*p.P (scale h m) ≥ ((m+1:ℝ)-2)*p.P (scale h (m+1)) := by
  have ht := a.d_scale (scale_nonneg h m) (scale_mono h (Nat.le_succ m))
  have he : (m+1:ℝ)*scale h m = m*scale h (m+1) := by
    rw [scale,scale,Nat.cast_succ]
    ring
  have hi := mul_le_mul_of_nonneg_left ht (show 0 ≤ (m+1:ℝ) by positivity)
  rw [← mul_assoc,he] at hi
  have hp := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m (α:=ℝ))
  have hg : 0 ≤ scale h (m+1)*p.d (scale h (m+1)) :=
    mul_nonneg (scale_nonneg ..) (a.d_pos (scale_nonneg ..)).le
  apply le_of_mul_le_mul_left _ (show 0 < (m+1:ℝ) by positivity)
  unfold P
  have hf := congrArg (fun t => (m+1:ℝ)*t*p.d (scale h m)) he
  linarith only [hf,hp,hg]

theorem Fits.γ_bound (s : Fits p n h w z) (a : Valid p) :
    p.γ*(n:ℝ)^2 ≤ (n:ℝ)*(n-2) := by
  have h₁ : 0 < p.h₀ := by linarith [a.h₀]
  have he := (pow_le_pow_left₀ h₁.le s.height 2).trans (s.n_bounds a).1
  rw [γ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n (α:=ℝ))]

theorem Fits.allowance (s : Fits p n h w z) (a : Valid p) (m : ℕ) :
    p.γ*(n:ℝ)^2*p.P (scale h (m+1)) ≤
      (n:ℝ)*(n-(m+1):ℝ)*p.P (scale h (m+1)) + (n:ℝ)*(m+1)*p.P (scale h m) := by
  have hi := mul_le_mul_of_nonneg_left (a.P_prev h m) (Nat.cast_nonneg n (α:=ℝ))
  have hh : 0 ≤ p.P (scale h (m+1)) :=
    mul_nonneg (scale_nonneg ..) (a.d_pos (scale_nonneg ..)).le
  linarith only [hi,mul_le_mul_of_nonneg_right (s.γ_bound a) hh]

theorem late_bound (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hc : Late p z) (hl : m+2 ≤ n) (hu : p.u ≤ scale h (m+1)) :
    (n-(m+1):ℝ)^2*x Λ (m+1) + (m+1:ℝ)*(n-m:ℝ)*x Λ m ≤
      (n:ℝ)*(n-(m+1):ℝ)*p.P (scale h (m+1)) + (n:ℝ)*(m+1)*p.P (scale h m) := by
  have he := exterior_feedback hw (s.wide a) hl
  obtain ⟨hz,ht⟩ := s.z_bounds a
  have hm : scale h (m+1) ≤ 1+z := by
    rw [scale,div_le_iff₀ (sq_pos_of_pos (s.h_pos a)),← s.size]
    exact Nat.cast_le.mpr (prev hl)
  have hf := hc.scalar a hz ht hu hm
  have hi : scale h (m+1)*(h:ℝ)^2 = m+1 := by rw [s.time a,Nat.cast_succ]
  have hg : (n:ℝ)-(h:ℝ)^2 = z*(h:ℝ)^2 := by rw [s.size]; ring
  have h₀ := (s.n_bounds a).1
  have hk := mul_le_mul_of_nonneg_left (s.ceiling hw) (sub_nonneg.mpr h₀)
  refine he.trans (le_trans ?_ (s.allowance a m))
  calc
    _ ≤ (m+1:ℝ)*(m+1+(n-(h:ℝ)^2)) + (n-(h:ℝ)^2)*((1+p.k)*(h:ℝ)^2-n) :=
      by linarith [Nat.cast_nonneg m (α := ℝ)]
    _ = ((h:ℝ)^2)^2 * (scale h (m+1)*(scale h (m+1)+z)+z*(p.k-z)) := by
      rw [hg,← hi,s.size]; ring
    _ ≤ ((h:ℝ)^2)^2 * (p.γ*(1+z)^2*p.P (scale h (m+1))) :=
      mul_le_mul_of_nonneg_left hf (sq_nonneg _)
    _ = _ := by rw [s.size]; ring

end OrdinaryLieb.Envelope.Profile
