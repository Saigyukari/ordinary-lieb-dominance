module
public import OrdinaryLieb.EarlyField

/-! The two conditional second moments give one inequality for
successive excess ratios. It includes the first nonconstant level. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
open Young Exchange
variable {p : Profile} {n h w m : ℕ} {z v q : ℝ} {Λ : n.Partition}

theorem rho_nonneg (p : Profile) (q : ℝ) : 0 ≤ p.rho q := by unfold rho; positivity

theorem Valid.beta_nonneg (a : Valid p) (q : ℝ) : 0 ≤ p.beta q :=
  mul_nonneg a.f (le_max_left ..)

theorem scalar_step {N H m v q U y y' x F C r b : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hm : 0 ≤ m) (hv : m ≤ v*H)
    (hq : 0 < q) (hd : H*q ≤ N) (hr : 0 ≤ r)
    (ht : N^2*x = m*y) (hf : N^2*(1+x)*y' = F+m*C)
    (hF : F ≤ N^2*H*U^2) (hC : C ≤ N^2+H^2*r+H*b*y) :
    (1+x)*y' ≤ H*(U^2+v*(1+r/q^2)+b*x) := by
  have hh : H^2*r ≤ N^2*(r/q^2) := by
    field_simp
    have he := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hd 2) hr
    rw [mul_pow] at he
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hh hm
  have h₂ := mul_le_mul_of_nonneg_right hv (show 0 ≤ N^2*(1+r/q^2) by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hN)
  linarith only [hF,hf,mul_le_mul_of_nonneg_left hC hm,congrArg (fun t => H*b*t) ht,h₁,h₂]

def rhs (p : Profile) (z v x : ℝ) :=
  p.U z v ^2 + v*(1+p.rho (1+z-v)/(1+z-v)^2) + p.beta (1+z-v)*x

theorem y_first (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : 1 ≤ n) (hv : 0 ≤ v) (hu : v ≤ p.u) :
    (1+x Λ 0)*y2 Λ hl ≤ (h:ℝ)^2*p.rhs z v (x Λ 0) := by
  obtain ⟨hz,ht⟩ := s.z_bounds a
  have hL := hw.content_nonneg
  have hi := a.U_mono hz ht hv hu
  rw [U,zero_mul,add_zero,sub_zero] at hi
  have he : 2*(contentSum Λ:ℝ) ≤ (n:ℝ)*h*p.U z v := by
    refine (s.content a hw).trans ?_
    have hj := (div_le_iff₀ (show 0 < 1+z by positivity)).mp hi
    rw [s.size]
    linarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ (h:ℝ)^3 by positivity)]
  rw [x_zero Λ hl,add_zero,one_mul,rhs,mul_zero,add_zero]
  apply le_trans (b := (h:ℝ)^2*p.U z v^2)
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (s.n_pos a))
    rw [y2_first]
    simpa only [mul_pow,mul_assoc] using pow_le_pow_left₀ hL he 2
  have hr := p.rho_nonneg (1+z-v)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem y_step (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : m+1 ≤ n) (ht : scale h m ≤ v) (hu : v ≤ p.u) :
    (1+x Λ m)*y2 Λ hl ≤ (h:ℝ)^2*p.rhs z v (x Λ m) := by
  cases m with
  | zero => exact y_first s a hw hl ((scale_nonneg ..).trans ht) hu
  | succ m =>
    have h₁ := s.h_pos a
    have hm : (m+1:ℝ) ≤ v*(h:ℝ)^2 := by
      rw [← Nat.cast_succ,← s.time a (m+1)]
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    have hq : 1+p.z₀-p.u ≤ 1+z-v := by linarith [s.start]
    have hd : (h:ℝ)^2*(1+z-v) ≤ (n-(m+1):ℝ) := by rw [s.size]; linarith
    have hN : 0 < (n-(m+1):ℝ) := sub_pos.mpr (by exact_mod_cast (show m+1 < n from hl))
    exact scalar_step hN (sq_pos_of_pos h₁) (by positivity) hm (s.q_pos a hu) hd
      (p.rho_nonneg _) (first_ratio Λ hl) (second_ratio Λ hl)
      (avg_Fy s a hw hl ht hu) (average_cost s a hw (prev hl) hq hd)

theorem early_recursion (s : Fits p n h w z) (a : Valid p) (hw : Window Λ h w)
    (hl : m+2 ≤ n) (hv : v = scale h (m+1)) (hu : v ≤ p.u) :
    (1+x Λ m)*(1+z-v)^2*x Λ (m+1) ≤ v*p.rhs z v (x Λ m) := by
  have hv₁ : v*(h:ℝ)^2 = m+1 := by rw [hv,s.time a,Nat.cast_succ]
  have hq : (1+z-v)*(h:ℝ)^2 = (n-(m+1):ℝ) := by rw [hv,s.remaining a,Nat.cast_succ]
  have he := y_step s a hw (prev hl) ((scale_mono h (Nat.le_succ m)).trans_eq hv.symm) hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sq_pos_of_pos (s.h_pos a)))
  calc
    _ = (1+x Λ m)*(((1+z-v)*(h:ℝ)^2)^2 * x Λ (m+1)) := by ring
    _ = (m+1:ℝ)*((1+x Λ m)*y2 Λ (prev hl)) := by rw [hq,first_ratio Λ hl]; ring
    _ ≤ (m+1:ℝ)*((h:ℝ)^2*p.rhs z v (x Λ m)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [← hv₁]; ring

end OrdinaryLieb.Envelope.Profile
