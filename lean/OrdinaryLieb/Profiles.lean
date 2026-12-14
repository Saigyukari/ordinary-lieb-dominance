module
public import OrdinaryLieb.MomentChord

/-! Variables in the comparison of products. All dimensional quantities
scale by h². The profile itself is independent of the matrix order. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope
open Young

structure Profile where
  h₀ : ℝ
  z₀ : ℝ
  z₁ : ℝ
  t : ℝ
  C : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  B : ℝ
  f : ℝ
  α : ℝ
  e₀ : ℝ
  s₀ : ℝ

namespace Profile

def D (p : Profile) := p.a+p.b*p.u
def A (p : Profile) := p.D-p.B*p.u
def k (p : Profile) := max (p.t+p.t^2/4) (2*p.t+p.t^2/8-1)
def L (p : Profile) (z : ℝ) := z*(2+p.t-z/p.t)
def U (p : Profile) (z v : ℝ) := (p.L z+v*(1-v))/(1+z-v)
def d (p : Profile) (v : ℝ) := min (p.a+p.b*v) (p.A+p.B*v)
def P (p : Profile) (v : ℝ) := v*p.d v
def rho (p : Profile) (q : ℝ) := p.C^2/4*max 0 (p.C^2/4-2*q)
def beta (p : Profile) (q : ℝ) := p.f*max 0 (p.C^2-2*q)
def r (p : Profile) (H n m : ℝ) := 1-m/n+p.P (m/H)
def γ (p : Profile) := 1-2/p.h₀^2
def L₀ (p : Profile) := max (1/4+p.s₀^2) (p.α+(1-p.α)*p.s₀)

structure Valid (p : Profile) : Prop where
  h₀ : 13 ≤ p.h₀
  z₀ : 0 ≤ p.z₀
  z₁ : p.z₁ ≤ p.t
  t : 0 < p.t
  t_cap : p.t ≤ 1.703
  C : 0 < p.C
  a : 0 < p.a
  B : 0 ≤ p.B
  b : p.B ≤ p.b
  b_cap : p.b ≤ 17.4
  u : 0 < p.u
  u_cap : p.u ≤ 0.25
  f : 0 ≤ p.f
  e₀ : 0 ≤ p.e₀
  e_min : p.e₀*p.C^2 ≤ 2*(1+p.z₀-p.u)
  choice : p.f = 4/3 ∨ Sharp p.f p.α p.e₀ p.s₀ p.L₀

structure Fits (p : Profile) (n h w : ℕ) (z : ℝ) : Prop where
  height : p.h₀ ≤ h
  width : (w:ℝ) - h ≤ h*p.t
  right : (w:ℝ) - 1 ≤ p.C*h
  left : (h:ℝ) - 1 ≤ p.α*(p.C*h)
  start : p.z₀ ≤ z
  stop : z ≤ p.z₁
  size : (n:ℝ) = (1+z)*(h:ℝ)^2

variable {p : Profile} {n h w : ℕ} {z v : ℝ}

theorem Valid.b_nonneg (a : Valid p) : 0 ≤ p.b := a.B.trans a.b

theorem Valid.A_ge (a : Valid p) : p.a ≤ p.A := by
  unfold A D
  linarith [mul_le_mul_of_nonneg_right a.b a.u.le]

theorem Valid.d_early (a : Valid p) (hv : v ≤ p.u) : p.d v = p.a+p.b*v := by
  unfold d A D
  exact min_eq_left (by linarith [mul_nonneg (sub_nonneg.mpr a.b) (sub_nonneg.mpr hv)])

theorem Valid.d_late (a : Valid p) (hv : p.u ≤ v) : p.d v = p.A+p.B*v := by
  unfold d A D
  exact min_eq_right (by linarith [mul_nonneg (sub_nonneg.mpr a.b) (sub_nonneg.mpr hv)])

theorem Valid.d_mono (a : Valid p) : Monotone p.d := by
  intro v v' hv
  exact min_le_min (add_le_add_right (mul_le_mul_of_nonneg_left hv a.b_nonneg) _)
    (add_le_add_right (mul_le_mul_of_nonneg_left hv a.B) _)

theorem Valid.d_pos (a : Valid p) (hv : 0 ≤ v) : 0 < p.d v := by
  refine lt_of_lt_of_le ?_ (a.d_mono hv)
  rw [a.d_early a.u.le,mul_zero,add_zero]
  exact a.a

theorem k_ge (p : Profile) : p.t ≤ p.k :=
  le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)

theorem Fits.z_bounds (s : Fits p n h w z) (a : Valid p) : 0 ≤ z ∧ z ≤ p.t :=
  ⟨a.z₀.trans s.start,s.stop.trans a.z₁⟩

theorem Fits.wide (s : Fits p n h w z) (a : Valid p) : 4*w ≤ 11*h := by
  have ht := mul_le_mul_of_nonneg_left a.t_cap (Nat.cast_nonneg h (α := ℝ))
  exact_mod_cast (show (4:ℝ)*w ≤ 11*h by linarith [s.width,Nat.cast_nonneg h (α:=ℝ)])

theorem Fits.area (s : Fits p n h w z) (a : Valid p) : 169 ≤ (h:ℝ)^2 := by
  nlinarith [s.height,a.h₀]

theorem Fits.h_pos (s : Fits p n h w z) (a : Valid p) : 0 < (h:ℝ) := by
  linarith [a.h₀,s.height]

theorem Fits.n_pos (s : Fits p n h w z) (a : Valid p) : 0 < (n:ℝ) := by
  have := (s.z_bounds a).1
  have := s.h_pos a
  rw [s.size]; positivity

theorem Fits.n_bounds (s : Fits p n h w z) (a : Valid p) :
    (h:ℝ)^2 ≤ n ∧ (n:ℝ) ≤ 2.703*(h:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := s.z_bounds a
  rw [s.size]
  exact ⟨le_mul_of_one_le_left (sq_nonneg _) (by linarith),
    mul_le_mul_of_nonneg_right (by linarith [a.t_cap]) (sq_nonneg _)⟩

theorem Valid.L_lower (a : Valid p) (hz : 0 ≤ z) (ht : z ≤ p.t) :
    z*(1+z) ≤ p.L z := by
  apply mul_le_mul_of_nonneg_left _ hz
  have := a.t
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht a.t.le]

theorem Fits.content {Λ : n.Partition} (s : Fits p n h w z) (a : Valid p)
    (hw : Window Λ h w) : 2*(contentSum Λ:ℝ) ≤ (h:ℝ)^3*p.L z := by
  refine (hw.upper_content s.width).trans_eq ?_
  have := s.h_pos a
  have := a.t
  rw [s.size,L]
  field_simp
  ring

end Profile
end OrdinaryLieb.Envelope
