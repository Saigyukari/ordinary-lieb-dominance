module
public import OrdinaryLieb.Variance

/-! Either branch of the minimum provides a quadratic majorant for the
mean. On a linear branch we can dispense with the variance condition. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile
variable {p : Profile} {n h : ℕ} {s a b H K t : ℝ}

structure Majorant (p : Profile) (a b : ℝ) : Prop where
  left : 0 < a
  right : 0 ≤ b
  bound : ∀ x : ℝ, 0 ≤ x → p.P x ≤ a*x+b*x^2

theorem first (q : Valid p) : Majorant p p.a p.b :=
  ⟨q.a,q.b_nonneg,fun _ => p.P_first⟩

theorem second (q : Valid p) : Majorant p p.A p.B :=
  ⟨q.a.trans_le q.A_ge,q.B,fun _ => p.P_second⟩

def correction (a b H K x : ℝ) := x/H * (a+b*((K+x)/H))

theorem Instance.mean_step (d : Instance p n h) (q : Sample n s) (u : Majorant p a b) :
    μ n (p.trial h n) s ≤ s*(1+a*(μ n (p.trial h n) s/(h:ℝ)^2) +
    b*((variance n (p.trial h n) s + μ n (p.trial h n) s ^ 2)/((h:ℝ)^2)^2)) := by
  have he := d.law.shift q d.last (fun _ => 1) (by norm_num)
  simp only [mul_one] at he
  have hi := d.law.av_quad_le q (p.ratio h n)
      (b/((h:ℝ)^2)^2) (a/(h:ℝ)^2-1/n) 1 (by
    intro i _
    rw [ratio_eq]
    have ht := u.bound _ (scale_nonneg h i)
    rw [scale] at ht ⊢
    simp only [div_eq_mul_inv,← inv_pow] at ht ⊢
    linarith only [ht])
  have hh := he.trans (mul_le_mul_of_nonneg_left hi q.rad)
  change μ n (p.trial h n) s ≤ rad n s * _ at hh
  rw [rad,div_mul_eq_mul_div,le_div_iff₀ q.left] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem Instance.mean_bound (d : Instance p n h) (q : Sample n s) (u : Majorant p a b)
    (hk : 0 < K) (hl : b = 0 ∨ K*(s*(p.slope/(h:ℝ)^2)) ≤ K-1) :
    μ n (p.trial h n) s ≤ s*(1+correction a b ((h:ℝ)^2) K (μ n (p.trial h n) s)) := by
  refine (d.mean_step q u).trans (mul_le_mul_of_nonneg_left ?_ q.nonneg)
  let x := μ n (p.trial h n) s
  have he : 1+correction a b ((h:ℝ)^2) K x =
      1+a*(x/(h:ℝ)^2)+b*((K*x+x^2)/((h:ℝ)^2)^2) := by
    unfold correction; ring
  rw [he]
  apply add_le_add le_rfl
  rcases hl with hb | hb
  · simp [hb]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (d.var_bound q hk hb) le_rfl) (sq_nonneg _)) u.right

theorem correction_scaled (u : Majorant p a b) (hH : 0 < H) (h₀ : H ≤ (h:ℝ)^2)
    (hk : 0 < K) (ht : 0 < t) (hr : t*H ≤ (h:ℝ)^2) {x : ℝ} (hx : 0 ≤ x) :
    correction a b ((h:ℝ)^2) K (t*x) ≤
      (t*H/(h:ℝ)^2)*correction a b H K x := by
  have hh : 0 < (h:ℝ)^2 := hH.trans_le h₀
  have he : t*x/(h:ℝ)^2 = (t*H/(h:ℝ)^2)*(x/H) := by field_simp
  have hy : (K+t*x)/(h:ℝ)^2 ≤ (K+x)/H := by
    rw [div_le_div_iff₀ hh hH]
    linarith only [mul_le_mul_of_nonneg_left h₀ hk.le,mul_le_mul_of_nonneg_right hr hx]
  rw [correction,correction,he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy u.right)) (by positivity)) (by positivity)

end OrdinaryLieb.Tilt
