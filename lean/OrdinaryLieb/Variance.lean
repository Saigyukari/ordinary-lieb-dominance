module
public import OrdinaryLieb.Moments

/-! The tilt has a linear bound on its variance, up to the slope
threshold. The estimate uses the exact subtracted binomial drift. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile
variable {p : Profile} {n h w : ℕ} {z s : ℝ}

structure Instance (p : Profile) (n h : ℕ) : Prop where
  good : Checked p
  fit : ∃ w z, Fits p n h w z

namespace Instance

theorem law (a : Instance p n h) : Law n (p.trial h n) := by
  obtain ⟨_,_,e⟩ := a.fit
  exact ⟨trial_zero ..,fun i _ => e.trial_pos a.good.valid a.good.trial i⟩

theorem height (a : Instance p n h) : p.h₀ ≤ (h:ℝ) := by
  obtain ⟨_,_,e⟩ := a.fit
  exact e.height

theorem hpos (a : Instance p n h) : 0 < (h:ℝ) := by
  linarith [a.height,a.good.valid.h₀]

theorem last (a : Instance p n h) : 0 ≤ p.ratio h n n := by
  obtain ⟨_,_,e⟩ := a.fit
  exact (e.ratio_pos a.good.valid a.good.trial n).le

theorem cap (a : Instance p n h) {x : ℝ} (hx : x ≤ n) :
    x/(h:ℝ)^2 ≤ 1+p.z₁ := by
  obtain ⟨w,z,e⟩ := a.fit
  rw [div_le_iff₀ (sq_pos_of_pos a.hpos)]
  exact hx.trans (e.size.le.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right e.stop _) (sq_nonneg _)))

theorem slope (a : Instance p n h) {x y : ℝ} (hx : x ≤ n) (hy : y ≤ n) :
    (p.r ((h:ℝ)^2) n x - p.r ((h:ℝ)^2) n y)*(x-y) ≤
    (p.slope/(h:ℝ)^2-1/n)*(x-y)^2 := by
  unfold r
  have he : (p.P (x/(h:ℝ)^2) - p.P (y/(h:ℝ)^2)) * (x-y) ≤
      p.slope/(h:ℝ)^2 * (x-y)^2 := by
    rcases le_total x y with ht | ht
    · have hh := a.good.valid.P_slope (div_le_div_of_nonneg_right ht (sq_nonneg _)) (a.cap hy)
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)]
    · have hh := a.good.valid.P_slope (div_le_div_of_nonneg_right ht (sq_nonneg _)) (a.cap hx)
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem var_step (a : Instance p n h) (q : Sample n s) :
    (1-s*(p.slope/(h:ℝ)^2))*variance n (p.trial h n) s ≤ μ n (p.trial h n) s := by
  let b := p.trial h n
  let u := μ n b s
  let V := variance n b s
  let L := p.slope/(h:ℝ)^2-1/n
  let c := p.r ((h:ℝ)^2) n u
  have hm : 0 ≤ u ∧ u ≤ n := a.law.mean_bounds q
  have he := a.law.shift q a.last (fun x => x-1-u) (by linarith [hm.2])
  have hi := a.law.av_quad q (fun i => (i:ℝ)*(i-1-u:ℝ)) 1 (-(1+u)) 0
    (fun _ => by ring)
  have hj := a.law.av_quad_le q (fun i => p.ratio h n i * (i+1-1-u:ℝ))
    L (c-2*L*u) (L*u^2-c*u) (by
      intro i hi
      have hh : (p.ratio h n i-c)*((i:ℝ)-u) ≤ L*((i:ℝ)-u)^2 :=
        a.slope (Nat.cast_le.mpr hi) hm.2
      linarith only [hh])
  have hh : V-u ≤ rad n s * (L*V) := by
    refine le_trans ?_ ((he.trans (mul_le_mul_of_nonneg_left hj q.rad)).trans ?_)
    · rw [hi]; unfold u V b; linarith only
    · unfold u V b; exact le_of_eq (by ring)
  rw [rad,div_mul_eq_mul_div,le_div_iff₀ q.left] at hh
  change (1-s*(p.slope/(h:ℝ)^2))*V ≤ u
  unfold L at hh
  have hj' := mul_nonneg (div_nonneg q.nonneg (Nat.cast_nonneg n)) hm.1
  simp only [div_eq_mul_inv] at hh hj'
  simp only [div_eq_mul_inv]
  linarith only [hh,hj']

theorem var_bound (a : Instance p n h) (q : Sample n s) {K : ℝ}
    (hk : 0 < K) (hb : K*(s*(p.slope/(h:ℝ)^2)) ≤ K-1) :
    variance n (p.trial h n) s ≤ K*μ n (p.trial h n) s := by
  have hh := a.var_step q
  have ht : 0 < 1-s*(p.slope/(h:ℝ)^2) := by
    exact pos_of_mul_pos_right (by linarith only [hb] :
      0 < K*(1-s*(p.slope/(h:ℝ)^2))) hk.le
  apply le_of_mul_le_mul_left _ ht
  have hm := (a.law.mean_bounds q).1
  linarith only [hh,mul_le_mul_of_nonneg_right hb hm]

end Instance
end OrdinaryLieb.Tilt
