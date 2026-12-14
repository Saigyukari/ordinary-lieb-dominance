module
public import OrdinaryLieb.Primitive

/-! A mean-value theorem comparison avoids any numerical quadrature. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Set Envelope Envelope.Profile Real
variable {p : Profile} {n h : ℕ} {a b H K N t M v L : ℝ}

theorem compare_increments {f g : ℝ → ℝ} (hl : L ≤ M)
    (hc : ContinuousOn f (Icc L M)) (hd : ContinuousOn g (Icc L M))
    (h : ∀ x ∈ Ioo L M, ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧ u ≤ v) :
    f M - f L ≤ g M - g L := by
  have hh : MonotoneOn (fun x => g x-f x) (Icc L M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc L M) (hd.sub hc) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,_,hu,hv,_⟩ := h x hx
      exact (hv.sub hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨u,v,hu,hv,he⟩ := h x hx
      have ht : HasDerivAt (fun x => g x-f x) (v-u) x := hv.sub hu
      rw [ht.deriv]
      exact sub_nonneg.mpr he
  have := hh (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  linarith only [this]

namespace Piece

theorem fraction (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hv : v ∈ Icc 0 M) (hv0 : 0 < v) :
    let c := curve a b H K N
    (μ n (p.trial h n) (t*c.X v)/(t*c.X v)-1)/(1-t*c.X v/n) ≤
      t*c.g v/(1-c.X v/N) := by
  have hh := u.sample d hv
  have hc := u.good d.area
  have hi := hc.x_nonneg hv.1
  dsimp only
  refine div_le_div₀ (mul_nonneg d.pos.le (hc.g_pos hv.1)) (u.mean_excess d hv hv0) (hc.remain hv) ?_
  rw [sub_le_sub_iff_left,div_le_div_iff₀ hh.size (show 0 < N from hc.N)]
  linarith only [mul_le_mul_of_nonneg_right d.size hi]

theorem increment (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hl : L ∈ Icc 0 M) (ha : 0 < (curve a b H K N).average L M) :
    let c := curve a b H K N
    F n (p.trial h n) (t*c.X M) - F n (p.trial h n) (t*c.X L) ≤
    t^2 * (c.base M-c.base L+(M-L)*log (c.average L M)) := by
  let c := curve a b H K N
  let l := c.average L M
  have hc : c.Good M := u.good d.area
  have hn : Icc L M ⊆ Icc 0 M := Icc_subset_Icc_left hl.1
  let f := fun v => F n (p.trial h n) (t*c.X v)
  let g := fun v => t^2*c.primitive l v
  have hi : f M-f L ≤ g M-g L := by
    apply compare_increments hl.2
    · intro v hv
      exact ((d.law.F_cont (u.sample d (hn hv))).comp (f := fun x => t*c.X x)
        (continuousAt_const.mul (hc.x_deriv (hn hv).1).continuousAt)).continuousWithinAt
    · intro v hv
      exact ((hc.primitive_deriv (hn hv) l).const_mul (t^2)).continuousAt.continuousWithinAt
    · intro v hv
      have hv0 := hl.1.trans_lt hv.1
      have hm : v ∈ Icc 0 M := ⟨hv0.le,hv.2.le⟩
      have hf := (d.law.F_deriv (u.sample d hm) (mul_pos d.pos (hc.x_pos hv0))).comp v
        ((hc.x_deriv hv0.le).const_mul t)
      have hg := (hc.primitive_deriv hm l).const_mul (t^2)
      refine ⟨_,_,hf,hg,?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.tangent_le hm ha) (sq_nonneg t))
      refine le_trans (mul_le_mul_of_nonneg_right (u.fraction d hm hv0)
        (mul_pos d.pos (hc.x'_pos hm)).le) ?_
      unfold Curve.integrand
      change t*c.g v / (1-c.X v/c.N) * (t*c.X' v) ≤ _
      exact le_of_eq (by ring)
  refine hi.trans_eq ?_
  dsimp only [g,Curve.primitive,l,c]
  rw [← mul_sub,← Curve.tangent_diff]
  ring

end Piece
end OrdinaryLieb.Tilt
