module
public import OrdinaryLieb.Curve

/-! The same reference curve works at many orders. We keep the scale
factor t twice, once from the mean excess and once from the derivative. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Set Envelope Envelope.Profile
variable {p : Profile} {n h : ℕ} {a b H K N t M v : ℝ}

def curve (a b H K N : ℝ) : Curve := ⟨(a+b*K/H)/H,b/H^2,N⟩

structure Scale (p : Profile) (n h : ℕ) (H N t : ℝ) : Prop extends Instance p n h where
  area : 0 < H
  low : H ≤ (h:ℝ)^2
  pos : 0 < t
  scaled : t*H ≤ (h:ℝ)^2
  size : t*N ≤ n

structure Piece (p : Profile) (a b H K N M : ℝ) : Prop where
  major : Majorant p a b
  Kpos : 0 < K
  endpt : 0 ≤ M
  branch : b/H^2*M^2 < 1
  top : (curve a b H K N).X M < N
  limit : b = 0 ∨ K*((curve a b H K N).X M*(p.slope/H)) ≤ K-1

theorem curve_g (a b H K N v : ℝ) :
    (curve a b H K N).g v = correction a b H K v := by
  unfold curve Curve.g correction
  dsimp
  ring

namespace Piece

theorem good (u : Piece p a b H K N M) (hH : 0 < H) : (curve a b H K N).Good M := by
  have := u.Kpos
  have := u.major.left
  have := u.major.right
  refine ⟨?_,?_,u.endpt,u.branch,u.top⟩ <;> dsimp [curve] <;> positivity

theorem sample (u : Piece p a b H K N M) (d : Scale p n h H N t) (hv : v ∈ Icc 0 M) :
    Sample n (t*(curve a b H K N).X v) :=
  ⟨mul_nonneg d.pos.le ((u.good d.area).x_nonneg hv.1),
    (mul_lt_mul_of_pos_left ((u.good d.area).x_lt hv) d.pos).trans_le d.size⟩

theorem limit_scaled (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hv : v ∈ Icc 0 M) :
    b = 0 ∨ K*(t*(curve a b H K N).X v*(p.slope/(h:ℝ)^2)) ≤ K-1 := by
  rcases u.limit with hb|hb
  · exact Or.inl hb
  right
  have c := u.good d.area
  have hp := d.good.valid
  have hl : 0 ≤ p.slope := le_trans (b := p.a+2*p.b*p.u)
    (add_nonneg hp.a.le (mul_nonneg (mul_nonneg (by norm_num) hp.b_nonneg) hp.u.le))
    (le_max_left ..)
  have hh : t*(p.slope/(h:ℝ)^2) ≤ p.slope/H := by
    rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos d.hpos) d.area]
    linarith only [mul_le_mul_of_nonneg_left d.scaled hl]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ u.Kpos.le) hb
  rw [mul_comm t,mul_assoc]
  exact mul_le_mul (c.x_mono hv.1 hv.2 le_rfl) hh (mul_nonneg d.pos.le
    (div_nonneg hl (sq_nonneg _))) (c.x_nonneg u.endpt)

def w (p : Profile) (n h : ℕ) (t : ℝ) (c : Curve) (x : ℝ) :=
  μ n (p.trial h n) (t*c.X x)/t

theorem w_pos (u : Piece p a b H K N M) (d : Scale p n h H N t) (hv : v ∈ Icc 0 M) :
    0 ≤ w p n h t (curve a b H K N) v :=
  div_nonneg (d.law.mean_bounds (u.sample d hv)).1 d.pos.le

theorem w_step (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hv : v ∈ Icc 0 M) :
    let c := curve a b H K N
    w p n h t c v ≤ c.X v * (1+(t*H/(h:ℝ)^2)*c.g (w p n h t c v)) := by
  let c := curve a b H K N
  have he := d.mean_bound (u.sample d hv) u.major u.Kpos (u.limit_scaled d hv)
  have hi := correction_scaled u.major d.area d.low u.Kpos d.pos d.scaled (u.w_pos d hv)
  rw [show t*w p n h t c v = μ n (p.trial h n) (t*c.X v) from
    mul_div_cancel₀ _ d.pos.ne'] at hi
  dsimp only
  rw [curve_g]
  unfold w
  rw [div_le_iff₀ d.pos,mul_comm _ t,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (u.sample d hv).nonneg)

theorem w_bound (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hv : v ∈ Icc 0 M) : w p n h t (curve a b H K N) v ≤ v := by
  have c := u.good d.area
  apply c.barrier _ _ _ hv
  · simp [w,μ_zero]
  · intro x hx
    have he := (d.law.mean_cont (u.sample d hx)).comp (f := fun v => t*(curve a b H K N).X v)
      (continuousAt_const.mul (c.x_deriv hx.1).continuousAt)
    exact (he.div_const t).continuousWithinAt
  · intro x hx
    refine le_trans (u.w_step d hx) (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (c.x_nonneg hx.1))
    exact mul_le_of_le_one_left (c.g_pos (u.w_pos d hx)) ((div_le_one (sq_pos_of_pos d.hpos)).mpr d.scaled)

theorem mean_excess (u : Piece p a b H K N M) (d : Scale p n h H N t)
    (hv : v ∈ Icc 0 M) (hv0 : 0 < v) :
    let c := curve a b H K N
    μ n (p.trial h n) (t*c.X v)/(t*c.X v)-1 ≤ t*c.g v := by
  have c := u.good d.area
  have hy := c.x_pos hv0
  have hh : t*H/(h:ℝ)^2 ≤ t := by
    rw [div_le_iff₀ (sq_pos_of_pos d.hpos)]
    exact mul_le_mul_of_nonneg_left d.low d.pos.le
  have hi := (u.w_step d hv).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul hh (c.g_mono (u.w_pos d hv) (u.w_bound d hv))
      (c.g_pos (u.w_pos d hv)) d.pos.le)) hy.le)
  unfold w at hi
  rw [div_le_iff₀ d.pos] at hi
  dsimp only
  rw [sub_le_iff_le_add,div_le_iff₀ (mul_pos d.pos hy)]
  exact hi.trans_eq (by ring)

end Piece
end OrdinaryLieb.Tilt
