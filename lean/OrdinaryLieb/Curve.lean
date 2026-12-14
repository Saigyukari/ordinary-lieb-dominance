module
public import OrdinaryLieb.QuadraticMean

/-! Parametrizing the mean comparison by its upper value v replaces a
square-root branch choice by an intermediate value argument. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Set

structure Curve where
  α : ℝ
  β : ℝ
  N : ℝ

namespace Curve

def g (c : Curve) (v : ℝ) := c.α*v+c.β*v^2
def X (c : Curve) (v : ℝ) := v/(1+c.g v)
def X' (c : Curve) (v : ℝ) := (1-c.β*v^2)/(1+c.g v)^2
def r (c : Curve) (v : ℝ) := 1+c.g v-v/c.N

structure Good (c : Curve) (M : ℝ) : Prop where
  α : 0 ≤ c.α
  β : 0 ≤ c.β
  endpt : 0 ≤ M
  branch : c.β*M^2 < 1
  top : c.X M < c.N

variable {c : Curve} {M u v : ℝ}

@[simp] theorem g_zero (c : Curve) : c.g 0 = 0 := by simp [g]
@[simp] theorem X_zero (c : Curve) : c.X 0 = 0 := by simp [X]
@[simp] theorem r_zero (c : Curve) : c.r 0 = 1 := by simp [r]

theorem Good.g_pos (d : c.Good M) (hv : 0 ≤ v) : 0 ≤ c.g v :=
  add_nonneg (mul_nonneg d.α hv) (mul_nonneg d.β (sq_nonneg _))

theorem Good.den (d : c.Good M) (hv : 0 ≤ v) : 0 < 1+c.g v := by linarith [d.g_pos hv]

theorem Good.x_pos (d : c.Good M) (hv : 0 < v) : 0 < c.X v :=
  div_pos hv (d.den hv.le)

theorem Good.x_nonneg (d : c.Good M) (hv : 0 ≤ v) : 0 ≤ c.X v :=
  div_nonneg hv (d.den hv).le

theorem Good.N (d : c.Good M) : 0 < c.N := (d.x_nonneg d.endpt).trans_lt d.top

theorem Good.before (d : c.Good M) (hv : v ∈ Icc 0 M) : c.β*v^2 < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 2) d.β) d.branch

theorem Good.x_mono (d : c.Good M) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ M) :
    c.X u ≤ c.X v := by
  rw [X,X,div_le_div_iff₀ (d.den hu) (d.den (hu.trans huv))]
  have h : c.β*(u*v) < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv (hu.trans huv)) d.β)
    (by rw [← sq]; exact d.before ⟨hu.trans huv,hv⟩)
  unfold g
  linarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h.le)]

theorem Good.x_lt (d : c.Good M) (hv : v ∈ Icc 0 M) : c.X v < c.N :=
  (d.x_mono hv.1 hv.2 le_rfl).trans_lt d.top

theorem Good.remain (d : c.Good M) (hv : v ∈ Icc 0 M) : 0 < 1-c.X v/c.N :=
  sub_pos.mpr ((div_lt_one d.N).mpr (d.x_lt hv))

theorem Good.r_pos (d : c.Good M) (hv : v ∈ Icc 0 M) : 0 < c.r v := by
  rw [r,sub_pos,div_lt_iff₀ d.N,mul_comm]
  exact (div_lt_iff₀ (d.den hv.1)).mp (d.x_lt hv)

theorem Good.x'_pos (d : c.Good M) (hv : v ∈ Icc 0 M) : 0 < c.X' v :=
  div_pos (sub_pos.mpr (d.before hv)) (sq_pos_of_pos (d.den hv.1))

theorem g_deriv (c : Curve) (v : ℝ) : HasDerivAt c.g (c.α+2*c.β*v) v := by
  have he := ((hasDerivAt_id' v).const_mul c.α).add
    (((hasDerivAt_id' v).fun_pow 2).const_mul c.β)
  convert he using 1
  · rfl
  norm_num
  ring

theorem Good.x_deriv (d : c.Good M) (hv : 0 ≤ v) : HasDerivAt c.X (c.X' v) v := by
  have he := (hasDerivAt_id' v).div ((c.g_deriv v).const_add 1) (d.den hv).ne'
  convert he using 1
  · rfl
  unfold X' g
  ring

theorem Good.g_mono (d : c.Good M) (hu : 0 ≤ u) (huv : u ≤ v) :
    c.g u ≤ c.g v := add_le_add (mul_le_mul_of_nonneg_left huv d.α)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv 2) d.β)

theorem Good.cross (d : c.Good M) {w : ℝ → ℝ}
    (hw : ∀ x ∈ Icc 0 M, w x ≤ c.X x*(1+c.g (w x))) (hx : u ∈ Icc 0 M)
    (h : u < w u) : 1 ≤ c.β*u*w u := by
  have he := hw u hx
  rw [X,div_mul_eq_mul_div,le_div_iff₀ (d.den hx.1)] at he
  unfold g at he
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [he]

theorem Good.barrier (d : c.Good M) {w : ℝ → ℝ} (h0 : w 0 = 0)
    (hc : ContinuousOn w (Icc 0 M))
    (hw : ∀ x ∈ Icc 0 M, w x ≤ c.X x*(1+c.g (w x))) (hv : v ∈ Icc 0 M) :
    w v ≤ v := by
  by_contra! ht
  obtain ⟨y,hy,hy1⟩ := exists_between (d.before hv)
  have hu : ContinuousOn (fun x => c.β*v*w x) (Icc 0 v) :=
    continuousOn_const.mul (hc.mono (Icc_subset_Icc_right hv.2))
  have hnn := mul_nonneg d.β hv.1
  obtain ⟨u,hx,he⟩ := intermediate_value_Icc hv.1 hu
    (show y ∈ Icc (c.β*v*w 0) (c.β*v*w v) from
      ⟨by rw [h0,mul_zero]; exact (mul_nonneg d.β (sq_nonneg v)).trans hy.le,
        hy1.le.trans (d.cross hw hv ht)⟩)
  change c.β*v*w u = y at he
  have hl : v < w u := by
    apply lt_of_mul_lt_mul_left _ hnn
    rw [he,mul_assoc,← sq]
    exact hy
  have hl' : 1 ≤ c.β*u*w u := d.cross hw ⟨hx.1,hx.2.trans hv.2⟩ (hx.2.trans_lt hl)
  exact hy1.not_ge (hl'.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx.2 d.β) (hv.1.trans hl.le)).trans_eq he))

end Curve
end OrdinaryLieb.Tilt
