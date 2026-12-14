module
public import OrdinaryLieb.TopEntropy

/-! Both entropy corrections are the logarithm of the same cross ratio. It is symmetric in its two increments. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def cross (v s u : ℝ) := 1+s*u/(v*(v+s+u))

theorem cross_sym (v s u : ℝ) : cross v s u = cross v u s := by
  rw [cross,cross,add_right_comm v,mul_comm s]

theorem cross_eq (hv : 0 < v) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    cross v s u = bump v u / bump (v+s) u := by
  rw [bump_eq hv,bump_eq (by positivity),cross]
  field_simp;ring

theorem cross_pos (hv : 0 < v) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 < cross v s u := by unfold cross;positivity

theorem cross_anti (hv : 0 < v) (he : v ≤ y) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    cross y s u ≤ cross v s u := by
  refine add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) _
  exact mul_le_mul he (by linarith) (by positivity) (by linarith)

theorem cross_le (hv : 0 < v) (hs : 0 ≤ s) (hu : 0 ≤ u) (he : s ≤ y) (hf : u ≤ z) :
    cross v s u ≤ cross v y z := by
  have hm {s y u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (he : s ≤ y) :
      cross v s u ≤ cross v y u := by
    rw [cross_eq hv hs hu,cross_eq hv (hs.trans he) hu]
    exact div_le_div_of_nonneg_left (bump_pos hv hu).le (bump_pos (by linarith) hu)
      (bump_le (by positivity) (by linarith) hu)
  refine (hm hs hu he).trans ?_
  rw [cross_sym v y u,cross_sym v y z]
  exact hm hu (hs.trans he) hf

theorem cross_scale (hx : 0 < x) (v s u : ℝ) : cross (x*v) (x*s) (x*u) = cross v s u := by
  rw [cross,cross,← mul_add,← mul_add,mul_mul_mul_comm x s x u,mul_mul_mul_comm x v x _,
    mul_div_mul_left _ _ (by positivity)]

theorem factor_cross (hi : i < q) (hx : 0 ≤ x) (s : ℕ) :
    factor q (q+s) i x = cross (payBase q i) s x := by
  rw [factor_bump hi hx, cross_sym,cross_eq (payBase_pos hi) hx (by positivity)]

theorem gain_cross (hv : 0 < edge b i-y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gain b x i y = cross (edge b i-y) (b+x+1) y := by
  rw [gain,cross_sym,cross_eq hv hy (by positivity),sub_add_cancel]

end OrdinaryLieb.Spectral
