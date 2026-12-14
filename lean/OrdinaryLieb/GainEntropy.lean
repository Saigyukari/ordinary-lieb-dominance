module
public import OrdinaryLieb.TollEntropy

/-! The discrete offsets improve the profile correction. Its continuous comparison uses left sums. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {b q l d i j : ℕ} {x y z v u s t r : ℝ}

open Real
open Energy (ent)

def gainRate (x r z : ℝ) := arc 1.37 z (1+x-z) (2-x-r-z)

theorem cross_offset (hv : 0.63 ≤ v) (hv' : v ≤ 2) (hz : 0 ≤ z) (hz' : z ≤ 0.37)
    (ht : 0 ≤ t) (ht' : t ≤ 0.02) :
    cross v 1.37 z ≤ cross (v-t) (1.37-t) z := by
  rw [cross,cross,add_le_add_iff_left]
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have hh : 0 ≤ (1.37-v)*(v+1.37+z)+2*1.37*(v-t) := by
    nlinarith only [mul_nonneg (show 0 ≤ 2.74-v by linarith) (show 0 ≤ v by linarith),
      mul_nonneg (sub_nonneg.mpr hv') hz,hv,hz',ht']
  linarith only [mul_nonneg (mul_nonneg ht hz) hh]

theorem Fractions.gain_lower (a : Fractions b q l x r) (hi : i ∈ overlap b q l)
    (hz : 0 ≤ z) (hz' : z ≤ 0.37) :
    cross (1-z+i/b) 1.37 z ≤ gain b (wideRef b) i (b*z) := by
  have hp := a.pos
  have hb := a.size
  have ht : 0 ≤ (i:ℝ)/b := by positivity
  have hl : (i:ℝ)/b < 1 := (div_lt_one hp).mpr (by exact_mod_cast (in_range hi).trans_le a.upper)
  have he : 0 < edge b i-b*z := by
    unfold edge
    linarith [mul_le_mul_of_nonneg_left hz' hp.le,Nat.cast_nonneg (α:=ℝ) i]
  rw [gain_cross he (ref_nonneg a.big) (by positivity)]
  have hu : (b:ℝ)⁻¹ ≤ 0.02 := by rw [← one_div,div_le_iff₀ hp];linarith
  refine (cross_offset (v:=1-z+i/b) (by linarith) (by linarith) hz hz' (by positivity) hu).trans ?_
  rw [← cross_scale hp (1-z+i/b-_)]
  have h₁ : (b:ℝ)*(1-z+i/b-(b:ℝ)⁻¹)=edge b i-b*z := by
    rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_add,mul_div_cancel₀ _ hp.ne',edge];ring
  have h₂ : (b:ℝ)*(1.37-(b:ℝ)⁻¹) = b+wideRef b+1 := by
    rw [mul_sub,mul_inv_cancel₀ hp.ne',wideRef];ring
  rw [h₁,h₂]

theorem Fractions.boost_lower (a : Fractions b q l x r) (hz : 0 ≤ z) (hz' : z ≤ 0.37) :
    b * gainRate x r z ≤ log (boost b q l (wideRef b) (b*z)) := by
  have he := log_ascending (f:=fun i => gain b (wideRef b) i (b*z)) a.pos a.order.2.2.le
    (show 0 < 1-z by linarith) (show 0 ≤ (1.37:ℝ) by norm_num) hz
    (fun i hi => a.gain_lower hi hz hz')
  rw [a.meq,a.deq,show 1-z+x=1+x-z by ring,show 1-z+(1-x-r)=2-x-r-z by ring] at he
  exact he

end OrdinaryLieb.Spectral
