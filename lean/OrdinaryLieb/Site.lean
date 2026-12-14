module
public import OrdinaryLieb.PairPrice

/-! Pointwise and two-label consequences of the scalar trial. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Radial

def offset (z : ℝ) : ℝ := if z ≤ 16/9 then 1/4 else 0
def trial (z : ℝ) : ℝ := if z ≤ 16/9 then 1/4+z else z-3/8
def coef (z t : ℝ) := 1/(1+trial z)/t
def price (z t : ℝ) := if z ≤ 16/9 then inside (coef z t) else outside (coef z t)
def bonus (z w : ℝ) : ℝ := if z ≤ 16/9 ∧ w ≤ 16/9 then 0.0065 else 0

structure Valid (y z x : ℝ) : Prop where
  nz : 0 ≤ z
  ny : 0 ≤ y
  px : 0 < x
  le : y ≤ x
  gap : D 0 x ≤ 1/(1+z)*D 0 (y/(1+z))

variable {z t w s y x : ℝ}

theorem Valid.reward_bound (h : Valid y z x) (k : ℕ) :
    (x+(k+1))*reward (1/(1+z)) (y/(1+z)) x ≤
      x*gain (1/(1+z)) (y/(1+z)) x k + (k+1)*gain (1/(1+z)) (y/(1+z)) x (k+1) := by
  have := h.nz
  have := h.ny
  apply reward_le (by positivity) (div_le_self zero_le_one (by linarith [h.nz]))
    (by positivity) _ h.px h.gap
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right h.le (by positivity)

theorem valid (hz : 0 ≤ z) : Valid (offset z) z (trial z) := by
  unfold offset trial
  split
  · exact ⟨hz,by norm_num, by linarith, by linarith,inside_gap hz (by assumption)⟩
  · exact ⟨hz,le_rfl, by linarith, by linarith,outside_gap (by linarith)⟩

namespace Scaled
variable (h : Scaled z t)
include h

theorem eq_one (hz : z ≤ 16/9) : t = 1 := by
  rcases h.le.eq_or_lt with he|he
  · exact he
  linarith [h.active he,mul_le_of_le_one_left h.nonneg h.le]

theorem selected (hz : z ≤ 16/9) : 0.33 ≤ coef z t ∧ coef z t ≤ 0.8 := by
  rw [coef,trial,ite_eq_left hz,h.eq_one hz,div_one]
  have := h.nonneg
  constructor <;> field_simp <;> linarith

theorem bounds : 0.2285 ≤ coef z t ∧ coef z t ≤ 0.8 := by
  by_cases hz : z ≤ 16/9
  · exact ⟨le_trans (by norm_num) (h.selected hz).1,(h.selected hz).2⟩
  have hh : 16/9 ≤ z := le_of_not_ge hz
  rw [coef,trial,ite_eq_right hz]
  refine ⟨outer_floor h hh,?_⟩
  have hx : 0 < z-3/8 := by linarith
  rw [div_le_iff₀ h.pos,div_le_iff₀ (by positivity)]
  rcases h.le.eq_or_lt with he|he
  · rw [he];linarith
  · linarith [h.active he,h.pos]

theorem price_nonneg : 0 ≤ price z t := by
  unfold price
  split
  · have hg : 0 ≤ 4/5-coef z t := by linarith [h.bounds.2]
    unfold inside
    positivity
  · exact le_trans (by norm_num : (0:ℝ) ≤ 0.039) (le_max_left _ _)

theorem adjusted_price : t*(26/5-t)*price z t ≤ adjusted (offset z) z (trial z) t := by
  unfold offset price coef trial
  split
  · rename_i hz
    rw [h.eq_one hz,one_mul,div_one,show (26/5:ℝ)-1 = 4.2 by norm_num]
    exact inside_price h.nonneg hz
  · exact outside_price h (by linarith)

theorem pair (g : Scaled w s) :
    0.055 ≤ (price z t+price w s)/2+J (coef z t) (coef w s)+bonus z w := by
  have h1 := h.bounds
  have g1 := g.bounds
  have hc : 0 ≤ coef z t := by linarith [h1.1]
  have gc : 0 ≤ coef w s := by linarith [g1.1]
  by_cases hz : z ≤ 16/9 <;> by_cases hw : w ≤ 16/9
  · simp only [price,bonus,hz,hw,ite_true,and_self]
    have hl := (pay_iff hc gc).mp
      (two_inside (h.selected hz).1 h1.2 (g.selected hw).1 g1.2)
    linarith
  · simp only [price,bonus,hz,hw,ite_true,ite_false,and_false,add_zero]
    apply (pay_iff hc gc).mp
    rw [pay_comm]
    apply with_outside g1.1 g1.2 h1.1 h1.2
    · simpa [price,hz] using h.price_nonneg
    · exact mixed_one (h.selected hz).1 h1.2
    · exact mixed_two (h.selected hz).1 h1.2
  · simp only [price,bonus,hz,hw,ite_true,ite_false,false_and,add_zero]
    apply (pay_iff hc gc).mp
    apply with_outside h1.1 h1.2 g1.1 g1.2
    · simpa [price,hw] using g.price_nonneg
    · exact mixed_one (g.selected hw).1 g1.2
    · exact mixed_two (g.selected hw).1 g1.2
  · simp only [price,bonus,hz,hw,ite_false,false_and,add_zero]
    exact (pay_iff hc gc).mp (two_outside h1.1 h1.2 g1.1 g1.2)

end Scaled
end OrdinaryLieb.Radial
