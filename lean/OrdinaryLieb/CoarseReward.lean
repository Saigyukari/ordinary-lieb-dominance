module
public import OrdinaryLieb.FixedDistance

/-! A common lower bound for the refund. The even top loses only the factor above two. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def vFloor (b d : ℕ) : ℝ := if d=0 then 2 else 2*(2*b-1)/(b+1:ℝ)
def coarse (b d j : ℕ) (x t : ℝ) :=
  t * unitWt b d j x / fee b d j x * vFloor b d

theorem vFloor_pos (hb : 2 ≤ b) (d : ℕ) : 0 < vFloor b d := by
  unfold vFloor
  split
  · norm_num
  exact div_pos (by linarith [nat2 hb]) (by positivity)

theorem vFloor_le (hb : 2 ≤ b) (hn : b ≤ n) (d : ℕ) :
    vFloor b d ≤ vFloor n d := by
  simp only [vFloor]
  split
  · exact le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (b:ℝ) ≤ n by exact_mod_cast hn]

theorem vFloor_bound (hb : 2 ≤ b) (hd : d ≤ 1) : vFloor b d ≤ V b (b-d) := by
  interval_cases d
  · simp only [vFloor,↓reduceIte,Nat.sub_zero,twoV hb]
    rw [le_div_iff₀ (by linarith [nat2 hb])]
    linarith
  simpa [vFloor] using (oddV hb).symm.le

theorem coarse_le (hb : 2 ≤ b) (hd : d ≤ 1) (hj : j ≤ b) (hn : b ≤ n)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hh : x+d ≤ j) :
    coarse b d j x t ≤ coarse n d j x t := by
  have hw := mul_nonneg ht (unitWt_pos hx n d j).le
  refine mul_le_mul ?_ (vFloor_le hb hn d) (vFloor_pos hb d).le
    (div_nonneg (mul_nonneg ht (unitWt_pos hx ..).le) (fee_pos (hj.trans hn) hx _).le)
  exact div_le_div₀ hw (mul_le_mul_of_nonneg_left (unitWt_le hb hd hj hn hx hh) ht)
    (fee_pos (hj.trans hn) hx d) (fee_le hj hn hx d)

theorem Bounds.coarse (a : Bounds b x μ) (hd : d ≤ 1) (hj : j ≤ b) (ht : 0 ≤ t) :
    Spectral.coarse b d j x t ≤ rate b x t μ (b-d) (b-j) * V b (b-d) := by
  refine mul_le_mul ?_ (vFloor_bound a.size hd) (vFloor_pos a.size d).le
    (rate_nonneg a.nonneg ht (Nat.sub_le ..) _ _)
  rw [rate,unitWt,← mul_div_assoc,← div_mul_eq_div_div]
  refine div_le_div_of_nonneg_left (mul_nonneg ht (weight_pos (Nat.sub_le ..) a.nonneg).le)
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le ..))) (cost_pos ..)) ?_
  exact mul_le_mul_of_nonneg_left (a.fee_bound hj _) (by positivity)

def distances (b : ℕ) (M : Finset ℕ) := M.image fun j => b-j

theorem distance_marks (hm : ∀ j ∈ S, d ≤ j ∧ j < b) :
    ∀ l ∈ distances b S, 0 < l ∧ l ≤ b-d := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  have := hm j hj
  omega

theorem Bounds.coarse_sum (a : Bounds b x μ) (hd : d ≤ 1) (hm : ∀ j ∈ S, d ≤ j ∧ j < b)
    (ht : 0 ≤ t) :
    ∑ j ∈ S, Spectral.coarse b d j x t ≤ Reward b x t μ (b-d) (distances b S) := by
  rw [Reward,distances,sum_image]
  · exact sum_le_sum fun j hj => a.coarse hd (hm j hj).2.le ht
  intro j hj k hk he
  dsimp at he
  have := hm j hj
  have := hm k hk
  omega

end OrdinaryLieb.Spectral
