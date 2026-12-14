module
public import OrdinaryLieb.PieceSlope

/-! Match the affine lower estimate for the retained polynomial with the opposite tangent for the refund. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {y : ℝ} {L : Finset ℕ}

theorem Bounds.column_nonneg (a : Bounds b x μ) (q : ℕ) : 0 ≤ columnSum b q x μ :=
  sum_nonneg fun i _ => mul_nonneg (a.gSlope_pos a.nonneg i).le (profile_nonneg ..)

theorem Bounds.column_le (a : Bounds b x μ) (hq : q ≤ b) (l : ℕ) :
    gTotal b q l x 0 * average μ (overlap b q l) ≤ columnSum b q x μ :=
  (sum_weighted μ ((a.gSlope_anti a.nonneg).antitoneOn (overlap b q l))).trans
    (sum_le_sum_of_subset_of_nonneg (overlap_subset hq l) (fun i _ _ =>
      mul_nonneg (a.gSlope_pos a.nonneg i).le (profile_nonneg ..)))

def charge (b q l : ℕ) (x t y : ℝ) := rebate b q l x t y * kTotal b q l y / gTotal b q l x 0
def intercept (b q l : ℕ) (x t y : ℝ) := rebate b q l x t y * (1+y*kTotal b q l y)

theorem Bounds.intercept_le (a : Bounds b x μ) (hq : q ≤ b) (hd : b-q < q-l)
    (hy : 0 ≤ y) (ht : 0 ≤ t) :
    intercept b q l x t y ≤ rate b x t μ q l * V b q + charge b q l x t y * columnSum b q x μ := by
  have hg := a.gTotal_pos a.nonneg hd
  have hr := rebate_nonneg a.size a.nonneg ht hy hq (by omega) hd.le
  have hc : 0 ≤ charge b q l x t y := div_nonneg (mul_nonneg hr (kTotal_nonneg hy ..)) hg.le
  have he := mul_le_mul_of_nonneg_left (a.column_le hq l) hc
  rw [← mul_assoc,charge,div_mul_cancel₀ _ hg.ne'] at he
  rw [intercept,charge]
  linarith only [he,a.rebate_tangent hd.le hy hq (by omega) ht]

theorem Bounds.residual (a : Bounds b x μ) (hs : Valid b μ S) (he : S.card = q)
    (hm : ∀ l ∈ L, b-q < q-l) (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : 0 ≤ y)
    (h₁ : (∑ l ∈ L, charge b q l x t y) ≤ R b x q - cap b x * outlay b q x t L)
    (h₂ : 1 ≤ R b x q - outlay b q x t L + ∑ l ∈ L, intercept b q l x t y) :
    1 ≤ keep b x t L (unitRow b μ S) + Reward b x t μ q L := by
  have hq : q ≤ b := he ▸ hs.2
  have hl (l : ℕ) (hh : l ∈ L) : l ≤ b := by have := hm l hh;omega
  have hu := sum_le_sum (fun l hh => a.intercept_le hq (hm l hh) hy ht)
  rw [sum_add_distrib,← sum_mul,← sum_mul] at hu
  rw [Reward,← sum_mul]
  linarith only [h₂,hu,a.retained_line hs he ht ht' hl,
    mul_le_mul_of_nonneg_right h₁ (a.column_nonneg q)]

end OrdinaryLieb.Spectral
