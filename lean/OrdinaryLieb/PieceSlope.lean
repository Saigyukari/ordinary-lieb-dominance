module
public import OrdinaryLieb.LinearPieces

/-! A one-column increment has an exact baseline and spends at most the initial total. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


variable {L : Finset ℕ}

def cap (b : ℕ) (x : ℝ) := (x+3*b-1)/(b+x+1)
def outlay (b q : ℕ) (x t : ℝ) (L : Finset ℕ) :=
  spend b x t L (normalizedPoly b q (maxRecip b))

theorem spend_nonneg {f : ℝ → ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hL : ∀ l ∈ L, l ≤ b)
    (hf : Positive b f) : 0 ≤ spend b x t L f := by
  rw [spend_apply]
  exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg ht (weight_pos (hL i hi) hx).le) (hf.nonneg (hL i hi))

theorem outlay_nonneg (hb : 2 ≤ b) (hq : q ≤ b) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hL : ∀ l ∈ L, l ≤ b) : 0 ≤ outlay b q x t L := by
  rw [outlay,← piece_empty]
  exact spend_nonneg hx ht hL (piece_pos hb hq (empty_subset _))

theorem spend_piece (hb : 2 ≤ b) (hq : q ≤ b) (hx : 0 ≤ x) (ht : 0 ≤ t) (hL : ∀ l ∈ L, l ≤ b)
    (hi : i ∈ tailCols b q) :
    spend b x t L (piece b q {i}) ≤ outlay b q x t L := by
  rw [outlay,split_piece hi,map_add]
  refine le_add_of_nonneg_left (spend_nonneg hx ht hL ?_)
  have hh := bare_pos hb hq ((tailCols b q).erase i)
  rw [card_erase_of_mem hi,card_tail hq] at hh
  exact hh.lift (by omega)

theorem baseline_piece (hb : 2 ≤ b) (hq : q ≤ b) (hx : 0 ≤ x) (hi : i ∈ tailCols b q) :
    baseline b x (piece b q {i}) = R b x q * (edge b i * gSlope b x 0 i) := by
  have he : baseline b x (normalizedPoly b q (maxRecip b)) = R b x q := by
    rw [normalized_base hq hx,R_eq hb hq]
  have hp := edge_pos hb i
  have hs := increment_pos b hx
  rw [← he,split_piece hi,map_add,baseline,evalAt_apply,evalAt_apply,piece,prod_singleton,
    sdiff_singleton_eq_erase,branch,maxRecip,gSlope,sub_zero,slope]
  generalize bare b q ((tailCols b q).erase i) (b+x) = v
  generalize falling (b+x) b = z
  rw [← add_div,div_mul_eq_mul_div]
  congr 1
  have hv := add_pos hp hs
  field_simp

theorem slope_cap (hb : 2 ≤ b) (hx : 0 ≤ x) (hi : i < b) :
    (edge b i)⁻¹ ≤ cap b x * gSlope b x 0 i := by
  have he := edge_pos hb i
  have hp := increment_pos b hx
  have hu := add_pos he hp
  rw [cap,gSlope,sub_zero,slope,div_mul_div_comm,← one_div,
    div_le_div_iff₀ he (mul_pos hp (mul_pos he hu))]
  have hv : edge b i + (b+x+1) ≤ x+3*b-1 := by
    unfold edge
    linarith [show (i:ℝ)+1 ≤ b by exact_mod_cast hi]
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv he.le) hp.le).trans ?_
  exact le_of_eq (by ring)


theorem piece_lower (hb : 2 ≤ b) (hq : q ≤ b) (hx : 0 ≤ x) (ht : 0 ≤ t) (hL : ∀ l ∈ L, l ≤ b)
    (hi : i ∈ tailCols b q) (μ : m.Partition) :
    (R b x q - cap b x * outlay b q x t L) * (gSlope b x 0 i * profile μ i) ≤
      profile μ i / edge b i * keep b x t L (piece b q {i}) := by
  rw [keep_apply,baseline_piece hb hq hx hi,div_eq_mul_inv,mul_sub]
  have he := edge_pos hb i
  have h₁ := mul_le_mul (slope_cap hb hx (mem_Ico.mp hi).2)
    (spend_piece hb hq hx ht hL hi)
    (spend_nonneg hx ht hL (piece_pos hb hq (singleton_subset_iff.mpr hi)))
    (le_trans (inv_nonneg.mpr he.le) (slope_cap hb hx (mem_Ico.mp hi).2))
  have h₂ : profile μ i * (edge b i)⁻¹ * (R b x q * (edge b i * gSlope b x 0 i)) =
      R b x q * (gSlope b x 0 i * profile μ i) := by field_simp
  rw [h₂]
  linarith only [mul_le_mul_of_nonneg_left h₁ (profile_nonneg μ i)]

def columnSum (b q : ℕ) (x : ℝ) (μ : m.Partition) :=
  ∑ i ∈ tailCols b q, gSlope b x 0 i * profile μ i

theorem Bounds.retained_line (a : Bounds b x μ) (hs : Valid b μ S) (he : S.card = q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : ∀ l ∈ L, l ≤ b) :
    R b x q - outlay b q x t L + (R b x q - cap b x * outlay b q x t L) * columnSum b q x μ ≤
      keep b x t L (unitRow b μ S) := by
  subst q
  refine le_trans ?_ (a.linear_pieces hs ht ht' hL)
  rw [columnSum,mul_sum,keep_apply,normalized_base hs.2 a.nonneg,← R_eq a.size hs.2,← outlay]
  exact add_le_add_right (sum_le_sum fun i hi => piece_lower a.size hs.2 a.nonneg ht hL hi μ) _

end OrdinaryLieb.Spectral
