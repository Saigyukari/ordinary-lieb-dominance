module
public import OrdinaryLieb.LogSquare
public import OrdinaryLieb.FallingLog
public import OrdinaryLieb.ExtraColumns

/-! The square and the exterior have different log costs. Concavity
charges the exterior only for its mean content. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open Real Finset YoungDiagram Young Exchange
variable {h w n : ℕ} {Λ : n.Partition} {t z : ℝ}

theorem core (hh : 0 < h) :
    2*bill h (rect h h) ≤ (h:ℝ)^2*(2*log h+4*log 2-3)+0.23*(1+log (2*(h:ℝ))) := by
  refine le_trans (le_of_eq ?_) (square_estimate hh)
  congr 1
  have he : (rect h h).colLen 0 ≤ h := by simp [colLen_rect,hh]
  rw [bill,sum_cells_eq_sum_range _ he,← sum_range_reflect _ h]
  refine sum_congr rfl fun i hi => ?_
  have hl := mem_range.mp hi
  rw [rowLen_rect,ite_eq_left (show h-1-i < h by omega)]
  refine sum_congr rfl fun j _ => congrArg log ?_
  rw [raw,cellContent_def]
  push_cast [Nat.cast_sub (show i ≤ h-1 by omega),Nat.cast_sub (show 1 ≤ h by omega)]
  ring

theorem content_core (h : ℕ) : ∑ c ∈ (rect h h).cells, (cellContent c:ℝ) = 0 := by
  have he : ∑ c ∈ (rect h h).transpose.cells, (cellContent c:ℝ) =
      -∑ c ∈ (rect h h).cells, (cellContent c:ℝ) := by
    rw [← sum_neg_distrib]
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_ <;> simp <;> tauto
  rw [transpose_rect] at he
  linarith

def ext (Λ : n.Partition) (h : ℕ) := (ofPartition Λ).cells \ (rect h h).cells

theorem count_ext (v : Window Λ h w) :
    ((ext Λ h).card:ℝ) = (n:ℝ)-(h:ℝ)^2 := by
  rw [ext,card_sdiff_of_subset (show (rect h h).cells ⊆ (ofPartition Λ).cells from fits_core v),
    ← YoungDiagram.card,← YoungDiagram.card,card_ofPartition,card_rect,← sq,Nat.cast_sub v.size.1,Nat.cast_pow]

theorem total_ext (v : Window Λ h w) :
    (∑ c ∈ ext Λ h, raw h c) = ((n:ℝ)-(h:ℝ)^2)*h + (contentSum Λ:ℝ) := by
  have he : (∑ c ∈ ext Λ h, (cellContent c:ℝ)) = (contentSum Λ:ℝ) := by
    rw [contentSum,Int.cast_sum,← sum_sdiff (show (rect h h).cells ⊆ (ofPartition Λ).cells from fits_core v),
      content_core,add_zero]
    rfl
  simp only [raw,sum_add_distrib,sum_const,nsmul_eq_mul,count_ext v,he]

def mean (t z : ℝ) := 2+t/2-z/(2*t)

theorem mean_pos (ht : 0 < t) (hz : z ≤ t) : 0 < mean t z := by
  unfold mean
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  nlinarith

theorem raw_ext (v : Window Λ h w) (hd : (w:ℝ)-h ≤ h*t) (ht : 0 < t)
    (he : (n:ℝ) = (1+z)*(h:ℝ)^2) :
    (∑ c ∈ ext Λ h, raw h c) ≤ ((n:ℝ)-(h:ℝ)^2)*((h:ℝ)*mean t z) := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr v.pos
  have ha := v.upper_content hd
  rw [show ((n:ℝ)-(h:ℝ)^2)/(h*t) = h*z/t by rw [he]; field_simp; ring] at ha
  rw [total_ext v,mean]
  simp only [div_eq_mul_inv,mul_inv_rev] at ha ⊢
  linarith only [ha]

theorem cost_ext (v : Window Λ h w) (hd : (w:ℝ)-h ≤ h*t) (ht : 0 < t)
    (he : (n:ℝ) = (1+z)*(h:ℝ)^2) (hz : z ≤ t) :
    bill h (ofPartition Λ) ≤ bill h (rect h h)+((n:ℝ)-(h:ℝ)^2)*(log h+log (mean t z)) := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr v.pos
  have hm := mean_pos ht hz
  have ha := raw_ext v hd ht he
  have hs (c) (hc : c ∈ ext Λ h) := Energy.log_tangent
    (raw_pos v (mem_sdiff.mp hc).1) (mul_pos hp hm)
  have hh := sum_le_sum hs
  rw [sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,count_ext v,log_mul hp.ne' hm.ne'] at hh
  have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (mul_pos hp hm).le
  have hb : bill h (ofPartition Λ) =
      (∑ c ∈ ext Λ h, log (raw h c))+bill h (rect h h) :=
    (sum_sdiff (show (rect h h).cells ⊆ (ofPartition Λ).cells from fits_core v)).symm
  linarith only [hb,hh,hu]

end OrdinaryLieb.Colors
