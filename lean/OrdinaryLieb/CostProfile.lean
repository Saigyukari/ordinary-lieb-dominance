module
public import OrdinaryLieb.BaselineProfile

/-! A supporting line for the reciprocal of the contraction cost, on exactly the same columns. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


open Real
variable {y : ℝ}
def toll (b q l : ℕ) (y : ℝ) (i : ℕ) := factor q (upper b q l) i y
def profileCost (b q l : ℕ) (x y : ℝ) :=
  (∏ i ∈ range (b-q), toll b q l x i) * ∏ i ∈ overlap b q l, toll b q l y i
def kSlope (b q l : ℕ) (y : ℝ) (i : ℕ) :=
  slope (payBase q i+y) (slack b l)
def kTotal (b q l : ℕ) (y : ℝ) :=
  ∑ i ∈ overlap b q l, kSlope b q l y i
def rebate (b q l : ℕ) (x t y : ℝ) :=
  t * weight b x l / ((b.choose q:ℝ) * profileCost b q l x y) * V b q

theorem toll_pos (hi : i < q) (hy : 0 ≤ y) (b l : ℕ) :
    0 < toll b q l y i := factor_pos hi (Nat.le_add_right ..) hy

theorem profileCost_pos (hd : b-q ≤ q-l) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < profileCost b q l x y :=
  mul_pos (prod_pos (fun _ hi => toll_pos ((mem_range.mp hi).trans_le (hd.trans (Nat.sub_le ..))) hx _ _))
    (prod_pos fun _ hi => toll_pos (in_range hi) hy _ _)

theorem kSlope_nonneg (hi : i < q) (hy : 0 ≤ y) (b l : ℕ) : 0 ≤ kSlope b q l y i :=
  slope_nonneg (add_pos_of_pos_of_nonneg (payBase_pos hi) hy) (by positivity)

theorem kTotal_nonneg (hy : 0 ≤ y) (b q l : ℕ) : 0 ≤ kTotal b q l y :=
  sum_nonneg fun _ hi => kSlope_nonneg (in_range hi) hy _ _

theorem kSlope_mono (hy : 0 ≤ y) (b q l : ℕ) : MonotoneOn (kSlope b q l y) ↑(overlap b q l) := by
  intro i hi j hj he
  refine slope_le (add_pos_of_pos_of_nonneg (payBase_pos (in_range hj)) hy) ?_ (by positivity)
  unfold payBase;linarith [show (i:ℝ) ≤ j by exact_mod_cast he]

theorem log_toll (hi : i < q) (hx : 0 ≤ x) (hy : 0 ≤ y) (b l : ℕ) :
    log ((toll b q l y i)⁻¹) + (-kSlope b q l y i) * (x-y) ≤ log ((toll b q l x i)⁻¹) := by
  have ha := payBase_pos hi
  have hs : (0:ℝ) ≤ slack b l := by positivity
  have hu := add_pos_of_pos_of_nonneg ha hy
  have hv := add_pos_of_pos_of_nonneg ha hx
  rw [toll,toll,upper,factor_bump hi hy,factor_bump hi hx,inv_div,inv_div,
    log_div (bump_pos hu hs).ne' (bump_pos ha hs).ne',log_div (bump_pos hv hs).ne' (bump_pos ha hs).ne',
    kSlope]
  linarith only [log_bump hu hv hs]

theorem log_tolls (hy : 0 ≤ y) (μ : m.Partition) (b q l : ℕ) :
    log (∏ i ∈ overlap b q l, toll b q l y i) + kTotal b q l y * (average μ (overlap b q l)-y) ≥
      log (∏ i ∈ overlap b q l, toll b q l (profile μ i) i) := by
  have he := log_prod_slope (f:=fun i => (toll b q l y i)⁻¹)
    (g:=fun i => (toll b q l (profile μ i) i)⁻¹) μ y
    (fun i hi => inv_pos.mpr (toll_pos (in_range hi) hy _ _))
    (fun i hi => inv_pos.mpr (toll_pos (in_range hi) (profile_nonneg ..) _ _))
    (kSlope_mono hy b q l).neg (fun i hi => log_toll (in_range hi) (profile_nonneg ..) hy _ _)
  simpa only [kTotal,prod_inv_distrib,log_inv,Pi.neg_apply,sum_neg_distrib,neg_mul,← neg_add,neg_le_neg_iff]
    using he


theorem Bounds.log_cost (a : Bounds b x μ) (hd : b-q ≤ q-l) (hy : 0 ≤ y) :
    log (cost b q l μ) ≤ log (profileCost b q l x y) +
      kTotal b q l y * (average μ (overlap b q l)-y) := by
  have hi i (he : i ∈ range (b-q)) := (mem_range.mp he).trans_le (hd.trans (Nat.sub_le q l))
  have he : (∏ i ∈ range (b-q), toll b q l (Spectral.profile μ i) i) ≤
      ∏ i ∈ range (b-q), toll b q l x i :=
    prod_le_prod₀ (fun i h => (toll_pos (hi i h) (profile_nonneg ..) _ _).le)
      (fun i h => factor_le (hi i h) (profile_nonneg ..) (a.profile i) _)
  have h₁ := prod_pos (s:=range (b-q)) (fun i h => toll_pos (hi i h) (profile_nonneg μ i) b l)
  have h₂ := prod_pos (s:=overlap b q l) (fun i h => toll_pos (in_range h) (profile_nonneg μ i) b l)
  have h₃ := prod_pos (s:=overlap b q l) (fun i h => toll_pos (in_range h) hy b l)
  change log (∏ i ∈ range (q-l), toll b q l (Spectral.profile μ i) i) ≤ _
  rw [← prod_range_mul_prod_Ico _ hd,← overlap,profileCost,log_mul h₁.ne' h₂.ne',
    log_mul (h₁.trans_le he).ne' h₃.ne',add_assoc]
  exact add_le_add (log_le_log h₁ he) (log_tolls hy μ ..)

theorem Bounds.cost_le (a : Bounds b x μ) (hd : b-q ≤ q-l) :
    cost b q l μ ≤ profileCost b q l x (average μ (overlap b q l)) := by
  rw [← log_le_log_iff (cost_pos ..) (profileCost_pos hd a.nonneg (avg_nonneg ..))]
  simpa only [sub_self,mul_zero,add_zero] using a.log_cost hd (avg_nonneg μ (overlap b q l))

theorem rebate_nonneg (hb : 2 ≤ b) (hx : 0 ≤ x) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hq : q ≤ b) (hl : l ≤ q) (hd : b-q ≤ q-l) :
    0 ≤ rebate b q l x t y :=
  mul_nonneg (div_nonneg (mul_nonneg ht (weight_pos (hl.trans hq) hx).le)
    (mul_nonneg (by positivity) (profileCost_pos hd hx hy).le)) (V_pos hb hq).le

theorem Bounds.rebate_tangent (a : Bounds b x μ) (hd : b-q ≤ q-l) (hy : 0 ≤ y)
    (hq : q ≤ b) (hl : l ≤ q) (ht : 0 ≤ t) :
    rebate b q l x t y * (1-kTotal b q l y * (average μ (overlap b q l)-y)) ≤
      rate b x t μ q l * V b q := by
  have he := a.log_cost hd hy
  have hh := log_line (inv_pos.mpr (profileCost_pos hd a.nonneg hy))
    (inv_pos.mpr (cost_pos b q l μ))
    (t:=- (kTotal b q l y * (average μ (overlap b q l)-y)))
    (by rw [log_inv,log_inv];linarith only [he])
  have hw := mul_nonneg (div_nonneg (mul_nonneg ht (weight_pos (hl.trans hq) a.nonneg).le)
    (Nat.cast_nonneg (b.choose q))) (V_pos a.size hq).le
  convert mul_le_mul_of_nonneg_left hh hw using 1 <;> (first | unfold rate | unfold rebate) <;>
    simp only [div_eq_mul_inv,mul_inv] <;> ring

end OrdinaryLieb.Spectral
