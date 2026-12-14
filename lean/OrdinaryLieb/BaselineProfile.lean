module
public import OrdinaryLieb.Overlap

/-! The mixed evaluation rewards the very same tall columns that raise the contraction cost. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


open Real

def gain (b : ℕ) (x : ℝ) (i : ℕ) (y : ℝ) :=
  bump (edge b i - y) (b+x+1) / bump (edge b i) (b+x+1)
def boost (b q l : ℕ) (x y : ℝ) :=
  ∏ i ∈ overlap b q l, gain b x i y
def amplified (b q l : ℕ) (x y : ℝ) := R b x q * boost b q l x y
def gSlope (b : ℕ) (x y : ℝ) (i : ℕ) := slope (edge b i-y) (b+x+1)
def gTotal (b q l : ℕ) (x y : ℝ) := ∑ i ∈ overlap b q l, gSlope b x y i

theorem edge_pos (hb : 2 ≤ b) (i : ℕ) : 0 < edge b i := by
  unfold edge;linarith [nat2 hb,Nat.cast_nonneg (α:=ℝ) i]

theorem increment_pos (b : ℕ) (hx : 0 ≤ x) : 0 < b+x+1 := by positivity

variable {y : ℝ}
theorem Bounds.room (a : Bounds b x μ) (hy : y ≤ x) (i : ℕ) : 0 < edge b i-y := by
  linarith [a.edge_pos i]
theorem Bounds.gain_pos (a : Bounds b x μ) (hy : y ≤ x) (i : ℕ) : 0 < gain b x i y :=
  div_pos (bump_pos (a.room hy i) (increment_pos b a.nonneg).le)
    (bump_pos (Spectral.edge_pos a.size i) (increment_pos b a.nonneg).le)
theorem Bounds.boost_pos (a : Bounds b x μ) (hy : y ≤ x) (q l : ℕ) : 0 < boost b q l x y :=
  prod_pos fun _ _ => a.gain_pos hy _
theorem Bounds.amplified_pos (a : Bounds b x μ) (hy : y ≤ x) (hq : q ≤ b) (l : ℕ) :
    0 < amplified b q l x y := mul_pos (R_pos a.size a.nonneg hq) (a.boost_pos hy ..)
theorem Bounds.gSlope_anti (a : Bounds b x μ) (hy : y ≤ x) :
    Antitone (gSlope b x y) := by
  intro i j he
  refine slope_le (a.room hy i) ?_ (increment_pos _ a.nonneg).le
  unfold edge;linarith [show (i:ℝ) ≤ j by exact_mod_cast he]
theorem Bounds.gSlope_pos (a : Bounds b x μ) (hy : y ≤ x) (i : ℕ) : 0 < gSlope b x y i :=
  slope_pos (a.room hy i) (increment_pos _ a.nonneg)

theorem Bounds.log_gain (a : Bounds b x μ) (hy : y ≤ x) (i : ℕ) :
    log (gain b x i y) + gSlope b x y i * (Spectral.profile μ i-y) ≤ log (gain b x i (Spectral.profile μ i)) := by
  have hp := (increment_pos b a.nonneg).le
  have hl := Spectral.edge_pos a.size i
  have hh := a.room (show Spectral.profile μ i ≤ x from a.profile i) i
  rw [gain,gain,log_div (bump_pos (a.room hy i) hp).ne' (bump_pos hl hp).ne',
    log_div (bump_pos hh hp).ne' (bump_pos hl hp).ne',gSlope]
  linarith only [log_bump (a.room hy i) hh hp]

theorem Bounds.log_boost (a : Bounds b x μ) (hy : y ≤ x) (q l : ℕ) :
    log (boost b q l x y) + gTotal b q l x y * (average μ (overlap b q l)-y) ≤
      log (∏ i ∈ overlap b q l, gain b x i (Spectral.profile μ i)) :=
  log_prod_slope μ y (fun _ _ => a.gain_pos hy _) (fun i _ => a.gain_pos (a.profile i) _)
    ((a.gSlope_anti hy).antitoneOn _) (fun i _ => a.log_gain hy i)


theorem Bounds.gain_le (a : Bounds b x μ) (i : ℕ) : 1 ≤ gain b x i (Spectral.profile μ i) := by
  have hp := (increment_pos b a.nonneg).le
  rw [gain,one_le_div (bump_pos (Spectral.edge_pos a.size i) hp)]
  exact bump_le (a.room (a.profile i) _) (sub_le_self _ (profile_nonneg ..)) hp

theorem Bounds.baseline_profile (a : Bounds b x μ) (hs : Valid b μ S) (l : ℕ) :
    R b x S.card * (∏ i ∈ overlap b S.card l, gain b x i (Spectral.profile μ i))
      ≤ baseline b x (unitRow b μ S) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (prod_le_prod_of_subset_of_one_le₀ (overlap_subset hs.2 l)
      (fun i _ => (a.gain_pos (a.profile i) i).le) (fun i _ _ => a.gain_le i))
    (R_pos a.size a.nonneg hs.2).le) ?_
  rw [R_eq a.size hs.2,mul_assoc,← prod_mul_distrib,a.normalized hs,normalized_base hs.2 a.nonneg]
  apply mul_le_mul_of_nonneg_left _ (weight_pos hs.2 a.nonneg).le
  have hp := (increment_pos b a.nonneg).le
  have he i : (1+(b+x+1)*maxRecip b i)*gain b x i (Spectral.profile μ i) =
      bump (edge b i-Spectral.profile μ i) (b+x+1) := by
    rw [maxRecip,gain,← div_eq_mul_inv,← bump,mul_div_cancel₀ _ (bump_pos (Spectral.edge_pos a.size i) hp).ne']
  simp_rw [he]
  refine prod_le_prod₀ (fun i _ => (bump_pos (a.room (a.profile i) _) hp).le) fun i hi => ?_
  rw [bump,div_eq_mul_inv]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (a.invEdge_ge hs hi) hp) _

theorem Bounds.profile_tangent (a : Bounds b x μ) (hs : Valid b μ S) (hy : y ≤ x)
    (l : ℕ) :
    amplified b S.card l x y * (1+gTotal b S.card l x y * (average μ (overlap b S.card l)-y))
      ≤ baseline b x (unitRow b μ S) := by
  apply le_trans _ (a.baseline_profile hs l)
  rw [amplified,mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_line (a.boost_pos hy ..)
    (prod_pos fun i _ => a.gain_pos (a.profile i) i) (a.log_boost hy _ _))
    (R_pos a.size a.nonneg hs.2).le

theorem Bounds.amplified_le (a : Bounds b x μ) (hs : Valid b μ S) (l : ℕ) :
    amplified b S.card l x (average μ (overlap b S.card l)) ≤ baseline b x (unitRow b μ S) := by
  simpa only [sub_self,mul_zero,add_zero,mul_one] using a.profile_tangent hs (a.avg_le (overlap b S.card l)) l

end OrdinaryLieb.Spectral
