module
public import OrdinaryLieb.LogSlope
public import Mathlib.Algebra.Order.Chebyshev

/-! A common average over the columns appearing in both tests. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def overlap (b q l : ℕ) := Ico (b-q) (q-l)
def profile (μ : m.Partition) (i : ℕ) := (short μ i:ℝ)
def average (μ : m.Partition) (S : Finset ℕ) :=
  (∑ i ∈ S, profile μ i)/(S.card:ℝ)

theorem overlap_card (b q l : ℕ) :
    (overlap b q l).card = q-l-(b-q) := Nat.card_Ico _ _

theorem overlap_subset (h : q ≤ b) (l : ℕ) : overlap b q l ⊆ tailCols b q := by
  intro i hi
  have e := mem_Ico.mp hi
  exact mem_Ico.mpr ⟨e.1, e.2.trans_le ((Nat.sub_le q _).trans h)⟩

theorem in_range (hi : i ∈ overlap b q l) : i < q :=
  (mem_Ico.mp hi).2.trans_le (Nat.sub_le _ _)

theorem profile_anti (μ : m.Partition) : Antitone (profile μ) :=
  fun _ _ h => Nat.cast_le.mpr (short_anti μ h)
theorem profile_nonneg (μ : m.Partition) (i : ℕ) : 0 ≤ profile μ i := Nat.cast_nonneg _

theorem avg_nonneg (μ : m.Partition) (S : Finset ℕ) : 0 ≤ average μ S :=
  div_nonneg (sum_nonneg fun _ _ => profile_nonneg μ _) (by positivity)

theorem Bounds.avg_le (a : Bounds b x μ) (S : Finset ℕ) : average μ S ≤ x := by
  rcases S.eq_empty_or_nonempty with h|h
  · simpa [average,h] using a.nonneg
  rw [average,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h)),mul_comm]
  exact (sum_le_sum (s:=S) (fun i _ => a.profile i)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem sum_weighted (μ : m.Partition) {w : ℕ → ℝ} (ha : AntitoneOn w ↑S) :
    (∑ i ∈ S, w i) * average μ S ≤ ∑ i ∈ S, w i * profile μ i := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [average,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h)),mul_comm _ (S.card:ℝ)]
  exact (ha.monovaryOn ((profile_anti μ).antitoneOn _)).sum_mul_sum_le_card_mul_sum

theorem sum_weighted' (μ : m.Partition) {w : ℕ → ℝ} (ha : MonotoneOn w ↑S) :
    ∑ i ∈ S, w i * profile μ i ≤ (∑ i ∈ S, w i) * average μ S := by
  have he := sum_weighted μ ha.neg
  simpa only [Pi.neg_apply,sum_neg_distrib,neg_mul,neg_le_neg_iff] using he

open Real
theorem log_prod_slope {f g w : ℕ → ℝ} (μ : m.Partition) (t : ℝ)
    (hf : ∀ i ∈ S, 0 < f i) (hg : ∀ i ∈ S, 0 < g i) (hw : AntitoneOn w ↑S)
    (h : ∀ i ∈ S, log (f i) + w i * (profile μ i-t) ≤ log (g i)) :
    log (∏ i ∈ S, f i) + (∑ i ∈ S, w i)*(average μ S-t) ≤ log (∏ i ∈ S, g i) := by
  rw [Real.log_prod (fun i hi => (hf i hi).ne'),Real.log_prod (fun i hi => (hg i hi).ne')]
  have he := sum_le_sum h
  rw [sum_add_distrib] at he
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at *
  linarith only [sum_weighted μ hw,he]

end OrdinaryLieb.Spectral
