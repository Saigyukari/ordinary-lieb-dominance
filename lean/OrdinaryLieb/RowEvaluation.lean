module
public import OrdinaryLieb.OrderedProducts

/-! Two evaluations of a mixed row and the norm bound at the shifted test. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Gauss (energy energy_nonneg)
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


variable {μ : m.Partition} {S : Finset ℕ}

def rowEval (b r : ℕ) (μ : m.Partition) (S : Finset ℕ) (t : ℝ) :=
  (∏ i ∈ S, (t-r+1-shift b μ i)) / falling t S.card

theorem rowEval_eq (b : ℕ) (μ : m.Partition) (hj : S.card ≤ r)
    {t : ℝ} (ht : falling t r ≠ 0) :
    rowPoly b r μ S (r-1-t) / falling (r-1-t) r = rowEval b r μ S t := by
  have hn : falling (r-1-t) r ≠ 0 := by rw [fall_rev];exact mul_ne_zero (by simp) ht
  rw [rowPoly,fall_split _ (Nat.sub_le r S.card)] at *
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hn),Nat.sub_sub_self hj,
    Nat.cast_sub hj, show (r:ℝ)-1-t-(r-S.card) = S.card-1-t by ring,fall_rev]
  have he : (∏ i ∈ S, ((r:ℝ)-1-t+shift b μ i)) =
      (-1:ℝ)^S.card * ∏ i ∈ S, (t-r+1-shift b μ i) := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [he,mul_div_mul_left _ _ (by simp)]
  rfl

theorem norm_mixed {y : Ket m (Fin b)} {f : Ket r (Fin b)}
    (t : ℝ) : normTest y f t = mixed y f (r-1-t) / falling (r-1-t) r := by
  rw [mixed,fall_rev,sub_sub_cancel,mul_div_mul_left _ _ (by simp)];rfl

theorem rowEval_upper (hw : width μ ≤ q) (hs : S ⊆ range (width μ))
    (hj : S.card ≤ r) (hp : r ≤ p) (ht : b+q+r ≤ 2*p+2) :
    rowEval b r μ S p ≤ 1 := by
  have hk := hj.trans hp
  rw [rowEval,div_le_one (fall_pos hk),falling,prod_pick,← prod_range_reflect
    (fun i : ℕ => (p:ℝ)-i) S.card]
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
  have hi := mem_range.mp hi
  have hq := (card_le_card hs).trans ((card_range _).trans_le hw)
  have hu := (shift_le b μ (pick S i)).trans
    (Nat.add_le_add_left (pick_le hi (hs.trans (range_mono hw))) b)
  rw [abs_le]
  suffices -((p:ℤ)-(S.card-1-i:ℕ)) ≤ p-(r:ℤ)+1-(shift b μ (pick S i):ℤ) ∧
      (p:ℤ)-r+1-(shift b μ (pick S i):ℤ) ≤ p-((S.card-1-i:ℕ):ℤ) by
    exact_mod_cast this
  omega


theorem norm_shifted {y : Ket m (Fin b)} {f : Ket r (Fin b)}
    (hh : height μ < b) (hw : width μ ≤ q) (hy : run (P μ) y = y) (hf : Boson f)
    (hp : r ≤ p) (ht : b+q+r ≤ 2*p+2) :
    normTest y f p ≤ energy y * energy f := by
  obtain ⟨k,α,W,ha,hW,hE,hS⟩ := mixed_spectrum hh.le hw hy hf
  rw [norm_mixed,hS,← hE,sum_div]
  refine sum_le_sum fun ν hν => ?_
  obtain ⟨S,hs,hj,he⟩ := mixed_poly ha hh hν
  rw [he,mul_div_assoc,rowEval_eq b μ hj (fall_pos hp).ne']
  exact mul_le_of_le_one_right (hW _) (rowEval_upper hw hs hj hp ht)

def slack (b l : ℕ) := (b-l-1)/2
def upper (b q l : ℕ) := q+slack b l
def factor (q p i : ℕ) (x : ℝ) :=
  (((q:ℝ)-i+x)/((p:ℝ)-i+x)) * (((p:ℝ)-i)/((q:ℝ)-i))

def cost (b q l : ℕ) (μ : m.Partition) :=
  ∏ i ∈ range (q-l), factor q (upper b q l) i (short μ i)

theorem factor_pos {i : ℕ} (hi : i < q) (hp : q ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    0 < factor q p i x := by
  have hq : 0 < (q:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  have hp' : 0 < (p:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi.trans_le hp)
  unfold factor;positivity

theorem cost_pos (b q l : ℕ) (μ : m.Partition) : 0 < cost b q l μ :=
  prod_pos fun _ hi => factor_pos ((mem_range.mp hi).trans_le (Nat.sub_le _ _))
    (Nat.le_add_right _ _) (by positivity)

end OrdinaryLieb.Spectral
