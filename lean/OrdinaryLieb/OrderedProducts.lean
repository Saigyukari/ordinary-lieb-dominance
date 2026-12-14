module
public import OrdinaryLieb.AddedColumns

/-! Comparing ordered products and reversing falling factorials. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


variable {S : Finset ℕ} {i j : ℕ}

def pick (S : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0

theorem pick_mem (h : i < S.card) : pick S i ∈ S := by
  rw [pick,dite_eq_left h];exact S.orderEmbOfFin_mem rfl _

theorem pick_lt (h : i<j) (hj : j<S.card) : pick S i < pick S j := by
  rw [pick,pick,dite_eq_left hj,dite_eq_left (h.trans hj)]
  exact (S.orderEmbOfFin rfl).strictMono h

theorem le_pick (h : i < S.card) : i ≤ pick S i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (pick_lt (by omega) h))

theorem pick_le (h : i < S.card) (hs : S ⊆ range p) :
    pick S i ≤ p-S.card+i := by
  have hc := card_le_card hs
  rw [card_range] at hc
  have ha : ∀ a, i+a < S.card → pick S i + a ≤ pick S (i+a) := by
    intro a;induction a with
    | zero => simp
    | succ a ih =>
      intro he
      have hu := pick_lt (i:=i+a) (by omega) he
      have := ih (by omega)
      omega
  have hl := ha (S.card-1-i) (by omega)
  have hu := mem_range.mp (hs (pick_mem (i:=i+(S.card-1-i)) (by omega)))
  omega

theorem prod_pick (f : ℕ → ℝ) (S : Finset ℕ) :
    ∏ i ∈ S, f i = ∏ i ∈ range S.card, f (pick S i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  conv_lhs => arg 1; rw [← S.image_orderEmbOfFin_univ rfl]
  rw [prod_image (S.orderEmbOfFin rfl).injective.injOn]
  exact prod_congr rfl fun i _ => by rw [pick,dite_eq_left i.isLt]

theorem fall_split (z : ℝ) (h : j ≤ r) :
    falling z r = falling z j * falling (z-j) (r-j) := by
  unfold falling
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le h]
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ => by push_cast;ring

theorem fall_pos (h : r ≤ p) : 0 < falling p r := by
  rw [falling_nat h]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h)

theorem fall_rev (z : ℝ) (r : ℕ) :
    falling (r-1-z) r = (-1:ℝ)^r * falling z r := by
  unfold falling
  conv_lhs => rw [← prod_range_reflect]
  conv_rhs => lhs;arg 2;rw [← card_range r]
  rw [← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast;ring

end OrdinaryLieb.Spectral
