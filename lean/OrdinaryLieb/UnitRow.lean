module
public import OrdinaryLieb.OutsideWindow

/-! Normalize by the size of the alternating evaluation. Reindex by columns counted from the right edge. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


structure Bounds (b : ℕ) (x : ℝ) (μ : m.Partition) : Prop where
  size : 2 ≤ b
  nonneg : 0 ≤ x
  le : x+2 ≤ b
  wide : width μ ≤ b
  profile : ∀ i, (Spectral.short μ i:ℝ) ≤ x

def edge (b i : ℕ) := (b:ℝ)+i-1
def outer (b : ℕ) (x : ℝ) (i : ℕ) := x+2*b+i
def den (b : ℕ) (μ : m.Partition) (S : Finset ℕ) :=
  (∏ i ∈ S, ((shift b μ i:ℝ)-1)) / falling b S.card
def unitRow (b : ℕ) (μ : m.Partition) (S : Finset ℕ) :=
  (den b μ S)⁻¹ • rowPoly b b μ S

def tailCols (b q : ℕ) := Ico (b-q) b
def invEdge (b : ℕ) (μ : m.Partition) (S : Finset ℕ) (i : ℕ) :=
  ((shift b μ (pick S (i-(b-S.card))) : ℝ)-1)⁻¹

def normalizedPoly (b q : ℕ) (r : ℕ → ℝ) (z : ℝ) :=
  falling b q * falling z (b-q) * ∏ i ∈ tailCols b q, (1+(z+1)*r i)

theorem card_tail (h : q ≤ b) : (tailCols b q).card = q := by
  rw [tailCols,Nat.card_Ico,Nat.sub_sub_self h]

theorem Bounds.shift_eq (a : Bounds b x μ) (i : ℕ) :
    (Spectral.shift b μ i:ℝ)-1 = edge b i - Spectral.short μ i := by
  have he : (Spectral.short μ i:ℝ) ≤ b+i := by linarith [a.profile i,a.le,Nat.cast_nonneg (α:=ℝ) i]
  rw [Spectral.shift,Nat.cast_sub (by exact_mod_cast he),Nat.cast_add,edge]
  ring

theorem Bounds.edge_pos (a : Bounds b x μ) (i : ℕ) : 0 < Spectral.edge b i - x := by
  unfold Spectral.edge;linarith [a.le,Nat.cast_nonneg (α:=ℝ) i]

theorem Bounds.positive (a : Bounds b x μ) (i : ℕ) : 0 < (shift b μ i:ℝ)-1 := by
  rw [a.shift_eq];linarith [a.edge_pos i,a.profile i]

theorem Bounds.den_pos (a : Bounds b x μ) (h : Valid b μ S) : 0 < den b μ S :=
  div_pos (prod_pos fun _ _ => a.positive _) (fall_pos h.2)

theorem Bounds.row_pos (a : Bounds b x μ) (h : Valid b μ S) :
    Positive b (unitRow b μ S) :=
  .scale (Spectral.row_pos _ _ h.2) (inv_nonneg.mpr (a.den_pos h).le)

theorem Bounds.invEdge_ge (a : Bounds b x μ) (h : Valid b μ S) (hi : i ∈ tailCols b S.card) :
    (edge b i - short μ i)⁻¹ ≤ invEdge b μ S i := by
  have hu := mem_Ico.mp hi
  have ht : i-(b-S.card) < S.card := by omega
  have hp := pick_le ht (h.1.trans (range_mono a.wide))
  rw [Nat.add_sub_of_le hu.1] at hp
  unfold invEdge
  apply le_of_eq_of_le (one_div _).symm
  rw [← one_div ((shift b μ _:ℝ)-1)]
  apply one_div_le_one_div_of_le (a.positive _)
  rw [a.shift_eq]
  have hl : (pick S (i-(b-S.card)):ℝ) ≤ i := by exact_mod_cast hp
  have hs : (short μ i:ℝ) ≤ short μ (pick S (i-(b-S.card))) := by exact_mod_cast short_anti μ hp
  unfold edge;linarith


theorem Bounds.normalized (a : Bounds b x μ) (h : Valid b μ S) :
    unitRow b μ S = normalizedPoly b S.card (invEdge b μ S) := by
  funext z
  have he : (∏ i ∈ tailCols b S.card, (1+(z+1)*invEdge b μ S i)) =
      ∏ i ∈ S, ((z+shift b μ i)/((shift b μ i:ℝ)-1)) := by
    rw [tailCols,prod_Ico_eq_prod_range,Nat.sub_sub_self h.2,prod_pick _ S]
    refine prod_congr rfl fun i _ => ?_
    rw [invEdge,Nat.add_sub_cancel_left,← div_eq_mul_inv,
      one_add_div (a.positive _).ne']
    congr 1; ring
  rw [unitRow,Pi.smul_apply,smul_eq_mul,normalizedPoly,he,prod_div_distrib,den,rowPoly,inv_div]
  ring

theorem Bounds.alt (a : Bounds b x μ) (h : Valid b μ S) :
    alternating b (unitRow b μ S) = (-1:ℝ)^S.card := by
  have ht : alternating b (rowPoly b b μ S) = (-1:ℝ)^S.card * den b μ S := by
    rw [alternating,evalAt_apply,show (-1:ℝ) = (b:ℝ)-1-b by ring,
      rowEval_eq b μ h.2 (falling_self _),rowEval,den,← mul_div_assoc]
    rw [show (b:ℝ)-1-b = -1 by ring,← prod_const,← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by ring
  rw [unitRow,map_smul,smul_eq_mul,ht,← div_eq_inv_mul,mul_div_cancel_right₀ _ (a.den_pos h).ne']

theorem read_high (b : ℕ) (μ : m.Partition) (h : S.card < l) (hl : l ≤ b) :
    read b l (unitRow b μ S) = 0 := by
  have he i (hi : i ≤ b-l) : rowPoly b b μ S i = 0 := by
    rw [rowPoly,fall_small (by omega),zero_mul]
  rw [unitRow,map_smul,read,LinearMap.smul_apply,atZero_top (fun i hi => he i hi.le),
    he _ le_rfl,smul_zero,smul_zero]

end OrdinaryLieb.Spectral
