module
public import OrdinaryLieb.OpposingSlopes

/-! Expand the normalized row about the largest allowed shifts. Every term is in the positive Newton cone. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def branch (b : ℕ) (z : ℝ) (i : ℕ) := (z+1)*maxRecip b i
def bare (b q : ℕ) (S : Finset ℕ) (z : ℝ) :=
  falling b q * falling z (b-q) * ∏ i ∈ S, (1+branch b z i)
def piece (b q : ℕ) (U : Finset ℕ) (z : ℝ) :=
  bare b q (tailCols b q \ U) z * ∏ i ∈ U, branch b z i

variable {f : ℝ → ℝ} {U : Finset ℕ}

theorem Positive.branch (hf : Positive n f) (hb : 2 ≤ b) (S : Finset ℕ) :
    Positive (n+S.card) (fun z => f z * ∏ i ∈ S, Spectral.branch b z i) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,← Nat.add_assoc]
    have h := (ih.mul (by norm_num : (0:ℝ) ≤ 1)).scale (maxRecip_pos hb i).le
    convert h using 1
    funext z
    rw [prod_insert hi,Pi.smul_apply,smul_eq_mul,Spectral.branch]
    ring

theorem Positive.retained (hf : Positive n f) (hb : 2 ≤ b) (S : Finset ℕ) :
    Positive (n+S.card) (fun z => f z * ∏ i ∈ S, (1+Spectral.branch b z i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,← Nat.add_assoc]
    have h := (ih.mul (by norm_num : (0:ℝ) ≤ 1)).scale (maxRecip_pos hb i).le
    convert (ih.lift (Nat.le_succ _)).add h using 1
    funext z
    rw [prod_insert hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Spectral.branch]
    ring

theorem bare_pos (hb : 2 ≤ b) (hq : q ≤ b) (S : Finset ℕ) :
    Positive (b-q+S.card) (bare b q S) :=
  ((Positive.base (le_refl (b-q))).scale (fall_pos hq).le).retained hb S

theorem piece_pos (hb : 2 ≤ b) (hq : q ≤ b) (hU : U ⊆ tailCols b q) :
    Positive b (piece b q U) := by
  have h := (bare_pos hb hq (tailCols b q \ U)).branch hb U
  rw [Nat.add_assoc,card_sdiff_add_card_eq_card hU,card_tail hq,Nat.sub_add_cancel hq] at h
  exact h

theorem piece_empty (b q : ℕ) : piece b q ∅ = normalizedPoly b q (maxRecip b) := by
  funext z
  simp [piece,bare,normalizedPoly,branch]

theorem split_piece (hi : i ∈ tailCols b q) :
    normalizedPoly b q (maxRecip b) = bare b q ((tailCols b q).erase i) + piece b q {i} := by
  funext z
  rw [normalizedPoly,Pi.add_apply,piece,prod_singleton,sdiff_singleton_eq_erase,bare,
    ← prod_erase_mul _ _ hi]
  simp only [branch];ring

end OrdinaryLieb.Spectral
