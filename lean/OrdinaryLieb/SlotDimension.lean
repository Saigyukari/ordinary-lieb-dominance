module
public import OrdinaryLieb.SlotTrace

/-! A direct trace proof of the dimension cutoff, also in its signed
version with rows and columns interchanged. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {μ : m.Partition} {ν : n.Partition} {b : ℕ}

def cellsWt (ε : Bool) (b : ℕ) (ν : n.Partition) :=
  ∏ i ∈ (ofPartition ν).cells, ((b:ℝ)-dir ε*(cellContent i:ℝ))

theorem wt_scalar (h : m ≤ n) (ε : Bool) (b : ℕ) (he : ofPartition μ ≤ ofPartition ν) :
    P ν * wt h ε b * incl h (P μ) =
    (∏ i ∈ skew μ ν, ((b:ℝ)-dir ε*(cellContent i:ℝ))) • (P ν * incl h (P μ)) := by
  rw [wt,mul_smul_comm,smul_mul_assoc,jm_scalar,smul_smul,← skew_card he,← prod_const,
    charPoly,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by cases ε <;> simp [dir,add_comm]

theorem wt_total (ν : n.Partition) (ε : Bool) (b : ℕ) :
    P ν * wt (Nat.zero_le n) ε b = cellsWt ε b ν • P ν := by
  have he (μ : Nat.Partition 0) : (ofPartition μ).cells = ∅ :=
    card_eq_zero.mp (card_ofPartition _)
  have hc (μ : Nat.Partition 0) : ofPartition μ ≤ ofPartition ν := by
    change (ofPartition μ).cells ⊆ _
    simp [he]
  have hh := sum_congr (s₁:=univ) rfl (fun μ _ => wt_scalar (Nat.zero_le n) ε b (hc μ))
  simpa only [skew,he,sdiff_empty,cellsWt,← smul_sum,← mul_sum,← map_sum,sum_P,map_one,mul_one]
    using hh

theorem wt_high (hh : height ν ≤ b) {i : ℕ × ℕ} (hi : i ∈ (ofPartition ν).cells) :
    0 < (b:ℝ) - dir false * (cellContent i:ℝ) := by
  have h : i.1 < b := (lt_colLen_zero_of_mem (μ:=ofPartition ν) hi).trans_le hh
  rw [cellContent_def]
  simp only [dir,Bool.false_eq_true,ite_false,neg_one_mul,Int.cast_sub,Int.cast_natCast]
  linarith [show (i.1:ℝ) < b by exact_mod_cast h, Nat.cast_nonneg (α:=ℝ) i.2]

theorem wt_narrow (hw : width ν ≤ b) : 0 < cellsWt true b ν := by
  refine prod_pos fun i hi => ?_
  have he : i.2 < b := (mem_iff_lt_rowLen.mp (show (i.1,i.2) ∈ ofPartition ν from hi)).trans_le
    (((ofPartition ν).rowLen_anti 0 _ (Nat.zero_le _)).trans hw)
  simp only [dir,ite_true,one_mul,cellContent_def,Int.cast_sub,Int.cast_natCast]
  linarith [show (i.2:ℝ) < b by exact_mod_cast he,Nat.cast_nonneg (α:=ℝ) i.1]

theorem wt_wide (hw : b < width ν) : cellsWt true b ν = 0 :=
  prod_eq_zero (show (0,b) ∈ ofPartition ν from mem_iff_lt_rowLen.mpr hw)
    (by simp [dir,cellContent_def])

theorem wt_tall (hh : b < height ν) : cellsWt false b ν = 0 :=
  prod_eq_zero (show (b,0) ∈ ofPartition ν from mem_iff_lt_colLen.mpr hh)
    (by simp [dir,cellContent_def])

theorem act_tall (hh : Fintype.card D < height ν) : act D (P ν) = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [← act_dag,dag_P,← map_mul,P_sq,trace_act,reg_comm,wt_total,wt_tall hh,zero_smul,map_zero,
    Complex.ofReal_zero]

end OrdinaryLieb.Slots
