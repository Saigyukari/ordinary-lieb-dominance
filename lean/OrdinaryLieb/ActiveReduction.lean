module
public import OrdinaryLieb.FiberTest

/-! From scalar certificates on all possible active types to the first-row test on a product with inactive sites. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] {m k n b : ℕ}


open Spectral YoungDiagram
variable {s : ℕ}

theorem norm_shapes (y : Ket n D) (V : Fin b → D → ℂ) (t : ℝ) :
    ∑ ν : n.Partition, normTest (run (P ν) y) (built V) t = normTest y (built V) t := by
  simp only [normTest,← sum_div]
  congr 1
  apply mul_left_cancel₀ (show (-1:ℝ)^b ≠ 0 by simp)
  have he (x : Ket n D) : (-1:ℝ)^b * expected x (built V) t =
      raw b (B x V) (b-1-t) := by rw [raw_B,sub_sub_cancel]
  simp only [mul_sum,he,raw]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum,B_shapes]

def AllTypes (b s : ℕ) :=
  ∀ {m : ℕ} (μ : m.Partition), height μ ≤ s → width μ ≤ b → Certificate b ((s:ℝ)-1) μ

theorem AllTypes.front (h : AllTypes b s) (hs : s < b) {ν : (m+k).Partition}
    (hh : height ν ≤ s) (hw : width ν ≤ b)
    {y : Ket (m+k) (Fin b ⊕ E)} (hy : run (P ν) y=y) (V : Fin b → Fin b → ℂ) :
    partTest V y (Slots.front m k) b ≤ partTest V y (Slots.front m k) (-(s:ℝ)) := by
  rw [partTest_front,partTest_front]
  refine sum_le_sum fun w _ => ?_
  rw [← norm_shapes,← norm_shapes (packed y w) _ (-(s:ℝ))]
  refine sum_le_sum fun μ _ => ?_
  by_cases hi : ofPartition μ ≤ ofPartition ν
  · have hm := (col_le_iff.mp hi 0).trans hh
    have hb : width μ ≤ b := (le_iff_forall_rowLen_le.mp hi 0).trans hw
    exact test_from_certificate (h μ hm hb) (by rw [← run_mul,P_sq]) (hm.trans_lt hs) hb V
  rw [packed_off y w hy μ hi]
  simp [normTest,expected,show ∀ x : Ket b (Fin b), tens (0:Ket m (Fin b)) x = 0 by
    intro x;funext i;simp [tens],ip_zero_left]

theorem AllTypes.global (h : AllTypes b s) (hs : s < b) {ν : n.Partition}
    (hh : height ν ≤ s) (hw : width ν ≤ b)
    {y : Ket n (Fin b ⊕ E)} (hy : run (P ν) y=y) (V : Fin b → Fin b → ℂ) :
    normTest y (built (padLeft E ∘ V)) b ≤ normTest y (built (padLeft E ∘ V)) (-(s:ℝ)) := by
  rw [← partTest_sum,← partTest_sum V y (-(s:ℝ))]
  refine sum_le_sum fun S _ => ?_
  have hu : S.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨m,k,hn,hc⟩ : ∃ m k, n=m+k ∧ S.card=m := ⟨_,n-S.card,(Nat.add_sub_of_le hu).symm,rfl⟩
  subst n
  have ha : S.card = (Slots.front m k).card := by
    rw [Slots.front,card_map,card_univ,Fintype.card_fin,hc]
  obtain ⟨g,hg⟩ := perms_move ha
  have he := h.front hs hh hw (orbit_type hy g) V
  rw [← hg,partTest_move,partTest_move] at he
  exact he

end OrdinaryLieb.Slots
