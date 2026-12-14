module
public import OrdinaryLieb.PurePower

/-! On a filled rectangle every one-body number operator acts by the
width times the one-body trace. Only the right-hand child fits. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open YoungDiagram
variable {p b : ℕ} {Λ : n.Partition}

theorem right_child {ν : (n+1).Partition} (he : ofPartition Λ = rect b p)
    (hh : height ν ≤ b) (hv : ν ∈ children Λ) : c Λ ν = p := by
  obtain ⟨i,hi,hu⟩ := diagram_edge (mem_children.mp hv)
  have h : ∀ j, Exchange.col Λ j = if j < p then b else 0 := by
    intro j;rw [Exchange.col,he,colLen_rect]
  have ha := hi.atCol
  have hz : i=p := by
    by_contra heq
    rcases lt_or_gt_of_ne heq with hl|hl
    · rw [h,ite_eq_left hl] at ha
      have hh' := (col_anti ν (Nat.zero_le i)).trans hh
      omega
    · have hp := hi.away p hl.ne
      rw [h,ite_eq_right (by omega)] at hp
      have := col_anti ν hl.le
      omega
  rw [c_entry,hu,nextContent,h,hz]
  simp

theorem right_exchange (D : Type) [Fintype D] [DecidableEq D]
    (he : ofPartition Λ = rect (Fintype.card D) p) :
    act D (Exchange.J n * nextAlg (P Λ)) = (p:ℝ) • act D (nextAlg (P Λ)) := by
  rw [← sum_children,mul_sum,map_sum,map_sum,smul_sum]
  refine sum_congr rfl fun ν hv => ?_
  rw [J_E,map_smul]
  by_cases hv' : height ν ≤ Fintype.card D
  · rw [right_child he hv' hv]
  rw [E,map_mul,act_tall (lt_of_not_ge hv'),zero_mul,smul_zero,smul_zero]

theorem pad_next (x : A n) (v : D → ℂ) (y : Ket n D) :
    run (nextAlg x) (pad v y) = pad v (run x y) := by
  apply push_ext
  intro i a
  rw [run_next,pad_push]
  simp only [pad_push,run,mulVec,dotProduct,sum_mul,mul_assoc]

theorem number_rect (u v : D → ℂ) (he : ofPartition Λ = rect (Fintype.card D) p)
    {ψ : Ket n D} (hψ : run (P Λ) ψ = ψ) :
    number u v n *ᵥ ψ = ((p:ℂ)*ip u v) • ψ := by
  have hv : run (nextAlg (P Λ)) (pad v ψ) = pad v ψ := by rw [pad_next,hψ]
  have hx : run (Exchange.J n) (pad v ψ) = (p:ℝ) • pad v ψ := by
    conv_lhs => rw [← hv,← run_mul,run,right_exchange D he,smul_mulVec]
    rw [show act D (nextAlg (P Λ)) *ᵥ pad v ψ = _ from hv]
  rw [← br_J,hx,mul_smul,← br_pad]
  funext w
  simp only [br,Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_natCast,
    mul_sum,mul_left_comm _ (p:ℂ)]

theorem number_holes (u v : D → ℂ) {Λ : (m+k).Partition}
    (he : ofPartition Λ = rect (Fintype.card D) p)
    {ψ : Ket (m+k) D} (hψ : run (P Λ) ψ = ψ) :
    number u v k * curve ψ =
      ((p:ℂ)*ip u v) • curve ψ - curve ψ * (number u v m)ᵀ := by
  rw [eq_sub_iff_add_eq,number_curve,number_rect u v he hψ]
  rfl

end OrdinaryLieb.Slots
