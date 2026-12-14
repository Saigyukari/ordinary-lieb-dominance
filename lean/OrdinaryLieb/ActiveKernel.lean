module
public import OrdinaryLieb.ActiveWords

/-! The number operator acts only on active sites. The density on each such fiber is an honest vector state. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] {m k n b : ℕ}


open Sum Function YoungDiagram
def padLeft (E : Type) (u : D → ℂ) : D ⊕ E → ℂ := Sum.elim u (fun _ => 0)

omit [DecidableEq D] [DecidableEq E] in
theorem ip_padLeft (u v : D → ℂ) : ip (padLeft E u) (padLeft E v) = ip u v := by
  simp [ip_eq,Fintype.sum_sum_type,padLeft]

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem join_update (i : Words m D) (w : Words k E) (a : Fin m) (x : D) :
    update (joinWords i w) (a.castAdd k) (inl x) = joinWords (update i a x) w := by
  rw [joinWords,joinWords,update_left]
  congr 1
  funext j
  by_cases h : j=a
  · subst j;simp
  simp [h]

variable (u v : D → ℂ) (y : Ket (m+k) (D ⊕ E)) (w : Words k E)

theorem packed_number :
    packed (number (padLeft E u) (padLeft E v) (m+k) *ᵥ y) w =
      number u v m *ᵥ packed y w := by
  funext i
  rw [packed,number_at,Fin.sum_univ_add,number_at]
  have he : ∀ a : Fin k, padLeft E v (joinWords i w (a.natAdd m)) = 0 := by
    intro a;simp [joinWords,padLeft]
  simp only [he,zero_mul,sum_const_zero,add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sum_type]
  have ha : padLeft E v (joinWords i w (a.castAdd k)) = v (i a) := by
    simp [padLeft,joinWords]
  rw [ha]
  simp only [join_update,packed,padLeft,Sum.elim_inl,Sum.elim_inr,map_zero,zero_mul,
    sum_const_zero,add_zero]

theorem packed_step (t : ℝ) :
    packed (step (padLeft E u) (padLeft E v) (m+k) t *ᵥ y) w =
      step u v m t *ᵥ packed y w := by
  rw [step,step,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec,
    ip_padLeft,← packed_number]
  rfl

theorem packed_kernel (t : ℝ) (b : ℕ) :
    packed (kernel (padLeft E u) (padLeft E v) (m+k) t b *ᵥ y) w =
      kernel u v m t b *ᵥ packed y w := by
  induction b generalizing y with
  | zero => rw [kernel,kernel,one_mulVec,one_mulVec]
  | succ r ih => rw [kernel,kernel,← mulVec_mulVec,ih,packed_step,mulVec_mulVec]

theorem restrict_run (x : A m) (z : Ket m (D ⊕ E)) (i : Words m D) :
    run x (fun j => z (inl ∘ j)) i = run x z (inl ∘ i) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [run_U,run_U];rfl
  | add _ _ h₁ h₂ => rw [run_add,run_add,Pi.add_apply,Pi.add_apply,h₁,h₂]
  | smul _ _ h => rw [run_smul,run_smul,Pi.smul_apply,Pi.smul_apply,h]

theorem packed_off {ν : (m+k).Partition} (hy : run (P ν) y=y)
    (μ : m.Partition) (he : ¬ ofPartition μ ≤ ofPartition ν) :
    run (P μ) (packed y w) = 0 := by
  funext i
  change run (P μ) (fun j => atEnd y (inr ∘ w) (inl ∘ j)) i = _
  rw [restrict_run,atEnd_off hy _ _ he]
  rfl

end OrdinaryLieb.Slots
