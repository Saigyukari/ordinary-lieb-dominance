module
public import OrdinaryLieb.Slots

/-! Concatenation, partial inner products and permutation of a block. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

def tens (u : Ket m D) (v : Ket k D) : Ket (m+k) D :=
  fun i => u (i ∘ Fin.castAdd k) * v (i ∘ Fin.natAdd m)
theorem tens_app (u : Ket m D) (v : Ket k D) (i : Words m D) (j : Words k D) :
    tens u v (Fin.append i j) = u i * v j := by
  have hl : Fin.append i j ∘ Fin.castAdd k = i := funext (Fin.append_left i j)
  have hr : Fin.append i j ∘ Fin.natAdd m = j := funext (Fin.append_right i j)
  rw [tens,hl,hr]

theorem app_ext {α : Type*} {u v : Words (m+k) D → α}
    (h : ∀ i j, u (Fin.append i j) = v (Fin.append i j)) : u = v := by
  funext w
  obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendEquiv (α:=D) m k).surjective w
  exact h i j
variable [Fintype D]
theorem sum_split_words {M : Type*} [AddCommMonoid M] (f : Words (m+k) D → M) :
    ∑ i, f i = ∑ i : Words m D, ∑ j : Words k D, f (Fin.append i j) := by
  rw [← (Fin.appendEquiv m k).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem ip_tens (u w : Ket m D) (v z : Ket k D) :
    ip (tens u v) (tens w z) = ip u w * ip v z := by
  simp only [ip_eq,sum_split_words (m:=m) (k:=k),tens_app,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
theorem energy_tens (u : Ket m D) (v : Ket k D) :
    energy (tens u v) = energy u * energy v := by
  apply Complex.ofReal_injective
  rw [← ip_self,ip_tens,ip_self,ip_self,Complex.ofReal_mul]

def contract (v : Ket k D) (w : Ket (m+k) D) : Ket m D :=
  fun i => ip v (fun j => w (Fin.append i j))

theorem contract_eq (v : Ket k D) (w : Ket (m+k) D) (i : Words m D) :
    contract v w i = ∑ j, conj (v j) * w (Fin.append i j) := rfl

theorem ip_contract (u : Ket m D) (v : Ket k D) (w : Ket (m+k) D) :
    ip u (contract v w) = ip (tens u v) w := by
  simp only [ip_eq,contract_eq,sum_split_words (m:=m) (k:=k),tens_app,map_mul,mul_sum,mul_assoc]

omit [Fintype D] in
theorem app_extend (g : SG m) (i : Words m D) (j : Words k D) :
    Fin.append i j ∘ extend (cut m k) g = Fin.append (i ∘ g) j := by
  funext p
  induction p using Fin.addCases with
  | left p =>
    have he : extend (cut m k) g (p.castAdd k) = (g p).castAdd k := extend_in _ _ _
    rw [Function.comp_apply,he,Fin.append_left,Fin.append_left];rfl
  | right p =>
    rw [Function.comp_apply,extend_out _ _ (by simp),Fin.append_right,Fin.append_right]

omit [Fintype D] in
theorem app_after (g : SG k) (i : Words m D) (j : Words k D) :
    Fin.append i j ∘ after m k g = Fin.append i (j ∘ g) := by
  funext p
  induction p using Fin.addCases with
  | left p => rw [Function.comp_apply,after_out,Fin.append_left,Fin.append_left]
  | right p => rw [Function.comp_apply,after_in,Fin.append_right,Fin.append_right];rfl

variable [DecidableEq D]
theorem run_incl (x : A m) (w : Ket (m+k) D) (i : Words m D) (j : Words k D) :
    run (incl (cut m k) x) w (Fin.append i j) =
    run x (fun a => w (Fin.append a j)) i := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [show MonoidAlgebra.of ℝ _ g = U g from rfl,incl_U,run_U,app_extend,run_U]
  | add _ _ hx hy => rw [map_add,run_add,run_add,Pi.add_apply,Pi.add_apply,hx,hy]
  | smul _ _ hx => rw [map_smul,run_smul,run_smul,Pi.smul_apply,Pi.smul_apply,hx]

theorem run_after (x : A k) (w : Ket (m+k) D) (i : Words m D) (j : Words k D) :
    run (induce (after m k) x) w (Fin.append i j) =
    run x (fun a => w (Fin.append i a)) j := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [show MonoidAlgebra.of ℝ _ g = U g from rfl,induce_U,run_U,app_after,run_U]
  | add _ _ hx hy => rw [map_add,run_add,run_add,Pi.add_apply,Pi.add_apply,hx,hy]
  | smul _ _ hx => rw [map_smul,run_smul,run_smul,Pi.smul_apply,Pi.smul_apply,hx]

theorem run_tens (x : A m) (u : Ket m D) (v : Ket k D) :
    run (incl (cut m k) x) (tens u v) = tens (run x u) v := by
  apply app_ext
  intro i j
  rw [run_incl,tens_app]
  simp only [tens_app,run,mulVec,dotProduct,sum_mul,mul_assoc]

theorem run_tens' (x : A k) (u : Ket m D) (v : Ket k D) :
    run (induce (after m k) x) (tens u v) = tens u (run x v) := by
  apply app_ext
  intro i j
  rw [run_after,tens_app]
  simp only [tens_app,run,mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem contract_incl (x : A m) (v : Ket k D) (w : Ket (m+k) D) :
    contract v (run (incl (cut m k) x) w) = run x (contract v w) := by
  funext i
  simp only [contract_eq,run_incl]
  simp only [run,mulVec,dotProduct,contract_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact mul_left_comm _ _ _

end OrdinaryLieb.Slots
