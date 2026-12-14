module
public import OrdinaryLieb.SlotWeight

/-! Partial and complete trace of a permutation operator. The formula
uses the ordinary Jucys product for both signs. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

theorem close_block (D : Type) [Fintype D] [DecidableEq D] (ε : Bool)
    (m k : ℕ) (x : A (m+k)) :
    ∃ y : A m, (∀ i j : Words m D, ∑ a, signAct D ε x (Fin.append i a) (Fin.append j a) =
      signAct D ε y i j) ∧
      ∀ z : A m, reg (wt (cut m k) ε (Fintype.card D) * x * incl (cut m k) z) = reg (y*z) := by
  induction k with
  | zero =>
    refine ⟨x,?_,?_⟩
    · intro i j
      rw [Fintype.sum_unique,show ∀ i : Words m D, Fin.append i (default : Words 0 D) = i
        from fun i => funext fun t => Fin.append_left i _ t]
      exact congrArg (signAct D ε x i) (funext fun t => Fin.append_left j _ t)
    intro z
    simp [wt,jm_refl]
  | succ k ih =>
    obtain ⟨b,hb,gb⟩ := close_one D ε x
    obtain ⟨y,hy,gy⟩ := ih b
    refine ⟨y,?_,?_⟩
    · intro i j
      rw [sum_push,← hy]
      exact sum_congr rfl fun a _ => by simp only [Fin.append_snoc];exact hb _ _
    intro z
    have he := gb (incl (cut m k) z * wt (cut m k) ε (Fintype.card D))
    rw [map_mul nextAlg,← mul_assoc,reg_comm _ (nextAlg (wt _ _ _)),← mul_assoc,← mul_assoc,
      ← wt_step,← mul_assoc b,reg_comm _ (wt _ _ _),← mul_assoc] at he
    rw [← gy]
    simpa only [nextAlg,incl_comp] using he

theorem trace_sign (D : Type) [Fintype D] [DecidableEq D] (ε : Bool) (x : A n) :
    (signAct D ε x).trace = (reg (wt (Nat.zero_le n) ε (Fintype.card D)*x):ℂ) := by
  induction n with
  | zero =>
    rw [wt,Nat.sub_self,pow_zero,one_smul,jm_refl,one_mul]
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      have hg : g = 1 := Subsingleton.elim _ _
      change (signAct D ε (U g)).trace = (reg (U g):ℂ)
      rw [hg,signAct_U,sgn_one,one_smul,map_one,map_one,reg_one,trace_one]
      simp [Words]
    | add _ _ hx hy => rw [map_add,trace_add,map_add,hx,hy,Complex.ofReal_add]
    | smul _ _ hx => rw [map_smul,trace_smul,map_smul,hx,smul_eq_mul,Complex.ofReal_mul,
        Complex.real_smul]
  | succ n ih =>
    obtain ⟨y,hy,gy⟩ := close_one D ε x
    have he := gy (wt (Nat.zero_le n) ε (Fintype.card D))
    rw [reg_comm,← mul_assoc,← wt_step,reg_comm y] at he
    rw [trace, sum_push]
    simp only [diag_apply,hy]
    exact (ih y).trans (congrArg Complex.ofReal he.symm)

theorem trace_act (D : Type) [Fintype D] [DecidableEq D] (x : A n) :
    (act D x).trace = (reg (wt (Nat.zero_le n) false (Fintype.card D)*x):ℂ) := by
  rw [← signAct_false,trace_sign]

end OrdinaryLieb.Slots
