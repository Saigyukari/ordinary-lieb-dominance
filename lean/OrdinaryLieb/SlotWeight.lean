module
public import OrdinaryLieb.SlotErase

/-! Signed and unsigned weights for closing the last strand in a permutation. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

def signAct (D : Type) [Fintype D] [DecidableEq D] (ε : Bool) {n : ℕ} : A n →ₗ[ℝ] Mat n D :=
  integrate (fun g => sgn ε g • act D (U g))

theorem signAct_U (ε : Bool) (g : SG n) : signAct D ε (U g) = sgn ε g • act D (U g) :=
  integrate_U _ _

theorem signAct_false (x : A n) : signAct D false x = act D x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact (show signAct D false (U g) = act D (U g) by rw [signAct_U,show sgn false g=1 from rfl,one_smul])
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ hx => rw [map_smul,map_smul,hx]

def dir (ε : Bool) : ℝ := if ε then 1 else -1
def wt (h : m ≤ n) (ε : Bool) (d : ℝ) := (dir ε)^(n-m) • jm h (dir ε*d)
def capOne (ε : Bool) (d : ℝ) (n : ℕ) : A (n+1) := d • (1:A (n+1)) - dir ε • Exchange.J n

theorem wt_step (h : m ≤ n) (ε : Bool) (d : ℝ) :
    wt (h.trans (Nat.le_succ n)) ε d = nextAlg (wt h ε d)*capOne ε d n := by
  have he : dir ε * (dir ε*d)=d := by cases ε <;> simp [dir]
  have hc := ((Commute.smul_left (Commute.one_left (nextAlg (jm h (dir ε*d)))) (dir ε*d)).sub_left
    (J_comm _)).eq
  rw [wt,wt,show n+1-m=n-m+1 by omega,pow_succ,jm_last h,hc,map_smul,mul_smul,
    ← mul_smul_comm,smul_sub,smul_smul,he,smul_mul_assoc,capOne]

theorem wt_fixed (h : m ≤ n) (ε : Bool) (d : ℝ) :
    Fixed h (wt h ε d) := fun _ => (jm_fixed _ _ _).smul_left _

theorem reg_jump (i : Fin n) (x : A n) : reg (U (jump i) * nextAlg x) = 0 := by
  rw [reg_comm]
  exact reg_moving (by simp only [jump_last,Fin.castSucc_ne_last,ne_eq,not_false_eq_true]) _

theorem reg_cap (ε : Bool) (d : ℝ) (x : A n) :
    reg (capOne ε d n * nextAlg x) = d * reg x := by
  simp only [capOne,J_jumps,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,sum_mul,map_sum,
    reg_jump,sum_const_zero,mul_zero,sub_zero,nextAlg,reg_incl,smul_eq_mul]

theorem reg_cap_jump (ε : Bool) (d : ℝ) (i : Fin n) (x : A n) :
    reg (capOne ε d n * (U (jump i) * nextAlg x)) = -dir ε * reg x := by
  rw [capOne,J_jumps,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,reg_jump,smul_zero,
    smul_mul_assoc,sum_mul,map_smul,map_sum,sum_eq_single i]
  · rw [← mul_assoc,← map_mul,jump_sq,map_one,one_mul,nextAlg,reg_incl,zero_sub,neg_mul,
      smul_eq_mul]
  · intro j _ hn
    rw [← mul_assoc,← map_mul,reg_comm]
    apply reg_moving
    rw [Perm.mul_apply,jump_last,jump,swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
      (Fin.castSucc_injective _ |>.ne hn.symm)]
    exact Fin.castSucc_ne_last _
  simp


theorem close_one (D : Type) [Fintype D] [DecidableEq D] (ε : Bool) (x : A (n+1)) :
    ∃ y : A n, (∀ i j : Words n D, ∑ a, signAct D ε x (push i a) (push j a) =
      signAct D ε y i j) ∧
      ∀ z : A n, reg (capOne ε (Fintype.card D) n * x * nextAlg z) = reg (y*z) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change ∃ y : A n, (∀ i j : Words n D, ∑ a, signAct D ε (U g) (push i a) (push j a) =
      signAct D ε y i j) ∧ _
    rcases perm_cases g with ⟨a,rfl⟩|⟨i,a,rfl⟩
    · refine ⟨(Fintype.card D : ℝ) • U a,?_,?_⟩
      · intro i j
        simp only [signAct_U,sgn_extend,Matrix.smul_apply,← smul_sum,map_smul]
        have h := ptr_fixed a i j
        rw [nextAlg,incl_U] at h
        rw [h]
        simp [Complex.real_smul,mul_left_comm]
      · intro z
        rw [← incl_U,mul_assoc,← map_mul,smul_mul_assoc,map_smul]
        exact reg_cap _ _ _
    · refine ⟨-dir ε • U a,?_,?_⟩
      · intro j l
        have hs : sgn ε (jump i) = -dir ε := by
          cases ε <;> simp [dir,jump,sgn,Perm.sign_swap (Fin.castSucc_ne_last i).symm]
        simp only [signAct_U,sgn_mul,sgn_extend,hs,Matrix.smul_apply,← smul_sum,map_smul]
        have h := ptr_jump a j l i
        rw [nextAlg,incl_U,← map_mul] at h
        rw [h,mul_smul]
      · intro z
        rw [map_mul Exchange.U,← incl_U,mul_assoc,mul_assoc,← map_mul,smul_mul_assoc,map_smul]
        exact reg_cap_jump _ _ _ _
  | add _ _ hx hy =>
    obtain ⟨u,hu,gu⟩ := hx
    obtain ⟨v,hv,gv⟩ := hy
    exact ⟨u+v,fun i j => by simp only [map_add,Matrix.add_apply,sum_add_distrib,hu,hv],
      fun z => by rw [mul_add,add_mul,add_mul,map_add,map_add,gu,gv]⟩
  | smul r _ hx =>
    obtain ⟨u,hu,gu⟩ := hx
    exact ⟨r • u,fun i j => by simp only [map_smul,Matrix.smul_apply,← smul_sum,hu],
      fun z => by rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,gu]⟩

end OrdinaryLieb.Slots
