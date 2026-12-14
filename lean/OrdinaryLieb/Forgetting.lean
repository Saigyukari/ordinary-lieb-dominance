module
public import OrdinaryLieb.Adjacent

/-! Forgetting the last label for the regular trace. The two copies of
the subgroup related by the adjacent swap have the expected intersection. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

theorem ext_last (g : SG m) : extend (Nat.le_succ m) g (Fin.last m) = Fin.last m :=
  extend_out _ _ le_rfl

theorem exists_parent_perm {g : SG (m+1)} (h : g (Fin.last m) = Fin.last m) :
    ∃ x : SG m, extend (Nat.le_succ m) x = g := by
  let p := fun i : Fin (m+1) => i.val < m
  have eq (i : Fin (m+1)) : p i ↔ i ≠ Fin.last m := by
    simp only [p,Ne,Fin.ext_iff,Fin.val_last]
    omega
  have he (i : Fin (m+1)) : p (g i) ↔ p i := by
    rw [eq,eq,← h,g.injective.ne_iff,h]
  let f := first (Nat.le_succ m)
  let x := f.symm.permCongr (g.subtypePerm he)
  refine ⟨x, Equiv.ext fun i => ?_⟩
  by_cases hi : p i
  · let j := f.symm ⟨i,hi⟩
    change extend _ _ (f j).val = g (f j).val
    rw [extend,Perm.extendDomainHom_apply, Perm.extendDomain_apply_image]
    change (f (f.symm (g.subtypePerm he (f j)))).val = _
    rw [f.apply_symm_apply]
    rfl
  have hu : i = Fin.last m := by simpa only [eq,not_not] using hi
  rw [hu,ext_last,h]

theorem reg_moving {g : SG (m+1)} (hg : g (Fin.last m) ≠ Fin.last m) (x : A m) :
    reg (nextAlg x * U g) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    change reg (nextAlg (U a) * U g) = 0
    rw [nextAlg,incl_U,← map_mul,reg_U,ite_eq_right]
    intro he
    have hx : g = extend (Nat.le_succ m) a⁻¹ := by
      rw [map_inv (extend _)]
      exact eq_inv_of_mul_eq_one_right he
    exact hg (by rw [hx,ext_last])
  | add _ _ hx hy => rw [map_add,add_mul,map_add,hx,hy,add_zero]
  | smul _ _ hx => rw [map_smul,smul_mul_assoc,map_smul,hx,smul_zero]

theorem reg_s (x : A (m+1)) : reg (nextAlg x * s m) = 0 :=
  reg_moving (by rw [swap_apply_right]; exact Fin.castSucc_ne_last _) x

theorem reg_contracted (ρ : m.Partition) (ν : (m+1).Partition) (x : A m) :
    reg (E ρ ν * nextAlg x) = up ρ ν * reg (P ρ * x) := by
  rw [E,mul_assoc,← map_mul,nextAlg,compress_P,balance,reg_P_mul]
  ring

theorem reg_two (ρ : m.Partition) (ν : (m+1).Partition) (x : A (m+1)) :
    reg (nextAlg (E ρ ν) * (s m * nextAlg x * s m)) =
    up ρ ν * reg (nextAlg (P ρ) * x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change reg (nextAlg (E ρ ν) * (s m * nextAlg (U g) * s m)) =
      up ρ ν * reg (nextAlg (P ρ) * U g)
    by_cases he : g (Fin.last m) = Fin.last m
    · obtain ⟨a,rfl⟩ := exists_parent_perm he
      have h : U (extend (Nat.le_succ m) a) = nextAlg (U a) := (incl_U _ _).symm
      rw [h, (s_comm _).eq,mul_assoc, s_sq,mul_one,← map_mul]
      rw [show reg (nextAlg (E ρ ν * nextAlg (U a))) = _ from reg_incl _ _,
        reg_contracted,← map_mul]
      rw [show reg (nextAlg (P ρ * U a)) = _ from reg_incl _ _]
    rw [reg_moving he, mul_zero,show nextAlg (U g) = U (extend (Nat.le_succ _) g) from incl_U _ _, s,← map_mul,← map_mul]
    apply reg_moving
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_right]
    intro hj
    have e := (swap _ (Fin.last (m+1))).injective (hj.trans
      (swap_apply_left (Fin.last m).castSucc _).symm)
    have he' := extend_in (Nat.le_succ (m+1)) g (Fin.last m)
    exact he (Fin.castLE_injective _ (he'.symm.trans e))
  | add _ _ hx hy => simp only [map_add,mul_add,add_mul,hx,hy]
  | smul _ _ hx =>
    simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_eq_mul,hx]
    rw [mul_left_comm]

theorem reg_two_edge (ρ : m.Partition) (ν : (m+1).Partition) :
    reg (nextAlg (E ρ ν) * (s m * nextAlg (E ρ ν) * s m)) =
      up ρ ν * reg (E ρ ν) := by
  rw [reg_two,next_E]

end OrdinaryLieb.Exchange
