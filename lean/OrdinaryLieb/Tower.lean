module
public import OrdinaryLieb.Idempotents

/-! The inclusions ℝ[S_m] ⊂ ℝ[S_n] with compatible initial labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {r m n : ℕ}

def first (h : m ≤ n) : Fin m ≃ {i : Fin n // i.val < m} where
  toFun i := ⟨i.castLE h, i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def extend (h : m ≤ n) : SG m →* SG n := Perm.extendDomainHom (first h)
def incl (h : m ≤ n) := induce (extend h)
abbrev nextAlg : A n →ₐ[ℝ] A (n+1) := incl (Nat.le_succ n)

@[simp] theorem extend_in (h : m ≤ n) (g : SG m) (i : Fin m) :
    extend h g (i.castLE h) = (g i).castLE h :=
  Perm.extendDomain_apply_image g (first h) i

theorem extend_out (h : m ≤ n) (g : SG m) {i : Fin n} (hi : m ≤ i.val) :
    extend h g i = i := Perm.extendDomain_apply_not_subtype g (first h) (not_lt.mpr hi)

theorem extend_lt (h : m ≤ n) (g : SG m) {i : Fin n} (hi : i.val < m) :
    (extend h g i).val < m := by
  let j : Fin m := ⟨_,hi⟩
  change (extend h g (j.castLE h)).val < m
  rw [extend_in]
  exact (g j).isLt

theorem extend_inj (h : m ≤ n) : Function.Injective (extend h) := by
  intro g k he
  ext i
  have e := DFunLike.congr_fun he (i.castLE h)
  rw [extend_in,extend_in] at e
  exact congrArg Fin.val (Fin.castLE_injective h e)

theorem extend_comp (h : m ≤ n) (k : r ≤ m) (g : SG r) :
    extend h (extend k g) = extend (k.trans h) g := by
  apply Equiv.ext
  intro i
  by_cases hi : i.val < r
  · let j : Fin r := ⟨_,hi⟩
    change extend h (extend k g) ((j.castLE k).castLE h) =
      extend (k.trans h) g (j.castLE (k.trans h))
    rw [extend_in,extend_in,extend_in]
    rfl
  rw [extend_out (k.trans h) g (not_lt.mp hi)]
  by_cases him : i.val < m
  · let j : Fin m := ⟨_,him⟩
    change extend h _ (j.castLE h) = j.castLE h
    rw [extend_in,extend_out k g (not_lt.mp hi : r ≤ j.val)]
  exact extend_out h _ (not_lt.mp him)

@[simp] theorem extend_refl (g : SG n) : extend le_rfl g = g :=
  Equiv.ext fun i => extend_in le_rfl g i

@[simp] theorem extend_cycle (h : m ≤ n) (g : SG m) :
    (extend h g).cycleType = g.cycleType := Perm.cycleType_extendDomain (first h)

theorem extend_swap (h : m ≤ n) (i j : Fin m) :
    extend h (swap i j) = swap (i.castLE h) (j.castLE h) := by
  apply Equiv.ext
  intro k
  by_cases hk : k.val < m
  · let l : Fin m := ⟨_,hk⟩
    change extend h (swap i j) (l.castLE h) = swap _ _ (l.castLE h)
    rw [extend_in,swap_apply_def,swap_apply_def]
    simp only [(Fin.castLE_injective h).eq_iff, apply_ite (Fin.castLE h)]
  rw [extend_out h _ (not_lt.mp hk)]
  symm
  apply swap_apply_of_ne_of_ne <;> intro e <;> apply hk <;> rw [e]
  · exact i.isLt
  · exact j.isLt

@[simp] theorem incl_U (h : m ≤ n) (g : SG m) : incl h (U g) = U (extend h g) :=
  induce_U _ _

@[simp] theorem incl_comp (h : m ≤ n) (k : r ≤ m) (x : A r) :
    incl h (incl k x) = incl (k.trans h) x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change incl h (incl k (U g)) = incl (k.trans h) (U g)
    rw [incl_U,incl_U,extend_comp,incl_U]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x hx => rw [map_smul,map_smul,map_smul,hx]

@[simp] theorem incl_refl (x : A n) : incl le_rfl x = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => change incl le_rfl (U g) = U g; rw [incl_U,extend_refl]
  | add x y hx hy => rw [map_add,hx,hy]
  | smul a x hx => rw [map_smul,hx]

@[simp] theorem dag_incl (h : m ≤ n) (x : A m) : dag (incl h x) = incl h (dag x) :=
  dag_induce _ _

@[simp] theorem reg_incl (h : m ≤ n) (x : A m) : reg (incl h x) = reg x :=
  reg_induce _ (extend_inj h) _

theorem tr_incl (h : m ≤ n) (μ : n.Partition) (x : A m) :
    tr μ (incl h x) = ∑ ν : m.Partition, down μ ν * tr ν x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change tr μ (incl h (U g)) = ∑ ν : m.Partition, down μ ν * tr ν (U g)
    rw [incl_U,tr_U,extend_cycle]
    simp_rw [tr_U]
    exact (eval_down_mode h μ (cycle_mem_modes g)).symm
  | add x y hx hy => simp only [map_add,hx,hy,mul_add,sum_add_distrib]
  | smul a x hx =>
    simp only [map_smul,hx,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] theorem tr_incl_P (h : m ≤ n) (μ : n.Partition) (ν : m.Partition) :
    tr μ (incl h (P ν)) = down μ ν := by
  rw [tr_incl h]
  simp [tr_P]

theorem branch_proj (h : m ≤ n) (μ : n.Partition) (ν : m.Partition) :
    Proj (P μ * incl h (P ν)) :=
  (P_proj μ).mul ((P_proj ν).map (extend h)) (P_comm _ _)

theorem no_path (h : m ≤ n) (μ : n.Partition) (ν : m.Partition) (hz : paths ν μ = 0) :
    P μ * incl h (P ν) = 0 := by
  apply (branch_proj h μ ν).zero
  rw [reg_P_mul,tr_incl_P,down,hz,Nat.cast_zero,mul_zero,zero_div,mul_zero]

end OrdinaryLieb.Exchange
