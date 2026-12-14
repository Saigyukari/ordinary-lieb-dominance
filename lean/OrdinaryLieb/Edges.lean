module
public import OrdinaryLieb.Jucys

/-! The marked exchange field on a branching edge, including the
vanishing of impossible edges. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {m n : ℕ}

def E (ν : m.Partition) (μ : (m+1).Partition) : A (m+1) := P μ * nextAlg (P ν)
def c (ν : m.Partition) (μ : (m+1).Partition) : ℝ :=
  (contentSum μ : ℝ) - contentSum ν

abbrev J (m : ℕ) := Z (Fin.last m)

theorem J_diff (m : ℕ) : J m = C (m+1) - nextAlg (C m) := by
  rw [C_step,add_sub_cancel_left]

theorem J_comm (x : A m) : Commute (J m) (nextAlg x) := by
  rw [J_diff]
  exact (C_comm _ _).sub_left ((C_comm m x).map nextAlg)

theorem E_proj (ν : m.Partition) (μ : (m+1).Partition) : Proj (E ν μ) :=
  branch_proj _ _ _

@[simp] theorem dag_E (ν : m.Partition) (μ : (m+1).Partition) : dag (E ν μ) = E ν μ :=
  (E_proj _ _).self

@[simp] theorem E_sq (ν : m.Partition) (μ : (m+1).Partition) : E ν μ * E ν μ = E ν μ :=
  (E_proj _ _).square

theorem E_none {ν : m.Partition} {μ : (m+1).Partition} (hn : ν ∉ parents μ) :
    E ν μ = 0 := no_path _ μ ν (by rw [paths_one,ite_eq_right hn])

theorem reg_E (ν : m.Partition) (μ : (m+1).Partition) : reg (E ν μ) = pl μ * down μ ν := by
  rw [E,nextAlg,reg_P_mul,tr_incl_P]

theorem down_edge {ν : m.Partition} {μ : (m+1).Partition} (h : ν ∈ parents μ) :
    down μ ν = (degree ν : ℝ) / degree μ := by
  rw [down,paths_one,ite_eq_left h,Nat.cast_one,mul_one]

theorem up_edge {ν : m.Partition} {μ : (m+1).Partition} (h : ν ∈ parents μ) :
    up ν μ = (degree μ : ℝ) / ((m+1:ℝ) * degree ν) := by
  have h' : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [up,paths_one,ite_eq_left h,Nat.cast_one,mul_one,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem reg_E_pos {ν : m.Partition} {μ : (m+1).Partition} (h : ν ∈ parents μ) :
    0 < reg (E ν μ) := by
  rw [reg_E,down_edge h]
  exact mul_pos (pl_pos μ) (div_pos (pos ν) (pos μ))

theorem c_eq {ν : m.Partition} {μ : (m+1).Partition} {b : ℕ × ℕ}
    (hb : (ofPartition μ).IsCorner b) (he : (ofPartition μ).erase b = ofPartition ν) :
    c ν μ = (cellContent b : ℝ) := by
  rw [c,contentSum,contentSum,← he, hb.cells_erase, sum_erase_eq_sub hb.mem,Int.cast_sub]
  ring

theorem has_content {ν : m.Partition} {μ : (m+1).Partition} (h : ν ∈ parents μ) :
    ∃ b, (ofPartition μ).IsCorner b ∧ (ofPartition μ).erase b = ofPartition ν ∧
      c ν μ = (cellContent b : ℝ) := by
  obtain ⟨b,hb,he⟩ := corner h
  exact ⟨b,hb,he,c_eq hb he⟩

theorem E_J (ν : m.Partition) (μ : (m+1).Partition) :
    E ν μ * J m = c ν μ • E ν μ := by
  rw [J_diff, mul_sub,E,mul_assoc, ← (C_comm _ _).eq,← mul_assoc,P_C,smul_mul_assoc,
    mul_assoc (P μ), ← map_mul, P_C,map_smul,mul_smul_comm,c,sub_smul]

theorem J_E (ν : m.Partition) (μ : (m+1).Partition) :
    J m * E ν μ = c ν μ • E ν μ := by
  have h := congrArg dag (E_J ν μ)
  rw [dag_mul,dag_E,map_smul,dag_E] at h
  exact (show dag (J m) = J m from dag_Z _) ▸ h

theorem E_comm (ν : m.Partition) (μ : (m+1).Partition) (x : A m) :
    Commute (E ν μ) (nextAlg x) :=
  (P_comm _ _).mul_left ((P_comm ν x).map nextAlg)

@[simp] theorem P_E (ν : m.Partition) (μ : (m+1).Partition) :
    P μ * E ν μ = E ν μ := by rw [E,← mul_assoc,P_sq]

@[simp] theorem E_P (ν : m.Partition) (μ : (m+1).Partition) :
    E ν μ * P μ = E ν μ := by rw [← (P_comm μ _).eq,P_E]

@[simp] theorem E_next (ν : m.Partition) (μ : (m+1).Partition) :
    E ν μ * nextAlg (P ν) = E ν μ := by rw [E,mul_assoc,← map_mul,P_sq]

@[simp] theorem next_E (ν : m.Partition) (μ : (m+1).Partition) :
    nextAlg (P ν) * E ν μ = E ν μ := by rw [← (E_comm ν μ _).eq,E_next]

theorem sum_parents (μ : (m+1).Partition) : ∑ ν ∈ parents μ, E ν μ = P μ := by
  rw [sum_subset (subset_univ _) (fun _ _ hn => E_none hn)]
  simp only [E, ← mul_sum, ← map_sum,sum_P,map_one,mul_one]

theorem sum_children (ν : m.Partition) :
    ∑ μ ∈ children ν, E ν μ = nextAlg (P ν) := by
  rw [sum_subset (subset_univ _) (fun _ _ hn => E_none
    (fun hp => hn (mem_children.mpr (mem_parents.mp hp))))]
  simp only [E, ← sum_mul,sum_P,one_mul]

theorem sum_edges (m : ℕ) :
    ∑ μ : (m+1).Partition, ∑ ν ∈ parents μ, E ν μ = 1 := by
  simp_rw [sum_parents,sum_P]

theorem J_expand (m : ℕ) :
    J m = ∑ μ : (m+1).Partition, ∑ ν ∈ parents μ, c ν μ • E ν μ := by
  simp_rw [← E_J,← sum_mul,sum_edges,one_mul]

theorem scalar_field (μ : (m+1).Partition) (a : ℝ)
    (h : ∀ ν ∈ parents μ, c ν μ = a) (i : Fin (m+1)) : P μ * Z i = a • P μ := by
  suffices he : P μ * J m = a • P μ by
    let g := swap (Fin.last m) i
    have hg : g (Fin.last m) = i := swap_apply_left _ _
    have e : U g * (P μ * J m) * U g⁻¹ = P μ * Z i := by
      rw [← mul_assoc,← (P_comm μ _).eq,mul_assoc (P μ), J, U_Z,hg,mul_assoc,mul_assoc,
        ← map_mul,mul_inv_cancel,map_one,mul_one]
    rw [← e,he,mul_smul_comm,smul_mul_assoc,← (P_comm μ _).eq,mul_assoc,← map_mul,
      mul_inv_cancel,map_one,mul_one]
  rw [← sum_parents μ,sum_mul,smul_sum]
  exact sum_congr rfl fun ν hν => by rw [E_J,h ν hν]

end OrdinaryLieb.Exchange
