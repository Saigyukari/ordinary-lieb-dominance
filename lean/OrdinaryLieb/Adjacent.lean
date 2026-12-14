module
public import OrdinaryLieb.Edges

/-! Adjacent exchange on two successive edges. The inverse content
difference follows from a commutation relation, including its nonvanishing. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def s (m : ℕ) : A (m+2) :=
  U (swap (Fin.last m).castSucc (Fin.last (m+1)))

@[simp] theorem s_dag (m : ℕ) : dag (s m) = s m := by rw [s,dag_U,swap_inv]

@[simp] theorem s_sq (m : ℕ) : s m * s m = 1 := by rw [s,← map_mul,swap_mul_self,map_one]

theorem Z_castSucc (i : Fin m) :
    Z i.castSucc = nextAlg (Z i) + T i.castSucc (Fin.last m) := by
  rw [Z,Fin.sum_univ_castSucc, Z,map_sum]
  simp only [nextAlg,incl_T]
  rfl

theorem s_J (m : ℕ) : s m * J (m+1) = nextAlg (J m) * s m + 1 := by
  have h : T (Fin.last m).castSucc (Fin.last (m+1)) = s m := T_swap (Fin.castSucc_ne_last _)
  change U _ * Z _ = _
  rw [U_Z,swap_apply_right, Z_castSucc,h]
  change (_ + s m) * s m = _
  rw [add_mul,s_sq]

theorem T_beyond (h : m ≤ n) (i j : Fin n) (hi : m ≤ i.val) (hj : m ≤ j.val)
    (x : A m) : Commute (T i j) (incl h x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change T i j * incl h (U g) = incl h (U g) * T i j
    rw [incl_U,U_T,extend_out h _ hi,extend_out h _ hj]
  | add _ _ hx hy => rw [map_add]; exact hx.add_right hy
  | smul _ _ hx => rw [map_smul]; exact hx.smul_right _

theorem s_comm (x : A m) : Commute (s m) (nextAlg (nextAlg x)) := by
  rw [nextAlg,nextAlg,incl_comp, s,← T_swap (Fin.castSucc_ne_last (Fin.last m))]
  exact T_beyond _ _ _ le_rfl (Nat.le_succ m) _

def D (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) : A (m+2) :=
  E ν μ * nextAlg (E ρ ν)

theorem D_proj (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    Proj (D ρ ν μ) :=
  (E_proj ν μ).mul ((E_proj ρ ν).map _) (E_comm _ _ _)

theorem D_eq (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    D ρ ν μ = P μ * nextAlg (E ρ ν) := by
  rw [D,E,mul_assoc,← map_mul,P_E]

theorem D_eq' (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    D ρ ν μ = E ν μ * nextAlg (nextAlg (P ρ)) := by
  rw [D_eq,E,map_mul,← mul_assoc]
  rfl

theorem reg_D (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    reg (D ρ ν μ) = pl μ * down μ ν * down ν ρ := by
  rw [D_eq,E,nextAlg,nextAlg,compress_P,tr_incl_P]

theorem D_ne {ρ : m.Partition} {ν : (m+1).Partition} {μ : (m+2).Partition}
    (h : ρ ∈ parents ν) (k : ν ∈ parents μ) : D ρ ν μ ≠ 0 := by
  intro he
  have e := reg_D ρ ν μ
  rw [he,map_zero,down_edge k,down_edge h] at e
  exact (mul_pos (mul_pos (pl_pos μ) (div_pos (pos ν) (pos μ))) (div_pos (pos ρ) (pos ν))).ne' e.symm

theorem D_J (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    J (m+1) * D ρ ν μ = c ν μ • D ρ ν μ := by
  rw [D,← mul_assoc,J_E,smul_mul_assoc]

theorem D_nextJ (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    D ρ ν μ * nextAlg (J m) = c ρ ν • D ρ ν μ := by
  rw [D,mul_assoc,← map_mul,E_J,map_smul,mul_smul_comm]

theorem axial (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    (c ν μ - c ρ ν) • (D ρ ν μ * s m * D ρ ν μ) = D ρ ν μ := by
  have h := congrArg (fun x => D ρ ν μ * x * D ρ ν μ) (s_J m)
  rw [mul_assoc,mul_assoc,D_J,mul_smul_comm,mul_smul_comm,← mul_assoc,
    mul_add,mul_one,add_mul,← mul_assoc,D_nextJ,smul_mul_assoc,smul_mul_assoc,
    (D_proj _ _ _).square] at h
  rw [sub_smul, h, add_sub_cancel_left]

theorem c_ne {ρ : m.Partition} {ν : (m+1).Partition} {μ : (m+2).Partition}
    (h : ρ ∈ parents ν) (k : ν ∈ parents μ) : c ν μ ≠ c ρ ν := by
  intro he
  have e := axial ρ ν μ
  rw [he,sub_self,zero_smul] at e
  exact D_ne h k e.symm

theorem adjacent (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    D ρ ν μ * s m * D ρ ν μ = (c ν μ - c ρ ν)⁻¹ • D ρ ν μ := by
  by_cases h : ρ ∈ parents ν
  · by_cases k : ν ∈ parents μ
    · exact (eq_inv_smul_iff₀ (sub_ne_zero.mpr (c_ne h k))).mpr (axial ρ ν μ)
    simp only [D,E_none k,zero_mul,smul_zero]
  simp only [D,E_none h,map_zero,mul_zero,zero_mul,smul_zero]

end OrdinaryLieb.Exchange
