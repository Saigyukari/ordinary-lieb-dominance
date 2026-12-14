module
public import OrdinaryLieb.Forgetting

/-! Two moments of the inverse axial distance for the Plancherel step,
obtained by taking regular traces before and after the adjacent swap. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m : ℕ}

def K (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) : ℝ :=
  (c ν μ - c ρ ν)⁻¹

def ell (ρ : m.Partition) (ν : (m+1).Partition) : ℝ := (m+1:ℝ) * down ν ρ

theorem ell_inv {ρ : m.Partition} {ν : (m+1).Partition} (h : ρ ∈ parents ν) :
    ell ρ ν * up ρ ν = 1 := by
  have hd := (pos ρ).ne'
  have hd' := (pos ν).ne'
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  rw [ell,down_edge h,up_edge h]
  field_simp

theorem ell_pos {ρ : m.Partition} {ν : (m+1).Partition} (h : ρ ∈ parents ν) :
    0 < ell ρ ν := by
  rw [ell,down_edge h]
  exact mul_pos (by positivity) (div_pos (pos ρ) (pos ν))

theorem reg_D_up (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    reg (D ρ ν μ) = reg (E ρ ν) * up ν μ := by
  rw [reg_D,balance,reg_E]
  ring

theorem D_s (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    reg (D ρ ν μ * s m) = K ρ ν μ * reg (D ρ ν μ) := by
  rw [← reg_sandwich (D_proj ρ ν μ),adjacent,map_smul,smul_eq_mul]
  rfl

theorem sum_D (ρ : m.Partition) (ν : (m+1).Partition) :
    ∑ μ ∈ children ν, D ρ ν μ = nextAlg (E ρ ν) := by
  simp only [D, ← sum_mul, sum_children,← map_mul,P_E]

theorem sandwich_E (ρ : m.Partition) (ν : (m+1).Partition) :
    nextAlg (E ρ ν) * s m * nextAlg (E ρ ν) =
    ∑ μ ∈ children ν, K ρ ν μ • D ρ ν μ := by
  conv_lhs => lhs; lhs; rw [← sum_D ρ ν]
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro μ _
  rw [K,← adjacent]
  have he : D ρ ν μ * s m * P μ = D ρ ν μ * s m := by
    rw [← (P_comm μ _).eq,← mul_assoc,D_eq,← mul_assoc,P_sq]
  conv_rhs => rhs; rw [D_eq]
  rw [← mul_assoc _ (P μ),he]

theorem K_mean {ρ : m.Partition} {ν : (m+1).Partition} (h : ρ ∈ parents ν) :
    ∑ μ ∈ children ν, up ν μ * K ρ ν μ = 0 := by
  have e := reg_s (E ρ ν)
  rw [← sum_D, sum_mul, map_sum] at e
  simp_rw [D_s,reg_D_up,mul_left_comm _ (reg (E ρ ν)),mul_comm (K ρ ν _)] at e
  rw [← mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_left (reg_E_pos h).ne'

theorem K_second {ρ : m.Partition} {ν : (m+1).Partition} (h : ρ ∈ parents ν) :
    ∑ μ ∈ children ν, up ν μ * K ρ ν μ ^ 2 = up ρ ν := by
  apply mul_right_cancel₀ (reg_E_pos h).ne'
  rw [← reg_two_edge,← mul_assoc,← mul_assoc,sandwich_E,sum_mul,sum_mul,map_sum]
  apply sum_congr rfl
  intro μ _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,D_s,reg_D_up]
  ring

theorem K_second_unit {ρ : m.Partition} {ν : (m+1).Partition} (h : ρ ∈ parents ν) :
    ell ρ ν * ∑ μ ∈ children ν, up ν μ * K ρ ν μ^2 = 1 := by
  rw [K_second h,ell_inv h]

end OrdinaryLieb.Exchange
