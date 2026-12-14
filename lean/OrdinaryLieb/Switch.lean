module
public import OrdinaryLieb.Feedback

/-! How an adjacent swap transports a two-step projection. The
off-diagonal alternative can only interchange the two contents. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m : ℕ}
variable (ρ : m.Partition) (ν τ : (m+1).Partition) (μ : (m+2).Partition)

def lower (ρ : m.Partition) : A (m+2) := nextAlg (nextAlg (P ρ))

theorem E_lower : Commute (E ν μ) (lower ρ) := E_comm _ _ _
@[simp] theorem D_lower : D ρ ν μ * lower ρ = D ρ ν μ := by
  rw [D_eq',lower,mul_assoc,← map_mul,← map_mul,P_sq]

@[simp] theorem lower_D : lower ρ * D ρ ν μ = D ρ ν μ := by
  have h : D ρ ν μ = E ν μ * lower ρ := D_eq' _ _ _
  rw [h,← mul_assoc,← (E_lower ρ ν μ).eq,← h,D_lower]

@[simp] theorem D_P : D ρ ν μ * P μ = D ρ ν μ := by
  rw [← (P_comm _ _).eq,D_eq,← mul_assoc,P_sq]

@[simp] theorem P_D : P μ * D ρ ν μ = D ρ ν μ := by rw [(P_comm _ _).eq,D_P]

@[simp] theorem D_E : D ρ ν μ * E ν μ = D ρ ν μ := by
  rw [D,mul_assoc,← (E_comm ν μ (E ρ ν)).eq,← mul_assoc,E_sq]

@[simp] theorem E_D : E ν μ * D ρ ν μ = D ρ ν μ := by
  rw [D,← mul_assoc,E_sq]

theorem E_orth {ν τ : (m+1).Partition} (h : ν ≠ τ) : E ν μ * E τ μ = 0 := by
  rw [show E τ μ = P μ * nextAlg (P τ) from rfl,← mul_assoc,E_P,E,mul_assoc,← map_mul,P_orth h,map_zero,mul_zero]

theorem D_orth {ν τ : (m+1).Partition} (h : ν ≠ τ) : D ρ ν μ * D ρ τ μ = 0 := by
  rw [← D_E ρ ν μ,← E_D ρ τ μ,mul_assoc,← mul_assoc (E ν μ),E_orth μ h,zero_mul,mul_zero]

theorem sum_D_lower : ∑ τ ∈ parents μ, D ρ τ μ = P μ * lower ρ := by
  simp only [D_eq',← sum_mul,sum_parents]
  rfl

theorem J_s (m : ℕ) : J (m+1) * s m = s m * nextAlg (J m) + 1 := by
  have e := congrArg dag (s_J m)
  rw [dag_mul,s_dag,map_add,dag_mul,s_dag,dag_one,nextAlg,dag_incl,J,J,dag_Z,dag_Z] at e
  exact e

theorem D_top : D ρ ν μ * J (m+1) = c ν μ • D ρ ν μ := by
  have e := congrArg dag (D_J ρ ν μ)
  rw [dag_mul,(D_proj _ _ _).self,J,dag_Z,map_smul,(D_proj _ _ _).self] at e
  exact e

theorem D_bottom : nextAlg (J m) * D ρ ν μ = c ρ ν • D ρ ν μ := by
  have e := congrArg dag (D_nextJ ρ ν μ)
  rw [dag_mul,(D_proj _ _ _).self,nextAlg,dag_incl,J,dag_Z,map_smul,(D_proj _ _ _).self] at e
  exact e

theorem D_switch {ν τ : (m+1).Partition} (hne : τ ≠ ν) (h : c τ μ ≠ c ρ ν) :
    D ρ τ μ * s m * D ρ ν μ = 0 := by
  have e := congrArg (fun x => D ρ τ μ * x * D ρ ν μ) (J_s m)
  rw [← mul_assoc,D_top,smul_mul_assoc,smul_mul_assoc,mul_add,mul_one,
    add_mul,D_orth ρ μ hne,add_zero,mul_assoc (D ρ τ μ) (s m * nextAlg (J m)),mul_assoc (s m),D_bottom,
    mul_smul_comm,mul_smul_comm,← mul_assoc] at e
  exact (smul_eq_zero.mp (show (c τ μ - c ρ ν) • (D ρ τ μ * s m * D ρ ν μ) = 0 by
    rw [sub_smul,e,sub_self])).resolve_left (sub_ne_zero.mpr h)

def turn (ρ : m.Partition) (ν τ : (m+1).Partition) (μ : (m+2).Partition) :=
  D ρ τ μ * s m * D ρ ν μ * s m * D ρ τ μ

theorem turn_same : turn ρ ν ν μ = (K ρ ν μ)^2 • D ρ ν μ := by
  rw [turn,adjacent,smul_mul_assoc,smul_mul_assoc,adjacent,smul_smul,sq]
  rfl

theorem turn_none {ν τ : (m+1).Partition} (hne : τ ≠ ν) (h : c τ μ ≠ c ρ ν) :
    turn ρ ν τ μ = 0 := by rw [turn,D_switch ρ μ hne h,zero_mul,zero_mul]

theorem turn_sum : ∑ ν ∈ parents μ, turn ρ ν τ μ = D ρ τ μ := by
  simp only [turn,← sum_mul,← mul_sum,sum_D_lower]
  have h : Commute (s m) (lower ρ) := s_comm _
  rw [← mul_assoc,← (P_comm μ (D ρ τ μ * s m)).eq,← mul_assoc,P_D,
    mul_assoc _ (s m) (lower ρ),h.eq,← mul_assoc,D_lower,mul_assoc _ (s m) (s m),s_sq,mul_one,
    (D_proj _ _ _).square]


theorem turn_other {ν τ : (m+1).Partition} (hν : ν ∈ parents μ)
    (hτ : τ ∈ parents μ) (hne : τ ≠ ν) (he : c τ μ = c ρ ν) :
    turn ρ ν τ μ = (1 - K ρ ν μ ^ 2) • D ρ τ μ := by
  have e := turn_sum ρ τ μ
  rw [← sum_erase_add _ _ hτ,sum_eq_single_of_mem ν
    (mem_erase.mpr ⟨Ne.symm hne,hν⟩)] at e
  · have eq : c ρ τ = c ν μ := by
      unfold c at he ⊢
      linarith
    have hK : K ρ τ μ = -K ρ ν μ := by rw [K,K,he,eq,← neg_sub (c ν μ),inv_neg]
    rw [turn_same,hK,neg_sq] at e
    rw [sub_smul,one_smul,← eq_sub_iff_add_eq.mpr e]
  intro σ hσ hne'
  apply turn_none ρ μ (Ne.symm (mem_erase.mp hσ).1)
  intro hy
  have hc : c σ μ = c ν μ := by
    unfold c at hy he ⊢
    linarith
  exact hne' (c_left (mem_erase.mp hσ).2 hν (by unfold c at hc ⊢; linarith))

theorem turn_scalar {ν τ : (m+1).Partition} (hν : ν ∈ parents μ)
    (hτ : τ ∈ parents μ) : ∃ z : ℝ, turn ρ ν τ μ = z • D ρ τ μ := by
  by_cases he : τ = ν
  · subst τ
    exact ⟨_,turn_same _ _ _⟩
  by_cases ht : c τ μ = c ρ ν
  · exact ⟨_,turn_other ρ μ hν hτ he ht⟩
  exact ⟨0, by rw [zero_smul,turn_none ρ μ he ht]⟩

end OrdinaryLieb.Exchange
