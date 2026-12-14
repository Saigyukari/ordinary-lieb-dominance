module
public import OrdinaryLieb.Switch

/-! Trace the switched path against an observable invariant on all but
the newest label. The trace only sees diagonal blocks at the intervening level. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def switchOp (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :=
  s m * D ρ ν μ * s m

theorem turn_eq (ρ : m.Partition) (ν τ : (m+1).Partition) (μ : (m+2).Partition) :
    turn ρ ν τ μ = D ρ τ μ * switchOp ρ ν μ * nextAlg (P τ) := by
  have h : Commute (s m) (lower ρ) := s_comm _
  have he : switchOp ρ ν μ * D ρ τ μ = switchOp ρ ν μ * nextAlg (P τ) := by
    have eq : switchOp ρ ν μ * lower ρ = switchOp ρ ν μ := by
      rw [switchOp,mul_assoc _ (s m) (lower ρ),h.eq,← mul_assoc,mul_assoc _ _ (lower ρ),
        D_lower]
    have ht : D ρ τ μ = E τ μ * lower ρ := D_eq' _ _ _
    rw [ht,(E_lower _ _ _).eq,← mul_assoc,eq,E,← mul_assoc,switchOp,
      mul_assoc _ (s m) (P μ),← (P_comm _ _).eq,← mul_assoc,mul_assoc (s m) _ (P μ),D_P]
  rw [mul_assoc (D ρ τ μ),← he,turn,switchOp]
  simp only [mul_assoc]

theorem sum_turn_source (ρ : m.Partition) (ν : (m+1).Partition) (μ : (m+2).Partition) :
    (∑ τ ∈ parents μ, D ρ τ μ * switchOp ρ ν μ) = switchOp ρ ν μ := by
  have h : Commute (s m) (lower ρ) := s_comm _
  rw [← sum_mul,sum_D_lower,switchOp,← mul_assoc,← mul_assoc,
    mul_assoc (P μ) (lower ρ), ← h.eq,← mul_assoc,(P_comm μ (s m)).eq,
    mul_assoc _ (lower ρ),lower_D,mul_assoc (s m) (P μ),P_D]

theorem D_next_P (ρ : m.Partition) (τ : (m+1).Partition) (μ : (m+2).Partition) :
    nextAlg (P τ) * D ρ τ μ = D ρ τ μ := by rw [D,← mul_assoc,next_E]

variable (Λ : n.Partition) (h : m+2 ≤ n) (ρ : m.Partition)
    (ν : (m+1).Partition) (μ : (m+2).Partition)

theorem tr_switch_blocks {v : A n} (hv : ∀ z, Commute v (incl (prev h) z)) :
    tr Λ (incl h (switchOp ρ ν μ) * v) =
      ∑ τ ∈ parents μ, tr Λ (incl h (turn ρ ν τ μ) * v) := by
  conv_lhs => rw [← sum_turn_source]
  rw [map_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro τ _
  rw [turn_eq,map_mul (incl h) _ (nextAlg (P τ)),mul_assoc _ _ v,incl_prev,← (hv _).eq,
    ← mul_assoc,tr_comm Λ _ (incl (prev h) (P τ)),← mul_assoc,← incl_prev h,
    ← map_mul (incl h),← mul_assoc,D_next_P]

theorem tr_switch_weight :
    tr Λ (incl h (switchOp ρ ν μ)) = tr Λ (incl h (D ρ ν μ)) := by
  rw [switchOp,map_mul (incl h),map_mul (incl h),tr_comm,
    ← mul_assoc,← map_mul (incl h),s_sq,map_one,one_mul]

theorem tr_D_observe {v : A n} (hv : ∀ z, Commute v (incl (prev h) z)) :
    tr Λ (incl h (D ρ ν μ) * v) =
      tr Λ (incl h (D ρ ν μ)) * observe Λ h μ v ν := by
  have he : tr Λ (incl h (D ρ ν μ)) =
      down ν ρ * tr Λ (tagE h ν μ) := by
    simpa only [mul_one] using tr_D_mark Λ h ρ ν μ (y := 1) (fun _ => Commute.one_left _)
  rw [tr_D_mark Λ h _ _ _ hv,he,mul_assoc,observe,tr_cond Λ (tag_proj _ _ _)]

theorem tr_turn_observe {ν τ : (m+1).Partition} (hν : ν ∈ parents μ) (hτ : τ ∈ parents μ)
    {v : A n} (hv : ∀ z, Commute v (incl (prev h) z)) :
    tr Λ (incl h (turn ρ ν τ μ) * v) =
      tr Λ (incl h (turn ρ ν τ μ)) * observe Λ h μ v τ := by
  obtain ⟨z,he⟩ := turn_scalar ρ μ hν hτ
  rw [he,map_smul,smul_mul_assoc,map_smul,map_smul,tr_D_observe Λ h _ _ _ hv,
    smul_eq_mul,smul_eq_mul,mul_assoc]

end OrdinaryLieb.Exchange
