module
public import OrdinaryLieb.PairBound

/-! Pointwise sign of the loss. Summing the divided differences
includes one diagonal term, which is paid for by the projection bound. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def slope (Λ : n.Partition) (ρ τ : m.Partition) (ν : (m+1).Partition) :=
  1 + ∑ μ ∈ children ν, (n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ * K τ ν μ

variable {Λ : n.Partition} {ρ τ : m.Partition} {ν : (m+1).Partition}

theorem slope_self (Λ : n.Partition) (ρ : m.Partition) (ν : (m+1).Partition) :
    slope Λ ρ ρ ν = 1 + (n-(m+1):ℝ) * spread Λ ρ ν := by
  simp only [slope,spread,mul_sum,sq,mul_assoc]

theorem slope_eq (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0)
    (hρ : ρ ∈ parents ν) (hτ : τ ∈ parents ν) (hne : ρ ≠ τ) :
    slope Λ ρ τ ν = (d Λ (prev h) ν ρ - d Λ (prev h) ν τ) / (c ρ ν - c τ ν) := by
  have hn := sub_ne_zero.mpr (fun e => hne (c_left hρ hτ e))
  apply (eq_div_iff hn).mpr
  have he (μ) (hμ : μ ∈ children ν) :
      (n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ * K τ ν μ * (c ρ ν - c τ ν) =
      (n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ -
      (n-(m+1):ℝ) * bridge Λ ν μ * K τ ν μ := by
    have hr := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hμ)))
    have ht := sub_ne_zero.mpr (c_ne hτ (mem_parents.mpr (mem_children.mp hμ)))
    unfold K
    field_simp
    ring
  rw [slope,add_mul,one_mul,sum_mul,sum_congr rfl he,sum_sub_distrib,
    ← y_forward h hp hρ, ← y_forward h hp hτ,y_eq (prev h) hp hρ,y_eq (prev h) hp hτ]
  ring

theorem slope_total (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    ∑ τ ∈ parents ν, ell τ ν * slope Λ ρ τ ν =
      (n:ℝ) + c ρ ν * y Λ (prev h) ν ρ := by
  have he (μ) (hμ : μ ∈ children ν) :
      (∑ τ ∈ parents ν, ell τ ν *
        ((n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ * K τ ν μ)) =
      (n-(m+1):ℝ) * bridge Λ ν μ + c ρ ν * ((n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ) := by
    simp_rw [mul_left_comm (ell _ _) ((n-(m+1):ℝ) * bridge Λ ν μ * K ρ ν μ), ← mul_sum,
      axial_balance hμ]
    have hr := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hμ)))
    unfold K
    field_simp
    ring
  simp only [slope,mul_add,mul_one,sum_add_distrib,mul_sum,ell_total]
  rw [sum_comm,sum_congr rfl he,sum_add_distrib,← mul_sum, bridge_total h hp,
    ← mul_sum,← y_forward h hp hρ]
  ring

theorem loss_lower (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    (∑ τ ∈ (parents ν).erase ρ, ell τ ν *
      ((d Λ (prev h) ν ρ - d Λ (prev h) ν τ) / (c ρ ν - c τ ν))) ≤
    loss Λ (prev h) ρ ν := by
  have he (τ) (hτ : τ ∈ (parents ν).erase ρ) :
      ell τ ν * ((d Λ (prev h) ν ρ - d Λ (prev h) ν τ) / (c ρ ν - c τ ν)) =
      ell τ ν * slope Λ ρ τ ν := by
    rw [slope_eq h hp hρ (mem_erase.mp hτ).2 (Ne.symm (mem_erase.mp hτ).1)]
  rw [sum_congr rfl he,sum_erase_eq_sub hρ,slope_total h hp hρ,slope_self,loss]
  exact sub_le_sub_left (rate_bound h hp hρ) _

theorem loss_nonneg (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    0 ≤ loss Λ (prev h) ρ ν := by
  refine le_trans (sum_nonneg ?_) (loss_lower h hp hρ)
  intro τ hτ
  exact mul_nonneg (ell_pos (mem_erase.mp hτ).2).le
    (slope_nonneg Λ (prev h) hp hρ (mem_erase.mp hτ).2)

theorem ratio_feedback (Λ : n.Partition) (h : m+2 ≤ n) :
    (n-(m+1):ℝ)^2 / (m+1) * x Λ (m+1) + (n-m:ℝ) * x Λ m ≤
      (m:ℝ) + dy Λ (prev h) :=
  feedback_le Λ h (fun _ hp _ hρ => loss_nonneg h hp hρ)

end OrdinaryLieb.Exchange
