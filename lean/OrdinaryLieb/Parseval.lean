module
public import OrdinaryLieb.Corners

/-! Plancherel interpolation and Parseval at a fixed observed shape.
The proof uses group algebra traces. No hook product or rational-function
residue formulas are needed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m : ℕ}

def mean (ν : m.Partition) (f : (m+1).Partition → ℝ) :=
  ∑ μ ∈ children ν, up ν μ * f μ

def coeff (ν : (m+1).Partition) (f : (m+2).Partition → ℝ) (ρ : m.Partition) :=
  ∑ μ ∈ children ν, up ν μ * f μ * K ρ ν μ

def reproducer (ν : (m+1).Partition) (μ τ : (m+2).Partition) :=
  1 + ∑ ρ ∈ parents ν, ell ρ ν * K ρ ν μ * K ρ ν τ

variable {ν : (m+1).Partition} {μ τ : (m+2).Partition}

theorem diff_K {ρ : m.Partition} (hρ : ρ ∈ parents ν)
    (hμ : μ ∈ children ν) (hτ : τ ∈ children ν) :
    (c ν τ - c ν μ) * (K ρ ν μ * K ρ ν τ) = K ρ ν μ - K ρ ν τ := by
  have hm := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hμ)))
  have ht := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hτ)))
  unfold K
  field_simp
  ring

theorem repro_off (hμ : μ ∈ children ν) (hτ : τ ∈ children ν) (hne : τ ≠ μ) :
    reproducer ν μ τ = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (fun e => hne (c_right hτ hμ e)))
  rw [reproducer,mul_add,mul_one,mul_zero,mul_sum]
  have he (ρ) (hρ : ρ ∈ parents ν) :
      (c ν τ - c ν μ) * (ell ρ ν * K ρ ν μ * K ρ ν τ) =
      ell ρ ν * K ρ ν μ - ell ρ ν * K ρ ν τ := by
    rw [mul_assoc,mul_left_comm,diff_K hρ hμ hτ,mul_sub]
  rw [sum_congr rfl he,sum_sub_distrib,axial_balance hμ,axial_balance hτ]
  ring

theorem repro_diag (hμ : μ ∈ children ν) : up ν μ * reproducer ν μ μ = 1 := by
  have he : ∑ τ ∈ children ν, up ν τ * reproducer ν μ τ = 1 := by
    simp only [reproducer,mul_add,mul_one,sum_add_distrib,children_total,mul_sum]
    rw [sum_comm (s := children ν)]
    refine (add_zero (1:ℝ)) ▸ ?_
    have h (ρ) (hρ : ρ ∈ parents ν) :
        (∑ τ ∈ children ν, up ν τ * (ell ρ ν * K ρ ν μ * K ρ ν τ)) = 0 := by
      simp_rw [mul_left_comm (up _ _) (ell _ _ * _),← mul_sum,K_mean hρ,mul_zero]
    rw [sum_eq_zero h,add_zero]
  rw [sum_eq_single_of_mem μ hμ (fun τ hτ h => by rw [repro_off hμ hτ h,mul_zero])] at he
  exact he

theorem interpolate (hμ : μ ∈ children ν) (f : (m+2).Partition → ℝ) :
    f μ = mean ν f + ∑ ρ ∈ parents ν, ell ρ ν * coeff ν f ρ * K ρ ν μ := by
  calc
    _ = ∑ τ ∈ children ν, f τ * (up ν τ * reproducer ν μ τ) := by
      rw [sum_eq_single_of_mem μ hμ]
      · rw [repro_diag hμ,mul_one]
      exact fun τ hτ h => by rw [repro_off hμ hτ h,mul_zero,mul_zero]
    _ = _ := by
      simp only [reproducer,mul_add,mul_one,sum_add_distrib,mean,coeff,mul_sum,sum_mul]
      rw [sum_comm (s := children ν) (t := parents ν)]
      congr 1
      · exact sum_congr rfl fun _ _ => mul_comm _ _
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem parseval (ν : (m+1).Partition) (f g : (m+2).Partition → ℝ) :
    mean ν (fun μ => f μ * g μ) =
      mean ν f * mean ν g + ∑ ρ ∈ parents ν, ell ρ ν * coeff ν f ρ * coeff ν g ρ := by
  have e (μ) (hμ : μ ∈ children ν) :
      up ν μ * (f μ * g μ) = mean ν f * (up ν μ * g μ) +
        ∑ ρ ∈ parents ν, ell ρ ν * coeff ν f ρ * (up ν μ * g μ * K ρ ν μ) := by
    conv_lhs => rw [interpolate hμ f,add_mul,mul_add,sum_mul,mul_sum]
    congr 1
    · ring
    exact sum_congr rfl fun _ _ => by ring
  rw [mean,sum_congr rfl e,sum_add_distrib,← mul_sum, sum_comm (s := children ν)]
  simp_rw [← mul_sum]
  rfl

theorem coeff_one {ρ : m.Partition} (h : ρ ∈ parents ν) :
    coeff ν (fun _ => 1) ρ = 0 := by
  simp only [coeff,mul_one,K_mean h]

theorem coeff_c {ρ : m.Partition} (h : ρ ∈ parents ν) : coeff ν (c ν) ρ = 1 := by
  have e (μ) (hμ : μ ∈ children ν) :
      up ν μ * c ν μ * K ρ ν μ = up ν μ + c ρ ν * (up ν μ * K ρ ν μ) := by
    have hne := sub_ne_zero.mpr (c_ne h (mem_parents.mpr (mem_children.mp hμ)))
    unfold K
    field_simp
    ring
  rw [coeff,sum_congr rfl e,sum_add_distrib,children_total,← mul_sum,K_mean h,mul_zero,add_zero]

theorem mean_c (ν : (m+1).Partition) : mean ν (c ν) = 0 := by
  have e (μ) (hμ : μ ∈ children ν) : up ν μ * c ν μ =
      ∑ ρ ∈ parents ν, ell ρ ν * (up ν μ * K ρ ν μ) := by
    rw [← axial_balance hμ,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [mean,sum_congr rfl e, sum_comm]
  exact sum_eq_zero fun ρ hρ => by rw [← mul_sum, K_mean hρ,mul_zero]

theorem mean_c_sq (ν : (m+1).Partition) :
    mean ν (fun μ => (c ν μ)^2) = m+1 := by
  simp_rw [sq]
  rw [parseval,mean_c,zero_mul,zero_add,← ell_total ν]
  exact sum_congr rfl fun _ hρ => by rw [coeff_c hρ,mul_one,mul_one]

end OrdinaryLieb.Exchange
