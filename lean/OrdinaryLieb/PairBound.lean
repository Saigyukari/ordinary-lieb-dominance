module
public import OrdinaryLieb.ProjectionBound

/-! Bound a single incoming likelihood ratio by the conditional
mean of squared inverse distances to the next edge. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

theorem tr_D_s (Λ : n.Partition) (h : m+2 ≤ n) (ρ : m.Partition)
    (ν : (m+1).Partition) (μ : (m+2).Partition) :
    tr Λ (incl h (D ρ ν μ * s m)) = K ρ ν μ * tr Λ (incl h (D ρ ν μ)) := by
  have he : Proj (incl h (D ρ ν μ)) := (D_proj ρ ν μ).map _
  rw [map_mul (incl h),← tr_sandwich Λ he,← map_mul (incl h),← map_mul (incl h),
    adjacent,map_smul,map_smul,smul_eq_mul]
  rfl

def spread (Λ : n.Partition) (ρ : m.Partition) (ν : (m+1).Partition) :=
  ∑ μ ∈ children ν, bridge Λ ν μ * K ρ ν μ ^ 2

variable {Λ : n.Partition} {ρ : m.Partition} {ν : (m+1).Partition}

theorem pair_trace (h : m+2 ≤ n) (ρ : m.Partition) (hp : paths ν Λ ≠ 0) :
    tr Λ (tagE (prev h) ρ ν * (incl h (s m) * tagE (prev h) ρ ν * incl h (s m))) =
      tr Λ (tagE (prev h) ρ ν) * spread Λ ρ ν := by
  rw [tagE,← incl_prev h,← mul_assoc,← mul_assoc,← map_mul,← map_mul,← map_mul,
    sandwich_E,sum_mul,map_sum,map_sum,spread,mul_sum]
  apply sum_congr rfl
  intro μ hμ
  rw [smul_mul_assoc,map_smul,map_smul,smul_eq_mul,tr_D_s,tr_D_mass Λ h ρ hp hμ]
  rw [incl_prev,show tr Λ (incl (prev h) (E ρ ν)) = _ from tag_tr Λ (prev h) ρ ν]
  ring

theorem rate_bound (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν) :
    W Λ ρ ν ≤ ell ρ ν * (1 + (n-(m+1):ℝ) * spread Λ ρ ν) := by
  have e := tr_rate_bound Λ h ρ ν
  rw [pair_trace h ρ hp,tag_tr] at e
  have hn : (0:ℝ) < n-m := sub_pos.mpr (by exact_mod_cast (show m < n by omega))
  have hpos := mul_pos hn (mul_pos (mass_pos hp) (down_pos hρ))
  have hpr := path_pos (prev h) hp hρ
  have hw := rate_mass Λ (mem_children.mpr (mem_parents.mp hρ))
  have hw' : (n-m:ℝ) * (down Λ ν * down ν ρ) = down Λ ρ * up ρ ν * W Λ ρ ν := by
    rw [mul_assoc,hw,← step_mass hpr (mem_children.mpr (mem_parents.mp hρ)),
      mul_left_comm (n-m:ℝ)]
  have hpos' := mul_pos (mass_pos hpr) (up_pos (mem_children.mpr (mem_parents.mp hρ)))
  apply le_of_mul_le_mul_left _ hpos'
  rw [← hw',mul_assoc (down Λ ρ),← mul_assoc (up ρ ν),mul_comm (up ρ ν),ell_inv hρ,one_mul]
  apply le_of_mul_le_mul_left _ hpos
  rw [← sq]
  refine e.trans_eq ?_
  ring

end OrdinaryLieb.Exchange
