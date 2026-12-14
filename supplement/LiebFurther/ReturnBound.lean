module
public import LiebFurther.SectorLaw

/-! The diagonal return probability as the exact squared norm of the
centered evaluation functional for dilution. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open Finset Exchange
open scoped Classical ComplexOrder

variable {n : ℕ} (μ : n.Partition) (u : ℝ) {A : Matrix (Fin n) (Fin n) ℂ}

theorem likelihood_average (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ν, q u μ ν * likelihood A ν = likelihood (dilute u A) μ := by
  simpa [likelihood, Complex.re_sum] using congrArg Complex.re (q_dilution μ u A)

theorem sectorLaw_transport (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ν, sectorLaw A ν * q u ν μ = sectorLaw (dilute u A) μ := by
  unfold sectorLaw
  rw [← likelihood_average, mul_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [mul_right_comm, q_reversible, mul_assoc]

theorem return_variance :
    (∑ ν, (q u μ ν - pl ν)^2 / pl ν) = returns (S μ) (u^2) - 1 := by
  have he (ν : n.Partition) :
      (q u μ ν - pl ν)^2 / pl ν =
      q u μ ν * q u ν μ / pl μ - 2 * q u μ ν + pl ν := by
    have hv := (pl_pos ν).ne'
    have hm := (pl_pos μ).ne'
    have eq : q u ν μ = pl μ * q u μ ν / pl ν :=
      (eq_div_iff hv).mpr ((mul_comm ..).trans (q_reversible μ ν u).symm)
    rw [eq]
    field_simp
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,q_total,pl_total,
    q_semigroup,← sq,q_return]
  ring

theorem return_nonneg : 0 ≤ returns (S μ) (u^2) - 1 := by
  rw [← return_variance]
  exact sum_nonneg fun ν _ => div_nonneg (sq_nonneg _) (pl_pos ν).le

theorem pointwise_variance (ha : Correlation A) :
    (likelihood (dilute u A) μ - 1)^2 ≤ chiSquare A * (returns (S μ) (u^2) - 1) := by
  have he : likelihood (dilute u A) μ - 1 =
      ∑ ν, (likelihood A ν - 1) * (q u μ ν - pl ν) := by
    have e (ν : n.Partition) : (likelihood A ν - 1) * (q u μ ν - pl ν) =
        q u μ ν * likelihood A ν - sectorLaw A ν - q u μ ν + pl ν := by
      unfold sectorLaw
      ring
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,likelihood_average,sectorLaw_total ha,
      q_total,pl_total]
    ring
  rw [he,← return_variance]
  exact weighted_sq_bound univ _ _ pl (fun ν _ => pl_pos ν)

theorem pointwise_permanent (ha : Correlation A) :
    (likelihood (dilute u A) μ - 1)^2 ≤
    (A.permanent.re - 1) * (returns (S μ) (u^2) - 1) :=
  (pointwise_variance μ u ha).trans
    (mul_le_mul_of_nonneg_right (chiSquare_le_permanent ha) (return_nonneg μ u))

end OrdinaryLieb.Young
