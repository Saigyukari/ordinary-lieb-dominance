module
public import OrdinaryLieb.LocalFields

/-! The observable for the exchanges with unobserved labels. The two
orthogonal decompositions that control successive return ratios. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def Wy (Λ : n.Partition) (h : m+2 ≤ n) (ν : (m+1).Partition) (μ : (m+2).Partition) :=
  W Λ ν μ * y Λ h μ ν

/-- The total over the unused labels, before dividing by their number. -/
def Fy (Λ : n.Partition) (h : m+2 ≤ n) (ν : (m+1).Partition) :=
  (n:ℝ) * tr Λ (Z (marked h)) -
    (m+1:ℝ) * (avg ν (d Λ (prev h) ν) + avg ν (y Λ (prev h) ν))

variable {Λ : n.Partition} {ν : (m+1).Partition}

theorem Wy_eq (Λ : n.Partition) (h : m+2 ≤ n) {μ : (m+2).Partition}
    (hμ : μ ∈ children ν) :
    Wy Λ h ν μ = weighted Λ h ν (Z (marked h)) μ - W Λ ν μ * c ν μ := by
  by_cases ht : paths μ Λ = 0
  · simp [Wy,weighted,W,bridge,ht]
  rw [Wy,y_eq h ht (mem_parents.mpr (mem_children.mp hμ)),mul_sub]
  rfl

theorem Wy_mean (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    mean ν (Wy Λ h ν) = Fy Λ h ν := by
  have he : mean ν (Wy Λ h ν) = mean ν (weighted Λ h ν (Z (marked h))) -
      mean ν (fun μ => W Λ ν μ * c ν μ) := by
    rw [mean,mean,mean,← sum_sub_distrib]
    exact sum_congr rfl fun μ hμ => by rw [Wy_eq Λ h hμ,mul_sub]
  rw [he,weighted_mean h hp Cov.Z,W_c_mean h hp,Fy,d,mul_add,sub_add_eq_sub_sub]

theorem Wy_coeff (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0)
    {ρ : m.Partition} (hρ : ρ ∈ parents ν) :
    coeff ν (Wy Λ h ν) ρ = B Λ (prev h) ν ρ - (n-(m+1):ℝ) := by
  have he : coeff ν (Wy Λ h ν) ρ = coeff ν (weighted Λ h ν (Z (marked h))) ρ -
      coeff ν (fun μ => W Λ ν μ * c ν μ) ρ := by
    rw [coeff,coeff,coeff,← sum_sub_distrib]
    exact sum_congr rfl fun μ hμ => by rw [Wy_eq Λ h hμ,mul_sub,sub_mul]
  rw [he,weighted_coeff h hp Cov.Z hρ,W_c_coeff h hp hρ,zy_eq,add_sub_add_right_eq_sub]

theorem Wy_interpolate (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) {μ : (m+2).Partition}
    (hμ : μ ∈ children ν) :
    W Λ ν μ * y Λ h μ ν = Fy Λ h ν + ∑ ρ ∈ parents ν,
      ell ρ ν * (B Λ (prev h) ν ρ - (n-(m+1):ℝ)) * K ρ ν μ := by
  refine (interpolate hμ (Wy Λ h ν)).trans ?_
  rw [Wy_mean h hp]
  congr 1
  exact sum_congr rfl fun ρ hρ => by rw [Wy_coeff h hp hρ]

theorem second_W (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    mean ν (fun μ => (W Λ ν μ)^2) =
      (n-(m+1):ℝ)^2 + (m+1:ℝ) * avg ν (fun ρ => (y Λ (prev h) ν ρ)^2) := by
  simp_rw [sq]
  rw [parseval,rate_norm h hp,Nat.cast_add,Nat.cast_one,avg,mul_sum]
  congr 1
  exact sum_congr rfl fun ρ hρ => by rw [coeff_W h hp hρ,ell,mul_assoc,mul_assoc]

theorem second_Wy (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    mean ν (fun μ => (W Λ ν μ)^2 * (y Λ h μ ν)^2) =
      (Fy Λ h ν)^2 + (m+1:ℝ) *
        avg ν (fun ρ => (B Λ (prev h) ν ρ - (n-(m+1):ℝ))^2) := by
  simp_rw [← mul_pow,sq]
  change mean ν (fun μ => Wy Λ h ν μ * Wy Λ h ν μ) = _
  rw [parseval ν (Wy Λ h ν) (Wy Λ h ν),Wy_mean h hp,avg,mul_sum]
  congr 1
  exact sum_congr rfl fun ρ hρ => by rw [Wy_coeff h hp hρ,ell,mul_assoc,mul_assoc]

theorem Wy_content (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    mean ν (fun μ => Wy Λ h ν μ * c ν μ) =
      (m+1:ℝ) * avg ν (fun ρ => B Λ (prev h) ν ρ - (n-(m+1):ℝ)) := by
  rw [parseval,mean_c,mul_zero,zero_add,avg,mul_sum]
  exact sum_congr rfl fun ρ hρ => by
    rw [Wy_coeff h hp hρ,coeff_c hρ,mul_one,ell,mul_assoc]

end OrdinaryLieb.Exchange
