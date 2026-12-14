module
public import OrdinaryLieb.Second

/-! The variance identity uses the ordinary bridge law. Changing to
the squared-multiplicity law requires a second likelihood factor. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def loss (Λ : n.Partition) (h : m+1 ≤ n) (ν : m.Partition) (μ : (m+1).Partition) :=
  (n:ℝ) + c ν μ * y Λ h μ ν - W Λ ν μ

variable {Λ : n.Partition} {ν : (m+1).Partition}

theorem avg_add (ν : (m+1).Partition) (f g : m.Partition → ℝ) :
    avg ν (fun ρ => f ρ + g ρ) = avg ν f + avg ν g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (ν : (m+1).Partition) (f g : m.Partition → ℝ) :
    avg ν (fun ρ => f ρ - g ρ) = avg ν f - avg ν g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_const (ν : (m+1).Partition) (x : ℝ) : avg ν (fun _ => x) = x := by
  have he := avg_one ν
  simp only [avg,mul_one] at he
  rw [avg,← sum_mul,he,one_mul]

theorem avg_B (h : m+1 ≤ n) (hp : paths ν Λ ≠ 0) :
    avg ν (B Λ h ν) = avg ν (variance Λ h ν) + avg ν (fun ρ => (y Λ h ν ρ)^2) := by
  rw [← avg_add]
  exact sum_congr rfl fun ρ hρ => by rw [B_eq h hp hρ]

theorem loss_identity (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    (n-(m+1):ℝ) * ∑ μ ∈ children ν, bridge Λ ν μ * loss Λ h ν μ =
    (m+1:ℝ) * avg ν (variance Λ (prev h) ν) := by
  have he : (n-(m+1):ℝ) * ∑ μ ∈ children ν, bridge Λ ν μ * loss Λ h ν μ =
      (n:ℝ) * mean ν (W Λ ν) + mean ν (fun μ => Wy Λ h ν μ * c ν μ) -
      mean ν (fun μ => W Λ ν μ ^ 2) := by
    rw [mean,mean,mean,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro μ hμ
    rw [← mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_add,
      ← rate_mass Λ hμ,loss,Wy]
    ring
  rw [he,rate_norm h hp,Nat.cast_add,Nat.cast_one,Wy_content h hp,second_W h hp,
    avg_sub,avg_const,avg_B (prev h) hp]
  ring

theorem loss_avg_nonneg (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    0 ≤ ∑ μ ∈ children ν, bridge Λ ν μ * loss Λ h ν μ := by
  have ht : (0:ℝ) < n-(m+1) := sub_pos.mpr (by exact_mod_cast (show m+1 < n from h))
  apply nonneg_of_mul_nonneg_right _ ht
  rw [loss_identity h hp]
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ hρ =>
    mul_nonneg (down_pos hρ).le (variance_nonneg _ _ _ _)))

theorem content_square_coeff {ρ : m.Partition} (hρ : ρ ∈ parents ν) :
    coeff ν (fun μ => c ν μ^2) ρ = c ρ ν := by
  have he (μ) (hμ : μ ∈ children ν) :
      up ν μ * c ν μ^2 * K ρ ν μ = up ν μ * c ν μ +
        c ρ ν * (up ν μ * c ν μ * K ρ ν μ) := by
    have hne := sub_ne_zero.mpr (c_ne hρ (mem_parents.mpr (mem_children.mp hμ)))
    unfold K
    field_simp
    ring
  rw [coeff,sum_congr rfl he,sum_add_distrib,← mul_sum (a := c ρ ν)]
  change mean ν (c ν) + c ρ ν * coeff ν (c ν) ρ = _
  rw [mean_c,coeff_c hρ,mul_one,zero_add]

theorem content_square (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    mean ν (fun μ => W Λ ν μ * c ν μ^2) =
    (n-(m+1):ℝ) * (m+1) + (m+1:ℝ) * avg ν (fun ρ => c ρ ν * y Λ (prev h) ν ρ) := by
  rw [parseval,rate_norm h hp,Nat.cast_add,Nat.cast_one,mean_c_sq,avg,mul_sum]
  congr 1
  exact sum_congr rfl fun ρ hρ => by
    rw [coeff_W h hp hρ,content_square_coeff hρ,ell]
    ring

theorem fermi (h : m+2 ≤ n) (hp : paths ν Λ ≠ 0) :
    (m+1:ℝ) * avg ν (fun ρ => d Λ (prev h) ν ρ * y Λ (prev h) ν ρ) =
    mean ν (fun μ => W Λ ν μ * (W Λ ν μ + c ν μ^2 - n)) := by
  have he : mean ν (fun μ => W Λ ν μ * (W Λ ν μ + c ν μ^2 - n)) =
      mean ν (fun μ => W Λ ν μ ^ 2) + mean ν (fun μ => W Λ ν μ * c ν μ^2) -
      (n:ℝ) * mean ν (W Λ ν) := by
    rw [mean,mean,mean,mean,mul_sum (a := (n:ℝ)),← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,second_W h hp,content_square h hp,rate_norm h hp,Nat.cast_add,Nat.cast_one]
  have ht : avg ν (fun ρ => d Λ (prev h) ν ρ * y Λ (prev h) ν ρ) =
      avg ν (fun ρ => y Λ (prev h) ν ρ ^ 2) +
      avg ν (fun ρ => c ρ ν * y Λ (prev h) ν ρ) := by
    rw [← avg_add]
    exact sum_congr rfl fun _ hρ => by dsimp only; rw [y_eq (prev h) hp hρ]; ring
  rw [ht]
  ring

end OrdinaryLieb.Exchange
