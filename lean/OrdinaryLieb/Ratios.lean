module
public import OrdinaryLieb.Measure

/-! Exact exchange recursions for successive return ratios. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

theorem edge_congr {Λ : n.Partition} {f g : m.Partition → (m+1).Partition → ℝ}
    (h : ∀ μ, paths μ Λ ≠ 0 → ∀ ν ∈ parents μ, f ν μ = g ν μ) :
    edgeMean Λ f = edgeMean Λ g := by
  apply expect_congr
  intro μ hp
  exact sum_congr rfl fun ν hν => congrArg (down μ ν * ·) (h μ hp ν hν)

theorem edge_le {Λ : n.Partition} {f g : m.Partition → (m+1).Partition → ℝ}
    (h : ∀ μ, paths μ Λ ≠ 0 → ∀ ν ∈ parents μ, f ν μ ≤ g ν μ) :
    edgeMean Λ f ≤ edgeMean Λ g := by
  unfold edgeMean expect avg
  apply sum_le_sum
  intro μ _
  by_cases hp : paths μ Λ = 0
  · simp [wt,hp]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg Λ μ)
  exact sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left (h μ hp ν hν) (down_pos hν).le

theorem edge_add (Λ : n.Partition) (f g : m.Partition → (m+1).Partition → ℝ) :
    edgeMean Λ (fun ν μ => f ν μ + g ν μ) = edgeMean Λ f + edgeMean Λ g := by
  simp only [edgeMean,avg_add,expect_add]

theorem edge_sub (Λ : n.Partition) (f g : m.Partition → (m+1).Partition → ℝ) :
    edgeMean Λ (fun ν μ => f ν μ - g ν μ) = edgeMean Λ f - edgeMean Λ g := by
  simp only [edgeMean,expect,avg,mul_sub,sum_sub_distrib]

theorem edge_mul (Λ : n.Partition) (a : ℝ) (f : m.Partition → (m+1).Partition → ℝ) :
    edgeMean Λ (fun ν μ => a * f ν μ) = a * edgeMean Λ f := by
  simp only [edgeMean,expect,avg,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def y2 (Λ : n.Partition) (h : m+1 ≤ n) := edgeMean Λ
  (fun ρ ν => y Λ h ν ρ ^ 2)

def cost (Λ : n.Partition) (h : m+1 ≤ n) := edgeMean Λ
  (fun ρ ν => (B Λ h ν ρ - (n-(m+1) : ℝ))^2)

theorem avg_W2 (Λ : n.Partition) (h : m < n) :
    expect Λ (fun ν : m.Partition => mean ν (fun μ => W Λ ν μ^2)) =
    (n-m:ℝ)^2 * (1+x Λ m) := by
  simpa only [mul_one,edge_const Λ h] using change_expect Λ h (fun (_ : m.Partition) _ => 1)

theorem first_ratio (Λ : n.Partition) (h : m+2 ≤ n) :
    (n-(m+1):ℝ)^2 * x Λ (m+1) = (m+1:ℝ) * y2 Λ (prev h) := by
  have he := avg_W2 Λ h
  have he' : expect Λ (fun ν : (m+1).Partition => mean ν (fun μ => W Λ ν μ^2)) =
      expect Λ (fun ν => (n-(m+1):ℝ)^2 +
        (m+1:ℝ) * avg ν (fun ρ => y Λ (prev h) ν ρ ^ 2)) :=
    expect_congr (fun _ hp => second_W h hp)
  rw [he',expect_add,expect_mul,expect_const Λ (prev h),Nat.cast_add,Nat.cast_one] at he
  unfold y2 edgeMean
  rw [mul_add,mul_one] at he
  exact add_left_cancel he.symm

theorem second_ratio (Λ : n.Partition) (h : m+2 ≤ n) :
    (n-(m+1):ℝ)^2 * (1+x Λ (m+1)) * y2 Λ h =
      expect Λ (fun ν => Fy Λ h ν ^ 2) + (m+1:ℝ) * cost Λ (prev h) := by
  have he := change_expect Λ h (fun ν μ => y Λ h μ ν ^ 2)
  rw [Nat.cast_add,Nat.cast_one] at he
  rw [y2,← he,cost,edgeMean,← expect_mul,← expect_add]
  exact expect_congr (fun _ hp => second_Wy h hp)

def H (Λ : n.Partition) (m : ℕ) := (n-m:ℝ) * (1+x Λ m)

theorem H_pos (Λ : n.Partition) (h : m < n) : 0 < H Λ m :=
  mul_pos (sub_pos.mpr (by exact_mod_cast h)) (add_pos_of_pos_of_nonneg one_pos (x_nonneg Λ h))

theorem harmonic (Λ : n.Partition) (h : m < n) :
    H Λ m * edgeMean Λ (fun (ν : m.Partition) μ => (W Λ ν μ)⁻¹) = 1 := by
  have he := change_expect Λ h (fun (ν : m.Partition) μ => (W Λ ν μ)⁻¹)
  have hv : expect Λ (fun ν : m.Partition =>
      mean ν (fun μ => W Λ ν μ ^ 2 * (W Λ ν μ)⁻¹)) = (n-m:ℝ) := by
    refine Eq.trans ?_ (expect_const Λ h.le (n-m:ℝ))
    apply expect_congr
    intro ν hν
    rw [← rate_norm h hν]
    refine sum_congr rfl fun μ _ => ?_
    dsimp only
    by_cases hz : W Λ ν μ = 0
    · simp [hz]
    rw [sq,mul_assoc, mul_inv_cancel₀ hz,mul_one]
  rw [hv, sq,mul_assoc, mul_assoc (n-m:ℝ)] at he
  apply mul_left_cancel₀ (show (n-m:ℝ) ≠ 0 from
    (sub_pos.mpr (show (m:ℝ)<n by exact_mod_cast h)).ne')
  rw [mul_one,H,mul_assoc]
  exact he.symm

end OrdinaryLieb.Exchange
