module
public import OrdinaryLieb.Ratios

/-! The exact feedback equation with both subtracted terms. The variance
of the likelihood ratio is taken under the new edge law. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def noise (Λ : n.Partition) (m : ℕ) :=
  edgeMean Λ (fun (ν : m.Partition) μ => (W Λ ν μ - H Λ m)^2 / W Λ ν μ)

def meanW (Λ : n.Partition) (m : ℕ) := edgeMean Λ (fun (ν : m.Partition) μ => W Λ ν μ)

def dy (Λ : n.Partition) (h : m+1 ≤ n) :=
  edgeMean Λ (fun ρ ν => d Λ h ν ρ * y Λ h ν ρ)

theorem noise_nonneg (Λ : n.Partition) (h : m < n) : 0 ≤ noise Λ m := by
  refine (edge_const Λ h 0).symm.le.trans (edge_le ?_)
  exact fun _ _ _ _ => div_nonneg (sq_nonneg _) (W_nonneg h.le _ _ _)

theorem noise_eq (Λ : n.Partition) (h : m < n) :
    noise Λ m = meanW Λ m - H Λ m := by
  calc
    _ = edgeMean Λ (fun (ν : m.Partition) μ => W Λ ν μ - 2 * H Λ m +
         (H Λ m)^2 * (W Λ ν μ)⁻¹) := by
      apply edge_congr
      intro μ hp ν hν
      have hw := (W_pos h (mem_children.mpr (mem_parents.mp hν)) hp).ne'
      field_simp
      ring
    _ = _ := by
      rw [edge_add,edge_sub,edge_const Λ h,edge_mul,sq,mul_assoc,harmonic Λ h,mul_one,meanW]
      ring

theorem loss_edge (Λ : n.Partition) (h : m+1 ≤ n) :
    edgeMean Λ (loss Λ h) = (n:ℝ) + (dy Λ h - y2 Λ h) - meanW Λ m := by
  calc
    _ = edgeMean Λ (fun ρ ν => (n:ℝ) + (d Λ h ν ρ * y Λ h ν ρ - y Λ h ν ρ ^ 2) -
        W Λ ρ ν) := by
      apply edge_congr
      intro μ hp ν hν
      dsimp only [loss]
      rw [y_eq h hp hν]
      ring
    _ = _ := by rw [edge_sub,edge_add,edge_sub,edge_const Λ h]; rfl

theorem feedback (Λ : n.Partition) (h : m+2 ≤ n) :
    (n-(m+1):ℝ)^2 / (m+1) * x Λ (m+1) + (n-m:ℝ) * x Λ m =
      (m:ℝ) + dy Λ (prev h) - edgeMean Λ (loss Λ (prev h)) - noise Λ m := by
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div,first_ratio Λ h,mul_div_cancel_left₀ _ hm,loss_edge,
    noise_eq Λ (prev h),H]
  ring

theorem feedback_le (Λ : n.Partition) (h : m+2 ≤ n)
    (hl : ∀ ν : (m+1).Partition, paths ν Λ ≠ 0 → ∀ ρ ∈ parents ν,
      0 ≤ loss Λ (prev h) ρ ν) :
    (n-(m+1):ℝ)^2 / (m+1) * x Λ (m+1) + (n-m:ℝ) * x Λ m ≤
      (m:ℝ) + dy Λ (prev h) := by
  have he : 0 ≤ edgeMean Λ (loss Λ (prev h)) :=
    (edge_const Λ (prev h) 0).symm.le.trans (edge_le hl)
  rw [feedback Λ h]
  exact (sub_le_self _ (noise_nonneg Λ (prev h))).trans (sub_le_self _ he)

end OrdinaryLieb.Exchange
