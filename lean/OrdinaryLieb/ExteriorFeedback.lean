module
public import OrdinaryLieb.ExteriorSum
public import OrdinaryLieb.Slope

/-! The exterior feedback theorem and a uniform cap for one step. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Finset YoungDiagram Young Chains
variable {n m h w : ℕ} {Λ : n.Partition} {ν : (m+1).Partition}

theorem expect_le {f g : m.Partition → ℝ}
    (h : ∀ μ, paths μ Λ ≠ 0 → f μ ≤ g μ) :
    expect Λ f ≤ expect Λ g := by
  apply sum_le_sum
  intro μ _
  by_cases hp : paths μ Λ = 0
  · simp [wt,hp]
  exact mul_le_mul_of_nonneg_left (h _ hp) (wt_nonneg ..)

theorem fits_core (a : Window Λ h w) : rect h h ≤ ofPartition Λ := by
  apply le_iff_forall_rowLen_le.mpr
  intro i
  rw [rowLen_rect]
  split
  next hi => exact a.core _ hi
  exact Nat.zero_le _

theorem H_ceiling (a : Window Λ h w) (hl : m+1 ≤ n) (hm : 0 < m) :
    H Λ m ≤ ((h:ℝ)+w)^2/4 := by
  have hN := noise_nonneg Λ hl
  rw [noise_eq Λ hl] at hN
  refine (sub_nonneg.mp hN).trans ((edge_le (g := fun (_ : m.Partition) _ =>
    ((h:ℝ)+w)^2/4) ?_).trans_eq (edge_const Λ hl _))
  intro μ hp ν hν
  have hk := mem_parents.mp hν
  have hi := path_inclusion hl hp
  have hg : ofPartition μ ∈ heads (ofPartition ν) := mem_heads.mpr ⟨hk,by simp⟩
  have ht : ofPartition Λ ≤ rect h w := le_rect_iff.mpr ⟨a.height,a.width⟩
  rw [← rate_eq Λ hl (mem_children.mpr hk)]
  refine (rate_upper (by simpa only [card_ofPartition] using hm) hg (hk.trans hi) ht
    (hi.trans ht)).trans ?_
  nlinarith [sq_nonneg (2*alpha (ofPartition ν) (ofPartition μ)+(h:ℝ)-w)]

theorem local_exterior (a : Window Λ h w) (hT : 4*w ≤ 11*h) (hl : m+2 ≤ n)
    (hp : paths ν Λ ≠ 0) :
    (m+1:ℝ)*avg ν (fun ρ => d Λ (prev hl) ν ρ * y Λ (prev hl) ν ρ) ≤
      ((n:ℝ)-(h:ℝ)^2)*(ceiling h w - (n-(m+1):ℝ)) := by
  let X := ofPartition ν
  let U := ofPartition Λ
  have he := exterior_total (x := X) (u := U) (by simp [X]) a.pos a.hw hT
    (path_inclusion (prev hl) hp) (fits_core a) (le_rect_iff.mpr ⟨a.height,a.width⟩)
  unfold X U at he
  rw [head_sum ν,card_ofPartition] at he
  have hg : mean ν (fun μ => W Λ ν μ * (W Λ ν μ + c ν μ^2 - (h:ℝ)^2)) ≤
      ceiling h w * (n-(h:ℝ)^2) := by
    refine le_trans (le_of_eq ?_) he
    exact sum_congr rfl fun μ hμ => by rw [chance_eq hμ,rate_eq Λ hl hμ,alpha_eq]
  have ht : mean ν (fun μ => W Λ ν μ * (W Λ ν μ + c ν μ^2 - (h:ℝ)^2)) =
      mean ν (fun μ => W Λ ν μ * (W Λ ν μ + c ν μ^2 - (n:ℝ))) +
      ((n:ℝ)-(h:ℝ)^2)*mean ν (W Λ ν) := by
    rw [mean,mean,mean,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht,rate_norm hl hp,Nat.cast_succ] at hg
  rw [fermi hl hp]
  linarith

theorem exterior_dy (a : Window Λ h w) (hT : 4*w ≤ 11*h) (hl : m+2 ≤ n) :
    (m+1:ℝ)*dy Λ (prev hl) ≤ ((n:ℝ)-(h:ℝ)^2)*(ceiling h w - (n-(m+1):ℝ)) := by
  rw [dy,edgeMean,← expect_mul]
  exact (expect_le (g := fun _ => _) (fun _ hp => local_exterior a hT hl hp)).trans_eq
    (expect_const Λ (prev hl) _)

/-- The strengthened outer box estimate (G8) at size m+1. -/
theorem exterior_feedback (a : Window Λ h w) (hT : 4*w ≤ 11*h) (hl : m+2 ≤ n) :
    (n-(m+1):ℝ)^2*x Λ (m+1) + (m+1:ℝ)*(n-m:ℝ)*x Λ m ≤
      (m+1:ℝ)*(m+(n-(h:ℝ)^2)) + (n-(h:ℝ)^2)*(ceiling h w - n) := by
  have hf := mul_le_mul_of_nonneg_left (ratio_feedback Λ hl) (show 0 ≤ (m+1:ℝ) by positivity)
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity : (m+1:ℝ) ≠ 0)] at hf
  linarith [exterior_dy a hT hl]

end OrdinaryLieb.Exchange
