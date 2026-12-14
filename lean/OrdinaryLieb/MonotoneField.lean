module
public import OrdinaryLieb.Interlacing

/-! Monotonicity on the removable contents, by reverse induction from
the endpoint. The induction applies to any covariant observable with
monotone terminal values. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m n : ℕ}

def Increasing (ν : (m+1).Partition) (g : m.Partition → ℝ) : Prop :=
  ∀ ρ ∈ parents ν, ∀ τ ∈ parents ν, c ρ ν ≤ c τ ν → g ρ ≤ g τ

theorem mark_step {Λ : n.Partition} (h : m+2 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) {f : Fin n → A n} (hf : Cov f)
    (ih : ∀ μ : (m+2).Partition, paths μ Λ ≠ 0 → Increasing μ (mark Λ h μ f)) :
    Increasing ν (mark Λ (prev h) ν f) := by
  have hex (μ : (m+2).Partition) : ∃ g : ℝ → ℝ, Monotone g ∧
      (paths μ Λ ≠ 0 → ∀ τ ∈ parents μ, mark Λ h μ f τ = g (c τ μ)) := by
    by_cases ht : paths μ Λ ≠ 0
    · obtain ⟨g,hg,he⟩ := monotone_extension (parents μ) (fun τ => c τ μ) _ (ih μ ht)
      exact ⟨g,hg,fun _ => he⟩
    exact ⟨fun _ => 0,monotone_const,fun he => (ht he).elim⟩
  choose g hg he using hex
  intro ρ hρ τ hτ hle
  rw [pullback h ρ hp hρ hf g (fun μ _ => he μ),
    pullback h τ hp hτ hf g (fun μ _ => he μ)]
  apply sum_le_sum
  intro μ hμ
  have hv := mem_parents.mpr (mem_children.mp hμ)
  exact mul_le_mul_of_nonneg_left
    (mix_mono (hg μ) hle (axial_separation hρ hv) (axial_separation hτ hv))
    (by unfold bridge; positivity)

theorem mark_increasing (Λ : n.Partition) {f : Fin n → A n} (hf : Cov f)
    (hend : ∀ {r : ℕ} (e : r+1 = n) (ν : (r+1).Partition), paths ν Λ ≠ 0 →
      Increasing ν (mark Λ e.le ν f)) (h : m+1 ≤ n)
    {ν : (m+1).Partition} (hp : paths ν Λ ≠ 0) : Increasing ν (mark Λ h ν f) := by
  induction hk : n-(m+1) using Nat.strongRecOn generalizing m with
  | ind k ih =>
    by_cases he : m+1 = n
    · exact hend he ν hp
    have h' : m+2 ≤ n := by omega
    exact mark_step h' hp hf (fun μ hμ => ih (n-(m+2)) (by omega) h' hμ rfl)

theorem d_terminal {ν : (m+1).Partition} {ρ : m.Partition} (hρ : ρ ∈ parents ν) :
    d ν le_rfl ν ρ = c ρ ν := by
  have hp : paths ν ν ≠ 0 := by simp
  have he := y_eq le_rfl hp hρ
  have hy : Y (le_rfl : m+1 ≤ m+1) = 0 := by
    rw [Y,incl_refl]
    exact sub_self _
  rw [y,hy,observe,map_zero] at he
  exact sub_eq_zero.mp he.symm

theorem d_increasing (Λ : n.Partition) (h : m+1 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) : Increasing ν (d Λ h ν) := by
  apply mark_increasing Λ Cov.Z _ h hp
  intro r he μ ht
  subst n
  have hm : μ = Λ := by
    by_contra hn
    exact ht (by rw [paths_self,ite_eq_right hn])
  subst μ
  intro ρ hρ τ hτ hle
  change d Λ _ _ ρ ≤ d Λ _ _ τ
  rw [d_terminal hρ,d_terminal hτ]
  exact hle

theorem slope_nonneg (Λ : n.Partition) (h : m+1 ≤ n) {ν : (m+1).Partition}
    (hp : paths ν Λ ≠ 0) {ρ τ : m.Partition} (hρ : ρ ∈ parents ν) (hτ : τ ∈ parents ν) :
    0 ≤ (d Λ h ν ρ - d Λ h ν τ) / (c ρ ν - c τ ν) := by
  rcases le_total (c τ ν) (c ρ ν) with he | he
  · exact div_nonneg (sub_nonneg.mpr (d_increasing Λ h hp τ hτ ρ hρ he)) (sub_nonneg.mpr he)
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (d_increasing Λ h hp ρ hρ τ hτ he))
    (sub_nonpos.mpr he)

end OrdinaryLieb.Exchange
