module
public import OrdinaryLieb.SwitchTrace

/-! Exact convex rule for transporting a marked observable backwards
along an edge of a skew bridge. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m n : ℕ}

def mix (f : ℝ → ℝ) (a b : ℝ) :=
  f b + (a-b)⁻¹ ^ 2 * (f a - f b)

variable (Λ : n.Partition) (h : m+2 ≤ n) (ρ : m.Partition)
    {ν : (m+1).Partition} {μ : (m+2).Partition}

theorem tr_switch_mix (hν : ν ∈ parents μ) {v : A n}
    (hv : ∀ z, Commute v (incl (prev h) z)) (f : ℝ → ℝ)
    (hf : ∀ τ ∈ parents μ, observe Λ h μ v τ = f (c τ μ)) :
    tr Λ (incl h (switchOp ρ ν μ) * v) =
      tr Λ (incl h (D ρ ν μ)) * mix f (c ν μ) (c ρ ν) := by
  let w (τ : (m+1).Partition) := tr Λ (incl h (turn ρ ν τ μ))
  have hw : ∑ τ ∈ parents μ, w τ = tr Λ (incl h (D ρ ν μ)) := by
    have e := tr_switch_blocks Λ h ρ ν μ (v := 1) (fun _ => Commute.one_left _)
    simp only [mul_one,tr_switch_weight] at e
    exact e.symm
  have hs : w ν = K ρ ν μ ^ 2 * tr Λ (incl h (D ρ ν μ)) := by
    dsimp only [w]
    rw [turn_same,map_smul,map_smul,smul_eq_mul]
  have he (τ) (hτ : τ ∈ parents μ) : tr Λ (incl h (turn ρ ν τ μ) * v) =
      w τ * f (c ρ ν) + if τ = ν then w ν * (f (c ν μ) - f (c ρ ν)) else 0 := by
    rw [tr_turn_observe Λ h ρ μ hν hτ hv, hf τ hτ]
    change w τ * _ = _
    by_cases hne : τ = ν
    · subst τ; rw [ite_eq_left rfl]; ring
    rw [ite_eq_right hne,add_zero]
    by_cases hy : c τ μ = c ρ ν
    · rw [hy]
    dsimp only [w]
    rw [turn_none ρ μ hne hy,map_zero,map_zero,zero_mul,zero_mul]
  rw [tr_switch_blocks Λ h _ _ _ hv,sum_congr rfl he,sum_add_distrib,← sum_mul,hw,
    sum_ite_eq',ite_eq_left hν,hs,K,mix]
  ring

theorem tr_pullback (ν : (m+1).Partition) {f : Fin n → A n} (hf : Cov f) :
    tr Λ (tagE (prev h) ρ ν * f (marked (prev h))) =
      ∑ μ ∈ children ν, tr Λ (incl h (switchOp ρ ν μ) * f (marked h)) := by
  have ht : incl h (s m) * f (marked (prev h)) = f (marked h) * incl h (s m) := by
    have hne : marked (prev h) ≠ marked h := fun he => by
      have e := congrArg Fin.val he
      rw [val_marked,val_marked] at e; omega
    rw [incl_s,T_swap hne,hf,swap_apply_left]
  have hs : incl h (s m) * incl h (s m) = 1 := by rw [← map_mul,s_sq,map_one]
  simp only [switchOp,← map_sum,← sum_mul,← mul_sum,sum_D,map_mul (incl h), incl_prev]
  rw [mul_assoc _ (incl h (s m)) (f (marked h)),mul_assoc,tr_comm Λ (incl h (s m)),
    mul_assoc,mul_assoc,← ht,← mul_assoc (incl h (s m)),hs,one_mul]
  rfl

theorem tr_D_mass (hp : paths ν Λ ≠ 0) (hμ : μ ∈ children ν) :
    tr Λ (incl h (D ρ ν μ)) = down Λ ν * down ν ρ * bridge Λ ν μ := by
  have e := tr_D_mark Λ h ρ ν μ (y := 1) (fun _ => Commute.one_left _)
  rw [mul_one,mul_one,tag_tr,← step_mass hp hμ] at e
  rw [e]
  ring

theorem pullback {Λ : n.Partition} (hp : paths ν Λ ≠ 0) (hρ : ρ ∈ parents ν)
    {f : Fin n → A n} (hf : Cov f)
    (g : (m+2).Partition → ℝ → ℝ)
    (hg : ∀ μ ∈ children ν, paths μ Λ ≠ 0 →
      ∀ τ ∈ parents μ, mark Λ h μ f τ = g μ (c τ μ)) :
    mark Λ (prev h) ν f ρ =
      ∑ μ ∈ children ν, bridge Λ ν μ * mix (g μ) (c ν μ) (c ρ ν) := by
  apply mul_left_cancel₀ (mul_pos (mass_pos hp) (down_pos hρ)).ne'
  rw [mark,tag_mul,tr_pullback Λ h _ _ hf,mul_sum]
  apply sum_congr rfl
  intro μ hμ
  by_cases ht : paths μ Λ = 0
  · have he : tr Λ (incl h (switchOp ρ ν μ)) = 0 := by
      rw [tr_switch_weight, tr_D_mass Λ h ρ hp hμ, bridge,ht,Nat.cast_zero,zero_div,mul_zero]
    have hp' : Proj (switchOp ρ ν μ) := by
      constructor
      · rw [switchOp,dag_mul,dag_mul,s_dag,(D_proj _ _ _).self,← mul_assoc]
      simp only [switchOp,mul_assoc]
      rw [← mul_assoc (s m) (s m),s_sq,one_mul,← mul_assoc (D _ _ _), (D_proj _ _ _).square]
    have hpi : Proj (incl h (switchOp ρ ν μ)) := hp'.map _
    rw [tr_null Λ hpi he, bridge,ht,Nat.cast_zero,zero_div,zero_mul,mul_zero]
  rw [tr_switch_mix Λ h ρ (mem_parents.mpr (mem_children.mp hμ)) (tag_invariant h hf)
    (g μ) (hg μ hμ ht),tr_D_mass Λ h ρ hp hμ,mul_assoc]

end OrdinaryLieb.Exchange
