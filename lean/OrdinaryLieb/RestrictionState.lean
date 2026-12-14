module
public import OrdinaryLieb.ShapeBounds
public import OrdinaryLieb.Second

/-! Restricting a conditional state to a second set of labels.
The conditioning projector need not commute with the second group algebra. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
variable {k m n : ℕ} {Λ : n.Partition} {p : A n}

def placed (h : k ≤ n) (g : SG n) : A k →ₐ[ℝ] A n :=
  induce ((MulAut.conj g).toMonoidHom.comp (extend h))

theorem placed_eq (h : k ≤ n) (g : SG n) (x : A k) :
    placed h g x = U g * incl h x * U g⁻¹ := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    change placed h g (U σ) = U g * incl h (U σ) * U g⁻¹
    rw [placed,induce_U,incl_U,← map_mul,← map_mul]
    rfl
  | add _ _ hx hy => rw [map_add,hx,hy,map_add,mul_add,add_mul]
  | smul _ _ hx => rw [map_smul,hx,map_smul,mul_smul_comm,smul_mul_assoc]

theorem placed_T (h : k ≤ n) (g : SG n) (i j : Fin k) :
    placed h g (T i j) = T (g (i.castLE h)) (g (j.castLE h)) := by
  rw [placed_eq,incl_T,U_T,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem tr_placed (h : k ≤ n) (g : SG n) (ν : k.Partition) (Λ : n.Partition) :
    tr Λ (placed h g (P ν)) = down Λ ν := by
  rw [placed_eq,tr_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,tr_incl_P]

def substate (Λ : n.Partition) (p : A n) (h : k ≤ n) (g : SG n) : A k →ₗ[ℝ] ℝ :=
  (cond Λ p).comp (placed h g).toLinearMap

theorem substate_def (h : k ≤ n) (g : SG n) (x : A k) :
    substate Λ p h g x = cond Λ p (placed h g x) := rfl

theorem substate_one (ht : tr Λ p ≠ 0) (h : k ≤ n) (g : SG n) :
    substate Λ p h g 1 = 1 := by rw [substate_def,map_one,cond_one _ ht]

theorem substate_nonneg (hp : Proj p) (h : k ≤ n) (g : SG n) {q : A k} (hq : Proj q) :
    0 ≤ substate Λ p h g q := cond_proj _ hp (hq.map _)

theorem substate_support (h : k ≤ n) (g : SG n) (ν : k.Partition) (x : A k)
    (hp : paths ν Λ = 0) : substate Λ p h g (P ν*x) = 0 := by
  have he : tr Λ (placed h g (P ν)) = 0 := by
    simp [tr_placed,down,hp]
  have hP : Proj (placed h g (P ν)) := (P_proj ν).map _
  rw [substate_def,cond_def,map_mul (placed h g),tr_comm,mul_assoc,tr_null Λ hP he,mul_zero]

theorem substate_C_bound (hp : Proj p) (ht : tr Λ p ≠ 0) (h : k ≤ n) (g : SG n)
    (a : ℝ) (ha : ∀ ν : k.Partition, paths ν Λ ≠ 0 → |2 * (contentSum ν:ℝ)| ≤ a) :
    |2 * substate Λ p h g (C k)| ≤ a := by
  let F := substate Λ p h g
  have hc : C k = ∑ ν : k.Partition, (contentSum ν:ℝ) • P ν := by
    simp_rw [← P_C,← sum_mul,sum_P,one_mul]
  change |2 * F (C k)| ≤ a
  have he : (∑ ν : k.Partition, F (P ν)) = 1 := by
    rw [← map_sum,sum_P,substate_one ht]
  rw [hc,map_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  nth_rw 1 [← mul_one a,← he,mul_sum]
  apply sum_le_sum
  intro ν _
  have hn : 0 ≤ F (P ν) := substate_nonneg hp _ _ (P_proj _)
  rw [map_smul,smul_eq_mul,← mul_assoc,abs_mul,abs_of_nonneg hn]
  by_cases hz : paths ν Λ = 0
  · have hf : F (P ν) = 0 := by
      simpa only [mul_one] using substate_support (p := p) h g ν 1 hz
    rw [hf,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (ha _ hz) hn

/-- Check a quadratic on the spectrum to bound its conditional expectation. -/
theorem substate_quadratic (hp : Proj p) (ht : tr Λ p ≠ 0)
    (h : m+1 ≤ n) (g : SG n) (a b t : ℝ)
    (he : ∀ (μ : (m+1).Partition), paths μ Λ ≠ 0 →
      ∀ ρ ∈ parents μ, 0 ≤ a*(c ρ μ)^2 + b*c ρ μ + t) :
    0 ≤ a*substate Λ p h g (J m*J m) + b*substate Λ p h g (J m) + t := by
  let F := substate Λ p h g
  have hf (x : A (m+1)) : F x = ∑ μ : (m+1).Partition, ∑ ρ ∈ parents μ, F (E ρ μ*x) := by
    simp_rw [← map_sum,← sum_mul,sum_edges,one_mul]
  have hs : (∑ μ : (m+1).Partition, ∑ ρ ∈ parents μ, F (E ρ μ)) = 1 := by
    simp only [← map_sum,sum_edges]
    exact substate_one ht _ _
  change 0 ≤ a*F _ + b*F _ + t
  rw [hf,hf (J m),← mul_one t,← hs]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_nonneg fun μ _ => sum_nonneg fun ρ hρ => ?_
  rw [← mul_assoc (E ρ μ),E_J,smul_mul_assoc,E_J,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  by_cases hz : paths μ Λ = 0
  · have h0 : F (E ρ μ) = 0 := substate_support _ _ μ _ hz
    simp [h0]
  have hq : 0 ≤ F (E ρ μ) := substate_nonneg hp h g (E_proj _ _)
  exact (mul_nonneg (he μ hz ρ hρ) hq).trans_eq (by ring)

end OrdinaryLieb.Exchange
