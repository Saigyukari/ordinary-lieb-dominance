module
public import OrdinaryLieb.Tower

/-! Removing the unobserved degrees of freedom. For a subgroup-invariant
observable, compression to a fixed subgroup type gives a scalar after
partial trace. This is used without choosing any tableau basis. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {m n : ℕ}

def centralSum (x : A m) := ∑ g : SG m, U g * x * U g⁻¹

theorem centralSum_comm (x y : A m) : Commute (centralSum x) y := by
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    change centralSum x * U a = U a * centralSum x
    rw [centralSum,sum_mul,mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
    intro g
    change _ = U (a*g) * x * U (a*g)⁻¹ * U a
    rw [map_mul U a g,mul_assoc _ (U (a*g)⁻¹),← map_mul U (a*g)⁻¹ a, mul_inv_rev,
        mul_assoc g⁻¹,inv_mul_cancel,mul_one]
    simp only [mul_assoc]
  | add _ _ hx hy => exact hx.add_right hy
  | smul _ _ hx => exact hx.smul_right _

theorem tr_centralSum (μ : m.Partition) (x : A m) :
    tr μ (centralSum x) = (Fintype.card (SG m) : ℝ) * tr μ x := by
  have h := tr_orbit μ x 1
  rw [centralSum,map_sum]
  simpa only [one_mul,tr_one,mul_one] using h

theorem compress (h : m ≤ n) (μ : m.Partition) (x : A m) (y : A n)
    (hy : ∀ z, Commute y (incl h z)) :
    reg (y * incl h (P μ * x)) = reg (y * incl h (P μ)) * tr μ x := by
  have he (g : SG m) : reg (y * incl h (P μ * (U g * x * U g⁻¹))) =
      reg (y * incl h (P μ * x)) := by
    rw [← mul_assoc,← mul_assoc,(P_comm μ (U g)).eq,mul_assoc (U g) (P μ) x,
      map_mul (incl h) _ (U g⁻¹),map_mul (incl h) (U g) _,← mul_assoc,← mul_assoc,(hy (U g)).eq,
      mul_assoc (incl h (U g)),incl_U,incl_U,map_inv (extend h),reg_conj]
  have ht : reg (y * incl h (P μ * centralSum x)) =
      (Fintype.card (SG m) : ℝ) * reg (y * incl h (P μ * x)) := by
    simp only [centralSum,mul_sum,map_sum,he,sum_const,card_univ,nsmul_eq_mul]
  rw [P_central μ (centralSum_comm x),tr_centralSum,map_smul,mul_smul_comm,
    map_smul,smul_eq_mul,mul_assoc] at ht
  apply mul_left_cancel₀ (by positivity : (Fintype.card (SG m) : ℝ) ≠ 0)
  rw [← ht,mul_comm (tr μ x)]

theorem compress_P (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (x : A m) :
    reg (P ν * incl h (P μ * x)) = pl ν * down ν μ * tr μ x := by
  rw [compress h μ x _ (fun _ => P_comm ν _), reg_P_mul, tr_incl_P]

theorem tr_compress (h : m ≤ n) (μ : m.Partition) (ν : n.Partition) (x : A m) :
    tr ν (incl h (P μ * x)) = down ν μ * tr μ x := by
  apply mul_left_cancel₀ (pl_pos ν).ne'
  rw [← reg_P_mul,compress_P,mul_assoc]

theorem compress_inside (h : m ≤ n) (μ : m.Partition) (x : A m) (y : A n)
    (hy : ∀ z, Commute y (incl h z)) :
    reg (y * incl h (P μ) * incl h x) = reg (y * incl h (P μ)) * tr μ x := by
  rw [mul_assoc,← map_mul,compress h μ _ _ hy]

end OrdinaryLieb.Exchange
