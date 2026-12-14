module
public import OrdinaryLieb.TraceLine

/-! Sandwich a symmetric-group operator between two equal copies of
a projection and average over the initial labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {m n : ℕ} {p y : A n} {h : m ≤ n}

def Fixed (h : m ≤ n) (x : A n) := ∀ z, Commute x (incl h z)

def corner (h : m ≤ n) (p : A n) (g : SG n) :=
  ∑ k : SG m, incl h (U k)*p*U g*p*incl h (U k⁻¹)

theorem fixed_of_group (h : m ≤ n) (x : A n) (hx : ∀ k, Commute x (incl h (U k))) :
    Fixed h x := by
  intro z
  induction z using MonoidAlgebra.induction_on with
  | of g => exact hx g
  | add a b ha hb => rw [map_add];exact ha.add_right hb
  | smul r a ha => rw [map_smul];exact ha.smul_right _

theorem fixed_corner (h : m ≤ n) (p : A n) (g : SG n) : Fixed h (corner h p g) := by
  apply fixed_of_group
  intro l
  change corner h p g * incl h (U l) = incl h (U l) * corner h p g
  rw [corner,sum_mul,mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft l)
  intro k
  change _ = incl h (U (l*k))*p*U g*p*incl h (U (l*k)⁻¹)*incl h (U l)
  rw [mul_inv_rev,map_mul U l,map_mul (incl h) (U l)]
  simp only [mul_assoc,← map_mul (incl h),← map_mul U,inv_mul_cancel,mul_one]
  rw [map_mul U l,map_mul (incl h),mul_assoc]

theorem corner_left (hp : Proj p) (hf : Fixed h p) (g : SG n) :
    p*corner h p g = corner h p g := by
  rw [corner,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [← mul_assoc]
  rw [(hf (U k)).eq,mul_assoc _ p p,hp.square]

theorem corner_right (hp : Proj p) (hf : Fixed h p) (g : SG n) :
    corner h p g*p = corner h p g := by
  rw [corner,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc _ (incl h (U k⁻¹)) p,← (hf (U k⁻¹)).eq,← mul_assoc _ p (incl h _),mul_assoc _ p p,hp.square]

theorem corner_reg (hy : Fixed h y) (h1 : p*y = y) (h2 : y*p = y)
    (hp : Proj p) (g : SG n) :
    reg (corner h p g*dag y) = (Fintype.card (SG m):ℝ)*atG g y := by
  have he (k : SG m) : reg (incl h (U k)*p*U g*p*incl h (U k⁻¹)*dag y) = atG g y := by
    rw [reg_pair,dag_mul,dag_incl,dag_U,inv_inv,dag_mul,hp.self,dag_mul,dag_U,
      dag_mul,dag_incl,dag_U,hp.self]
    simp only [← mul_assoc]
    rw [(hy (U k)).eq,mul_assoc _ y p,h2,reg_comm]
    simp only [← mul_assoc]
    rw [← map_mul (incl h),← map_mul U,inv_mul_cancel,map_one,map_one,one_mul,reg_comm,
      ← mul_assoc,h1,reg_right]
  simp only [corner,sum_mul,map_sum,he,sum_const,card_univ,nsmul_eq_mul]

theorem corner_scalar (hp : Proj p) (hf : Fixed h p) (hr : 0 < reg p)
    (ht : ∑ g, atG g (corner h p g) = (Fintype.card (SG m):ℝ))
    (hy : Fixed h y) (h1 : p*y = y) (h2 : y*p = y) :
    y = (reg y/reg p) • p := by
  have he := trace_line hp hr (corner h p) (by positivity)
    (fun g => corner_reg (fixed_corner _ _ _) (corner_left hp hf g)
      (corner_right hp hf g) hp g)
    (corner_reg hf hp.square hp.square hp) ht (corner_reg hy h1 h2 hp)
  rw [reg_pair,hp.self,h2] at he
  exact he

end OrdinaryLieb.Exchange
