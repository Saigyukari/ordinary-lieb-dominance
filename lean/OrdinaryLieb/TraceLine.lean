module
public import OrdinaryLieb.Compression

/-! A rank-one corner criterion using only the coefficient trace. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

theorem reg_adj (x : GA G) : reg (dag x) = reg x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => change reg (dag (U g)) = reg (U g);rw [dag_U,reg_U,reg_U, inv_eq_one]
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul a x hx => simp only [map_smul,hx]

theorem reg_pair (x y : GA G) : reg (x*dag y) = reg (y*dag x) := by
  rw [← reg_adj (x*dag y),dag_mul,dag_dag]

theorem trace_line {p : GA G} (hp : Proj p) (hr : 0 < reg p)
    (D : G → GA G) {c : ℝ} (hc : 0 < c)
    (hd : ∀ g, reg (D g*dag (D g)) = c*atG g (D g))
    (he : ∀ g, reg (D g*dag p) = c*atG g p)
    (hs : ∑ g, atG g (D g) = c)
    {y : GA G} (hy : ∀ g, reg (D g*dag y) = c*atG g y) :
    y = (reg (p*dag y)/reg p) • p := by
  let a (g : G) := c*atG g p/reg p
  let z (g : G) := D g - a g • p
  have hz (g : G) : reg (z g * dag (z g)) =
      c*atG g (D g) - (c^2/reg p)*(atG g p)^2 := by
    simp only [z,map_sub,map_smul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_eq_mul,
      hd,reg_pair p (D g),he]
    rw [hp.self,hp.square]
    unfold a
    field_simp
    ring
  have hh : ∑ g, reg (z g * dag (z g)) = 0 := by
    simp_rw [hz]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hs,← reg_norm,hp.self,hp.square,div_mul_cancel₀ _ hr.ne',
      sq,sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => reg_nonneg (z i))).mp hh
  apply ext
  intro g
  have h1 : D g = a g • p := sub_eq_zero.mp (reg_faithful _ (h0 g (mem_univ _)))
  have h := hy g
  rw [h1,smul_mul_assoc,map_smul,smul_eq_mul] at h
  rw [map_smul,smul_eq_mul]
  apply mul_left_cancel₀ hc.ne'
  rw [← h]
  unfold a
  ring

end OrdinaryLieb.Exchange
