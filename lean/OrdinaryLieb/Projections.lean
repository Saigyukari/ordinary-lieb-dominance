module
public import OrdinaryLieb.ExchangeAlgebra

/-! Orthogonal projection calculus for the regular trace. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset
open scoped Classical
variable {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] {p q : GA G}

structure Proj (p : GA G) : Prop where
  self : dag p = p
  square : p*p = p

theorem Proj.one : Proj (1 : GA G) := ⟨dag_one,one_mul _⟩

theorem Proj.nonneg (hp : Proj p) : 0 ≤ reg p := by
  simpa only [hp.self, hp.square] using reg_nonneg p

theorem Proj.zero (hp : Proj p) (h : reg p = 0) : p = 0 := by
  apply reg_faithful
  rw [hp.self,hp.square,h]

theorem Proj.mul (hp : Proj p) (hq : Proj q) (e : Commute p q) : Proj (p*q) where
  self := by rw [dag_mul,hp.self,hq.self,e.eq]
  square := by
    rw [mul_assoc,← mul_assoc q p q, ← e.eq, mul_assoc p q q, hq.square,← mul_assoc,hp.square]

theorem Proj.map (e : G →* H) (hp : Proj p) : Proj (induce e p) where
  self := by rw [dag_induce,hp.self]
  square := by rw [← map_mul,hp.square]

theorem reg_sandwich (hp : Proj p) (x : GA G) : reg (p * x * p) = reg (p * x) := by
  rw [reg_comm,← mul_assoc,hp.square]

theorem reg_cross_nonneg (hp : Proj p) (hq : Proj q) : 0 ≤ reg (p*q) := by
  have h := reg_nonneg (p*q)
  rw [dag_mul,hp.self,hq.self,← mul_assoc,mul_assoc p q q,hq.square,
    reg_sandwich hp] at h
  exact h

theorem cross_zero (hp : Proj p) (hq : Proj q) (h : reg (p*q) = 0) : p*q = 0 := by
  apply reg_faithful
  rw [dag_mul,hp.self,hq.self,← mul_assoc,mul_assoc p q q,hq.square,reg_sandwich hp,h]

theorem reg_cs (x y : GA G) :
    reg (x * dag y)^2 ≤ reg (x * dag x) * reg (y * dag y) := by
  have e : reg (y * dag x) = reg (x * dag y) := by
    have e (x : GA G) : reg (dag x) = reg x := by
      rw [dag, integrate_def,map_sum]
      simp only [map_smul,reg_U, inv_eq_one, smul_eq_mul, mul_ite, mul_one, mul_zero,
        sum_ite_eq',mem_univ,ite_true]
    rw [← e (x * dag y), dag_mul,dag_dag]
  by_cases h : reg (y * dag y) = 0
  · have := reg_faithful y h
    rw [this,map_zero,mul_zero,mul_zero,map_zero,sq,zero_mul,mul_zero]
  have hy := lt_of_le_of_ne (reg_nonneg y) (Ne.symm h)
  have t := reg_nonneg (reg (y * dag y) • x - reg (x * dag y) • y)
  simp only [map_sub,map_smul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_eq_mul,e] at t
  apply le_of_mul_le_mul_left _ hy
  nlinarith only [t]

theorem reg_moment (hp : Proj p) {x : GA G} (hx : dag x = x) :
    reg (p * x)^2 ≤ reg p * reg (p * (x*x)) := by
  have h := reg_cs p (p*x)
  rw [dag_mul,hx,hp.self,hp.square, ← mul_assoc, reg_sandwich hp,
    ← mul_assoc,mul_assoc p x x,reg_sandwich hp] at h
  exact h

omit [Fintype G] in
theorem reg_conj (g : G) (x : GA G) :
    reg (U g * x * U g⁻¹) = reg x := by
  rw [reg_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

end OrdinaryLieb.Exchange
