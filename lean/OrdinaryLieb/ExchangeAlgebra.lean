module
public import OrdinaryLieb.Branching

/-! A real finite group algebra with its faithful regular trace.
All calculations use the unscaled coefficient of the identity. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset
open scoped Classical

abbrev GA (G : Type*) [Group G] := MonoidAlgebra ℝ G

variable {G H : Type*} [Group G] [Group H]

abbrev U := MonoidAlgebra.of ℝ G

def atG (g : G) : GA G →ₗ[ℝ] ℝ :=
  (Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem atG_def (g : G) (x : GA G) : atG g x = x.coeff g := rfl

abbrev reg : GA G →ₗ[ℝ] ℝ := atG 1

theorem ext {x y : GA G} (h : ∀ g, atG g x = atG g y) : x = y :=
  MonoidAlgebra.ext (Finsupp.ext h)

theorem atG_U (g h : G) : atG g (U h) = if h = g then 1 else 0 := by
  rw [atG_def, U, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

@[simp] theorem reg_U (g : G) : reg (U g) = if g = 1 then 1 else 0 := atG_U _ _

@[simp] theorem reg_one : reg (1 : GA G) = 1 := by
  rw [← map_one (U (G := G)), reg_U, ite_eq_left rfl]

theorem reg_right (x : GA G) (g : G) : reg (x * U g⁻¹) = atG g x := by
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    change reg (U h * U g⁻¹) = atG g (U h)
    rw [← map_mul, reg_U, atG_U,mul_inv_eq_one]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add]
  | smul r x hx => rw [smul_mul_assoc,map_smul,hx,map_smul]

theorem reg_comm (x y : GA G) : reg (x*y) = reg (y*x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      change reg (U g * U h) = reg (U h * U g)
      rw [← map_mul,← map_mul,reg_U,reg_U]
      have e : g*h = 1 ↔ h*g = 1 := by
        constructor <;> intro h1 <;> rw [eq_inv_of_mul_eq_one_left h1, mul_inv_cancel]
      simp only [e]
    | add x y hx hy => rw [mul_add,add_mul,map_add,map_add,hx,hy]
    | smul r x hx => rw [mul_smul_comm,smul_mul_assoc,map_smul,map_smul,hx]
  | add x y hx hy => rw [add_mul,mul_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,hx]

def induce (e : G →* H) : GA G →ₐ[ℝ] GA H := MonoidAlgebra.mapDomainAlgHom ℝ ℝ e

@[simp] theorem induce_U (e : G →* H) (g : G) : induce e (U g) = U (e g) := by
  rw [induce,MonoidAlgebra.mapDomainAlgHom_apply, U, U, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply,MonoidAlgebra.mapDomain_single]

theorem reg_induce (e : G →* H) (he : Function.Injective e) (x : GA G) :
    reg (induce e x) = reg x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change reg (induce e (U g)) = reg (U g)
    rw [induce_U, reg_U, reg_U]
    simp [map_eq_one_iff e he]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | smul r x hx => rw [map_smul,map_smul,hx,map_smul]

variable [Fintype G]

def integrate {M : Type*} [AddCommGroup M] [Module ℝ M] (f : G → M) :
    GA G →ₗ[ℝ] M where
  toFun x := ∑ g, atG g x • f g
  map_add' x y := by simp only [map_add, add_smul, sum_add_distrib]
  map_smul' r x := by simp only [map_smul, smul_sum, RingHom.id_apply, smul_assoc]

theorem integrate_def {M : Type*} [AddCommGroup M] [Module ℝ M] (f : G → M)
    (x : GA G) : integrate f x = ∑ g, atG g x • f g := rfl

@[simp] theorem integrate_U {M : Type*} [AddCommGroup M] [Module ℝ M] (f : G → M)
    (g : G) : integrate f (U g) = f g := by
  simp only [integrate_def,atG_U,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

theorem expand (x : GA G) : ∑ g, atG g x • U g = x := by
  apply ext
  intro g
  simp only [map_sum,map_smul,atG_U,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

def dag : GA G →ₗ[ℝ] GA G := integrate (fun g => U g⁻¹)

@[simp] theorem dag_U (g : G) : dag (U g) = U g⁻¹ := integrate_U _ _

@[simp] theorem dag_one : dag (1 : GA G) = 1 := by
  rw [← map_one (U (G := G)),dag_U,inv_one]

@[simp] theorem dag_dag (x : GA G) : dag (dag x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact (show dag (dag (U g)) = U g by rw [dag_U,dag_U,inv_inv])
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul r x hx => rw [map_smul,map_smul,hx]

@[simp] theorem dag_mul (x y : GA G) : dag (x*y) = dag y * dag x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      change dag (U g * U h) = dag (U h) * dag (U g)
      rw [← map_mul,dag_U,dag_U,dag_U,mul_inv_rev,map_mul]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,add_mul]
    | smul r x hx => rw [mul_smul_comm,map_smul,hx,map_smul,smul_mul_assoc]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,mul_add]
  | smul r x hx => rw [smul_mul_assoc,map_smul,hx,map_smul,mul_smul_comm]

@[simp] theorem dag_induce [Fintype H] (e : G →* H) (x : GA G) :
    dag (induce e x) = induce e (dag x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change dag (induce e (U g)) = induce e (dag (U g))
    rw [induce_U,dag_U,dag_U,induce_U,map_inv e]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul r x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]

theorem reg_norm (x : GA G) : reg (x * dag x) = ∑ g, (atG g x)^2 := by
  rw [dag, integrate_def,Finset.mul_sum,map_sum]
  apply sum_congr rfl
  intro g _
  rw [mul_smul_comm,map_smul,reg_right,smul_eq_mul,sq]

theorem reg_nonneg (x : GA G) : 0 ≤ reg (x * dag x) := by
  rw [reg_norm]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem reg_faithful (x : GA G) (h : reg (x * dag x) = 0) : x = 0 := by
  rw [reg_norm] at h
  have he := (sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg (atG g x))).mp h
  exact ext fun g => by rw [map_zero, ← sq_eq_zero_iff, he g (mem_univ g)]

end OrdinaryLieb.Exchange
