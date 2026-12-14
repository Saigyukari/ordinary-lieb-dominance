module
public import OrdinaryLieb.HoleProjection
public import OrdinaryLieb.DualGram

/-! Finite tensor coordinates and the real permutation algebra acting
on complex tensors. The scalar product is conjugate-linear on the left. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D I K : Type} [Fintype I] [Fintype K] {m n : ℕ}

abbrev Words (n : ℕ) (D : Type) := Fin n → D
abbrev Ket (n : ℕ) (D : Type) := Words n D → ℂ
abbrev Mat (n : ℕ) (D : Type) := Matrix (Words n D) (Words n D) ℂ

def ip (u v : I → ℂ) := star u ⬝ᵥ v

theorem ip_eq (u v : I → ℂ) : ip u v = ∑ i, conj (u i)*v i := rfl
@[simp] theorem ip_self (u : I → ℂ) : ip u u = (energy u:ℂ) := by
  rw [ip,dotProduct_comm,Cap.aa_star]
theorem ip_conj (u v : I → ℂ) : conj (ip u v) = ip v u := by
  simp [ip_eq,map_sum,mul_comm]
theorem ip_zero (u : I → ℂ) : ip u 0 = 0 := by simp [ip]
theorem ip_add (u v w : I → ℂ) : ip u (v+w) = ip u v + ip u w := dotProduct_add _ _ _
theorem ip_sub (u v w : I → ℂ) : ip u (v-w) = ip u v - ip u w := dotProduct_sub _ _ _
theorem ip_smul (u v : I → ℂ) (a : ℂ) : ip u (a • v) = a * ip u v := dotProduct_smul _ _ _
theorem ip_smulR (u v : I → ℂ) (a : ℝ) :
    ip u (a • v) = (a:ℂ) * ip u v := by rw [← Complex.real_smul,ip,ip,dotProduct_smul]
theorem ip_sum {ι : Type*} (s : Finset ι) (f : ι → I → ℂ) (u : I → ℂ) :
    ip u (∑ i ∈ s, f i) = ∑ i ∈ s, ip u (f i) := dotProduct_sum _ _ _
theorem ip_move (M : Matrix K I ℂ) (u : I → ℂ) (v : K → ℂ) :
    ip (M *ᵥ u) v = ip u (Mᴴ *ᵥ v) := by
  rw [ip,ip,star_mulVec,dotProduct_mulVec]
theorem ip_zero_iff {u : I → ℂ} : energy u = 0 ↔ u = 0 := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; simp [energy]⟩
  have hh := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖u j‖).mp h i (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
theorem ip_ext {u v : I → ℂ} (h : ∀ w, ip w u = ip w v) : u=v := by
  have he : ip (u-v) (u-v) = 0 := by rw [ip_sub,h,sub_self]
  rw [ip_self,Complex.ofReal_eq_zero,ip_zero_iff] at he
  exact sub_eq_zero.mp he

variable [Fintype D] [DecidableEq D]
def shuffle (D : Type) [Fintype D] [DecidableEq D] : SG n →* Mat n D where
  toFun g := Matrix.of fun a b => if a ∘ g = b then 1 else 0
  map_one' := by
    ext a b
    simp only [Matrix.of_apply,Matrix.one_apply]
    rfl
  map_mul' g h := by
    ext a b
    simp only [Matrix.of_apply,Matrix.mul_apply,ite_mul,zero_mul,one_mul,
      sum_ite_eq,mem_univ,ite_true]
    rfl

def act (D : Type) [Fintype D] [DecidableEq D] {n : ℕ} : A n →ₐ[ℝ] Mat n D :=
  MonoidAlgebra.lift ℝ _ _ (shuffle D)

theorem act_U (g : SG n) (i j : Words n D) :
    act D (U g) i j = if i ∘ g = j then 1 else 0 := by
  rw [act,MonoidAlgebra.lift_of];rfl

theorem act_dag (x : A n) : act D (dag x) = (act D x)ᴴ := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change act D (dag (U g)) = (act D (U g))ᴴ
    ext i j
    rw [dag_U,act_U,conjTranspose_apply,act_U]
    have he : i ∘ ⇑g⁻¹ = j ↔ j ∘ ⇑g = i := by
      constructor
      · intro h;subst j;funext t;simp
      · intro h;subst i;funext t;simp
    simp only [he,apply_ite (star : ℂ → ℂ),star_one,star_zero]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy,conjTranspose_add]
  | smul _ _ hx => rw [map_smul,map_smul,map_smul,hx,conjTranspose_smul,star_trivial]

def run (x : A n) (u : Ket n D) := act D x *ᵥ u

theorem run_U (g : SG n) (u : Ket n D) (i : Words n D) : run (U g) u i = u (i ∘ g) := by
  simp only [run,mulVec,dotProduct,act_U,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem run_mul (x y : A n) (u : Ket n D) : run (x*y) u = run x (run y u) := by
  rw [run,run,run,map_mul,mulVec_mulVec]
@[simp] theorem run_one (u : Ket n D) : run 1 u = u := by rw [run,map_one,one_mulVec]
@[simp] theorem run_zero (u : Ket n D) : run 0 u = 0 := by rw [run,map_zero,zero_mulVec]
theorem run_add (x y : A n) (u : Ket n D) : run (x+y) u = run x u + run y u := by
  rw [run,run,run,map_add,add_mulVec]
theorem run_sub (x y : A n) (u : Ket n D) : run (x-y) u = run x u - run y u := by
  rw [run,run,run,map_sub,sub_mulVec]
theorem run_smul (a : ℝ) (x : A n) (u : Ket n D) : run (a • x) u = a • run x u := by
  rw [run,run,map_smul,smul_mulVec]
theorem run_sum {ι : Type*} (s : Finset ι) (x : ι → A n) (u : Ket n D) :
    run (∑ i ∈ s, x i) u = ∑ i ∈ s, run (x i) u := by simp only [run,map_sum,sum_mulVec]
theorem run_move (x : A n) (u v : Ket n D) : ip (run x u) v = ip u (run (dag x) v) := by
  rw [run,run,ip_move,act_dag]
theorem run_proj {p : A n} (hp : Proj p) (u : Ket n D) : ip u (run p u) = (energy (run p u):ℂ) := by
  rw [← ip_self,run_move,hp.self,← run_mul,hp.square]

end OrdinaryLieb.Slots
