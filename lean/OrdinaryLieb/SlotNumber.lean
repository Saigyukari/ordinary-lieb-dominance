module
public import OrdinaryLieb.HoleMap

/-! The one-body operator |v⟩⟨u| at a single place and on the whole tensor. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open Function
variable (u v : D → ℂ)
def siteLin (i : Fin n) : Ket n D →ₗ[ℂ] Ket n D where
  toFun y w := v (w i) * ∑ a, conj (u a) * y (update w i a)
  map_add' x y := by funext w;simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext w
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    simp only [mul_left_comm _ c,← mul_sum]

def op (i : Fin n) : Mat n D := LinearMap.toMatrix' (siteLin u v i)

theorem op_at (i : Fin n) (y : Ket n D) (w : Words n D) :
    (op u v i *ᵥ y) w = v (w i) * ∑ a, conj (u a) * y (update w i a) := by
  rw [op,LinearMap.toMatrix'_mulVec];rfl

theorem op_sq (i : Fin n) : op u v i * op u v i = ip u v • op u v i := by
  apply mulVec_injective
  funext y w
  rw [← mulVec_mulVec,smul_mulVec,Pi.smul_apply,smul_eq_mul,op_at,op_at,ip_eq]
  simp only [op_at,update_self,update_idem,← mul_assoc,← sum_mul]
  ring

theorem op_comm (i j : Fin n) : Commute (op u v i) (op u v j) := by
  by_cases h : i=j
  · subst j;exact Commute.refl _
  apply mulVec_injective
  funext y w
  simp only [← mulVec_mulVec,op_at,update_of_ne h,update_of_ne (Ne.symm h),update_comm h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def number (n : ℕ) := ∑ i : Fin n, op u v i
theorem number_at (y : Ket n D) (w : Words n D) :
    (number u v n *ᵥ y) w = ∑ i : Fin n, v (w i) * ∑ a, conj (u a) * y (update w i a) := by
  simp only [number,sum_mulVec,Finset.sum_apply,op_at]

omit [Fintype D] [DecidableEq D] in
theorem update_left (w : Words m D) (z : Words k D) (i : Fin m) (a : D) :
    update (Fin.append w z) (i.castAdd k) a = Fin.append (update w i a) z := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    by_cases h : j=i
    · subst j;simp
    rw [update_of_ne (Fin.castAdd_injective _ _ |>.ne h),Fin.append_left,Fin.append_left,update_of_ne h]
  | right j => rw [update_of_ne (by simp [ne_eq,Fin.ext_iff];omega),Fin.append_right,Fin.append_right]

omit [Fintype D] [DecidableEq D] in
theorem update_right (w : Words m D) (z : Words k D) (i : Fin k) (a : D) :
    update (Fin.append w z) (i.natAdd m) a = Fin.append w (update z i a) := by
  funext j
  induction j using Fin.addCases with
  | left j => rw [update_of_ne (by simp [ne_eq,Fin.ext_iff];omega),Fin.append_left,Fin.append_left]
  | right j =>
    by_cases h : j=i
    · subst j;simp
    rw [update_of_ne (Fin.natAdd_injective _ _ |>.ne h),Fin.append_right,Fin.append_right,update_of_ne h]

theorem number_curve (ψ : Ket (m+k) D) :
    number u v k * curve ψ + curve ψ * (number u v m)ᵀ = curve (number u v (m+k) *ᵥ ψ) := by
  ext i j
  rw [Matrix.add_apply,show (number u v k * curve ψ) i j =
    (number u v k *ᵥ (fun w => ψ (Fin.append j w))) i from rfl]
  have e : (curve ψ * (number u v m)ᵀ) i j =
      (number u v m *ᵥ (fun w => ψ (Fin.append w i))) j := by
    rw [Matrix.mul_apply,mulVec,dotProduct]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e,number_at,number_at,curve,Matrix.of_apply,number_at,Fin.sum_univ_add,add_comm]
  simp only [Fin.append_left,Fin.append_right,update_left,update_right]

end OrdinaryLieb.Slots
