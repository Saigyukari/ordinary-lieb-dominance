module
public import OrdinaryLieb.FilledNumber

/-! Compressing a horizontal Jucys product between two pure powers gives
a falling product in a single number operator. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

open Function
variable (u v : D → ℂ)
omit [Fintype D] [DecidableEq D] in
theorem power_update (w : Words n D) (i : Fin n) (a : D) :
    v (w i) * power v n (update w i a) = v a * power v n w := by
  rw [power,power,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => v (w j)) (mem_univ i),
    update_self,mul_left_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem number_power (n : ℕ) :
    number u v n *ᵥ power v n = ((n:ℂ)*ip u v) • power v n := by
  funext w
  have he (i : Fin n) : v (w i) * ∑ a, conj (u a) * power v n (update w i a) =
      ip u v * power v n w := by
    rw [ip_eq,mul_sum,sum_mul]
    exact sum_congr rfl fun a _ => by rw [mul_left_comm,power_update,mul_assoc]
  simp only [number_at,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem number_tens (y : Ket m D) (f : Ket k D) :
    number u v (m+k) *ᵥ tens y f =
      tens (number u v m *ᵥ y) f + tens y (number u v k *ᵥ f) := by
  apply app_ext
  intro i j
  rw [number_at,Fin.sum_univ_add,Pi.add_apply,tens_app,tens_app,number_at,number_at]
  simp only [Fin.append_left,Fin.append_right,update_left,update_right,tens_app,sum_mul,mul_sum,
    mul_assoc]
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def step (m : ℕ) (x : ℝ) : Mat m D :=
  (((x:ℂ) * ip u v) • (1:Mat m D)) - number u v m

def kernel (m : ℕ) (t : ℝ) : ℕ → Mat m D
  | 0 => 1
  | r+1 => kernel m t r * step u v m (t-r)

theorem power_step (y : Ket m D) (t : ℝ) (r : ℕ) :
    br u (run (t • (1:A (m+r+1))-Exchange.J (m+r)) (pad v (tens y (power v r)))) =
    tens (step u v m (t-r) *ᵥ y) (power v r) := by
  rw [br_step,number_tens,number_power,step,sub_mulVec,smul_mulVec,one_mulVec]
  apply app_ext
  intro i j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,tens_app,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_natCast]
  ring

theorem kernel_ip (y z : Ket m D) (t : ℝ) (r : ℕ) :
    ip (tens y (power u r)) (run (jm (cut m r) t) (tens z (power v r))) =
      ip y (kernel u v m t r *ᵥ z) := by
  induction r generalizing z with
  | zero => rw [kernel,one_mulVec,tens_power_zero,tens_power_zero,jm_refl,run_one]
  | succ r ih =>
    have hc := ((Commute.smul_left (Commute.one_left (nextAlg (jm (cut m r) t))) t).sub_left
      (J_comm _)).eq
    rw [jm_last (cut m r),hc,tens_power_succ,tens_power_succ,run_mul,ip_pad,
      br_next,power_step,ih,kernel,mulVec_mulVec]

end OrdinaryLieb.Slots
