module
public import OrdinaryLieb.SlotNumber

/-! Pure symmetric powers and the one-slot compression of a Jucys operator. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

open Function
variable (u v : D → ℂ)
def power (v : D → ℂ) (k : ℕ) : Ket k D := fun w => ∏ i, v (w i)
def pad (v : D → ℂ) (y : Ket n D) : Ket (n+1) D := fun w => y (Fin.init w) * v (w (Fin.last n))

@[simp] theorem pad_push (y : Ket n D) (w : Words n D) (a : D) :
    pad v y (push w a) = y w * v a := by rw [pad,push_out,show Fin.init (push w a) = w from
      Fin.init_snoc (α:=fun _ => D) a w]
theorem power_push (w : Words n D) (a : D) : power v (n+1) (push w a) = power v n w * v a := by
  simp only [power,Fin.prod_univ_castSucc,push_in,push_out]
theorem power_tens (m k : ℕ) : tens (power v m) (power v k) = power v (m+k) := by
  funext w;conv_rhs => rw [power,Fin.prod_univ_add]
  rfl

theorem tens_power_succ (y : Ket m D) (k : ℕ) :
    tens y (power v (k+1)) = pad v (tens y (power v k)) := by
  apply app_ext
  intro i z
  obtain ⟨⟨a,w⟩,rfl⟩ := (Fin.snocEquiv (n:=k) fun _ => D).surjective z
  change tens y (power v (k+1)) (Fin.append (m:=m) (n:=k+1) i (push w a)) = pad v (tens y (power v k)) (Fin.append (m:=m) (n:=k+1) i (push w a))
  rw [tens_app,power_push,show Fin.append (m:=m) (n:=k+1) i (push w a) = push (Fin.append i w) a
    from Fin.append_snoc _ _ _,pad_push,tens_app,mul_assoc]

theorem tens_power_zero (y : Ket m D) : tens y (power v 0) = y := by
  funext i
  rw [tens,power,Fintype.prod_empty,mul_one];rfl

variable [Fintype D]
def br (u : D → ℂ) {n : ℕ} (x : Ket (n+1) D) : Ket n D :=
  fun w => ∑ a, conj (u a) * x (push w a)

theorem ip_pad (y : Ket n D) (x : Ket (n+1) D) : ip (pad u y) x = ip y (br u x) := by
  simp only [ip_eq,sum_push,br,pad_push,map_mul,mul_sum,mul_assoc]
theorem br_pad (y : Ket n D) : br u (pad v y) = ip u v • y := by
  funext w
  simp only [br,pad_push,ip_eq,Pi.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem ip_power (n : ℕ) : ip (power u n) (power v n) = ip u v ^ n := by
  induction n with
  | zero => simp [ip_eq,power]
  | succ n ih =>
    have h (x : D → ℂ) : power x (n+1) = pad x (power x n) :=
      push_ext fun w a => by rw [power_push,pad_push]
    rw [h,h,ip_pad,br_pad,ip_smul,ih,pow_succ']

variable [DecidableEq D]
theorem br_next (x : A n) (w : Ket (n+1) D) : br u (run (nextAlg x) w) = run x (br u w) := by
  funext i
  simp only [br,run_next]
  simp only [run,mulVec,dotProduct,br,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem br_J (y : Ket n D) : br u (run (Exchange.J n) (pad v y)) = number u v n *ᵥ y := by
  funext w
  simp only [br,J_jumps,run_sum,Finset.sum_apply,run_U,push_jump,pad_push,number_at,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem br_step (t : ℝ) (y : Ket n D) :
    br u (run (t • (1:A (n+1)) - Exchange.J n) (pad v y)) =
    ((t:ℂ)*ip u v) • y - number u v n *ᵥ y := by
  rw [run_sub,run_smul,run_one,← br_J u v,mul_smul,← br_pad u v]
  funext i
  simp only [br,Pi.sub_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,mul_sub,
    sum_sub_distrib,mul_sum,mul_left_comm _ (t:ℂ)]

end OrdinaryLieb.Slots
