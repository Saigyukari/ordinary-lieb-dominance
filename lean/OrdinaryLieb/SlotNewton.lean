module
public import OrdinaryLieb.SlotMoments

/-! Newton expansion of the compressed polynomial. The coefficients
count marked sites without replacement. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

def coef (z : ℝ) (c : ℂ) (r j : ℕ) :=
  (r.descFactorial j:ℂ) * (falling z (r-j):ℂ) * c^(r-j)
def stay (z : ℝ) (c : ℂ) (r j : ℕ) := ((z:ℂ)-r+j) * c * coef z c r j
def gain (z : ℝ) (c : ℂ) (r j : ℕ) := ((j:ℂ)+1) * coef z c r j

theorem coef_zero (z : ℝ) (c : ℂ) (r : ℕ) : stay z c r 0 = coef z c (r+1) 0 := by
  simp only [stay,coef,Nat.sub_zero,Nat.descFactorial_zero,falling_succ,pow_succ]
  push_cast
  ring

theorem coef_top (z : ℝ) (c : ℂ) (r : ℕ) :
    gain z c r r = coef z c (r+1) (r+1) := by
  simp only [gain,coef,Nat.sub_self,Nat.succ_descFactorial_succ]
  push_cast
  ring

theorem coef_rec (z : ℝ) (c : ℂ) (r j : ℕ) (h : j<r) :
    stay z c r (j+1)+gain z c r j = coef z c (r+1) (j+1) := by
  rw [stay,gain,coef,coef,coef,Nat.succ_descFactorial_succ,Nat.descFactorial_succ,
    Nat.add_sub_add_right]
  have e : falling z (r-j) = falling z (r-(j+1)) * (z-↑(r-(j+1))) := by
    rw [← falling_succ,show r-(j+1)+1=r-j by omega]
  rw [e,show c^(r-j)=c^(r-(j+1))*c by rw [← pow_succ,show r-(j+1)+1=r-j by omega]]
  push_cast [Nat.cast_sub h.le,Nat.cast_sub h]
  ring

theorem coef_sum {V : Type} [AddCommGroup V] [Module ℂ V] (z : ℝ) (c : ℂ) (r : ℕ) (f : ℕ → V) :
    ∑ j ∈ range (r+1), (stay z c r j • f j + gain z c r j • f (j+1)) =
      ∑ j ∈ range (r+2), coef z c (r+1) j • f j := by
  rw [sum_add_distrib,sum_range_succ',sum_range_succ (fun j => gain z c r j • f (j+1)),
    sum_range_succ _ (r+1),sum_range_succ' (fun j => coef z c (r+1) j • f j),coef_zero,coef_top]
  rw [add_assoc,add_left_comm _ (∑ j ∈ range r, gain z c r j • f (j+1)) _]
  have he : ∑ j ∈ range r, coef z c (r+1) (j+1) • f (j+1) =
      (∑ j ∈ range r, stay z c r (j+1) • f (j+1)) +
      ∑ j ∈ range r, gain z c r j • f (j+1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [← add_smul,coef_rec z c r j (mem_range.mp hj)]
  rw [he]
  abel

variable (u v : D → ℂ)
theorem kernel_newton (m r : ℕ) (z : ℝ) :
    (-1:ℂ)^r • kernel u v m ((r:ℝ)-1-z) r =
    ∑ j ∈ range (r+1), coef z (ip u v) r j • momentOp u v (univ : Finset (Fin m)) j := by
  induction r with
  | zero => simp [coef,kernel,moment_zero]
  | succ r ih =>
    rw [kernel_first,show ((↑(r+1):ℝ)-1-z-1)=(r:ℝ)-1-z by push_cast;ring,
      pow_succ',mul_smul,← mul_smul_comm,ih,← coef_sum,mul_sum,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [step,sub_mul,smul_mul_assoc,one_mul,mul_smul_comm,number_moment,smul_add,smul_sub,
      smul_add,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul]
    simp only [stay,gain,Complex.ofReal_sub,Complex.ofReal_one,Nat.cast_add,
      Nat.cast_one]
    module

end OrdinaryLieb.Slots
