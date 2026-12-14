module
public import OrdinaryLieb.FallRatios

/-! Uniform propagation in width. For b at least ten it suffices that twice the reference height be at most b+14. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


def cubic (v x : ℝ) :=
  (v+1)*(x+3*v+2)*(x+3*v+1)*(x+3*v) /
    ((x+2*v+2)*(x+2*v+1)*(2*(2*v-1))*(x+v))

theorem fall_three (hb : 2 ≤ b) (hx : 0 ≤ x) :
    falling (x+3*((b:ℝ)+1)-1) b =
      ((x+3*b+2)*((x+3*b+1)*(x+3*b)/((x+2*b+2)*(x+2*b+1)))) *
        falling (x+3*b-1) (b-1) := by
  have hv := nat2 hb
  have he : ((b-1:ℕ):ℝ)=(b:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have h := shift_two (q:=b-1) (X:=x+3*b-1) (by rw [he];linarith)
  rw [he,show x+3*b-1+2-(b-1)=x+2*b+2 by ring,show x+3*b-1+1-(b-1)=x+2*b+1 by ring,
    show x+3*b-1+2 = x+3*b+1 by ring,sub_add_cancel] at h
  have e := fall_first (x+3*b+1) (b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),h] at e
  rw [show x+3*((b:ℝ)+1)-1=x+3*b+1+1 by ring,e,show x+3*b+1+1=x+3*b+2 by ring,mul_assoc]

theorem fall_double (hb : 2 ≤ b) :
    falling (2*((b:ℝ)+1)-2) b = (2*(2*b-1))*falling (2*b-2) (b-1) := by
  have hv := nat2 hb
  have h := shift_fall (2*b-2) (b-1)
  rw [Nat.cast_sub (by omega),Nat.cast_one,show (2:ℝ)*b-2+1-(b-1)=b by ring,
    show (2:ℝ)*b-2+1=2*b-1 by ring] at h
  calc
    _ = (2*(b:ℝ)-1+1)*falling (2*b-1) (b-1) := by
      rw [← fall_first,Nat.sub_add_cancel (by omega : 1 ≤ b)]
      congr 1;ring
    _ = _ := by linarith only [congrArg (2*·) h]

theorem growth_eq (hb : 2 ≤ b) (hx : 0 ≤ x) :
    R (b+1) x b = cubic b x * R b x (b-1) := by
  have he := weight_step b (b-1) x
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),Nat.cast_sub (by omega),Nat.cast_one,
    show x+((b:ℝ)-1)+1=x+b by ring] at he
  rw [R_fall,R_fall,he,Nat.cast_succ,fall_three hb hx,fall_double hb,cubic]
  simp only [div_eq_mul_inv,mul_inv]
  ring


theorem cubic_ge {v : ℝ} (hv : 10 ≤ v) (hx : 0 ≤ x) (h : 2*x ≤ v+10) :
    1 ≤ cubic v x := by
  let A := (v+10)/2
  let y := v-10
  have ha : x ≤ A := by unfold A;linarith
  have hy : 0 ≤ y := sub_nonneg.mpr hv
  have hp : 0 < v := by linarith
  have hs : 0 < 2*v-1 := by linarith
  have hm : 0 ≤ 3*v-3 := by linarith
  have hn : 0 ≤ 11*v^2-10*v-9 := by nlinarith
  have hk : 0 ≤ 5*v^3-25*v^2-30*v-6 := by
    have : 0 ≤ v*(5*v^2-25*v-31) := mul_nonneg hp.le (by nlinarith)
    linarith
  rw [cubic,le_div_iff₀ (by positivity),one_mul,← sub_nonneg]
  suffices he : (v+1)*(x+3*v+2)*(x+3*v+1)*(x+3*v) -
      ((x+2*v+2)*(x+2*v+1)*(2*(2*v-1))*(x+v)) =
      43*y^4/8+1417*y^3/8+7767*y^2/4+7393*y+3760 +
        (3*v-3)*(A^3-x^3)+(11*v^2-10*v-9)*(A^2-x^2)+(5*v^3-25*v^2-30*v-6)*(A-x) by
    rw [he]
    have h₁ := sub_nonneg.mpr ha
    have h₂ := sub_nonneg.mpr (pow_le_pow_left₀ hx ha 2)
    have h₃ := sub_nonneg.mpr (pow_le_pow_left₀ hx ha 3)
    positivity
  unfold y A;ring

theorem grow_one (hb : 10 ≤ b) (hx : 0 ≤ x) (h : 2*x ≤ b+10) :
    R b x (b-1) ≤ R (b+1) x b := by
  rw [growth_eq (by omega) hx]
  exact le_mul_of_one_le_left (R_pos (by omega) hx (Nat.sub_le _ _)).le
    (cubic_ge (by exact_mod_cast hb) hx h)

end OrdinaryLieb.Spectral
