module
public import OrdinaryLieb.Fock

/-! Scalar estimate for the interference term in the two-mode bound. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock

def shift (m : ℝ) : ℝ := if m ≤ 1/5 then 0 else 1+m
def θ (l x : ℝ) := (x+1)/(x+1+l)
def P (m : ℝ) := (1+m)/2
def Q (m : ℝ) := (1-m)/2
def head (l x : ℝ) := (x+1)*(x+2)-x*(x-1+l)
def tail (l x y : ℝ) := (y+1)*(y+2)-θ l x*y*(y-1)

theorem shift_nn (m : ℝ) : 0 ≤ shift m := by unfold shift;split <;> linarith

theorem discriminant {m x : ℝ} (hm : 1/5 ≤ m) (hu : m ≤ 1) (hx : 0 ≤ x) :
    let l := 1+m
    let d := l/(x+1+l)
    (2*(m-1/5)+Q m*d)^2 ≤
      4*d*(m^2+(2*P m*(m+1/5)-l*(P m)^2)*x) := by
  obtain ⟨a,b,ha,hb,hh,he⟩ := Radial.homogeneous (by norm_num) hm hu
  apply sub_nonneg.mp
  dsimp only [P,Q]
  rw [he,show 1-(1/5*a+1*b)/(a+b)=(4/5*a)/(a+b) by field_simp;ring]
  field_simp
  ring_nf
  positivity

theorem occupation {m x y : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 5*((P m)^2*head (shift m) x+(Q m)^2*tail (shift m) x y) -
      8*(P m*(x+1)+Q m*(y+1))+3 := by
  unfold head tail θ shift
  split
  next hl =>
    rw [add_zero,add_zero,div_self (by positivity)]
    have h1 : 0 ≤ (1+m)*(m+1/5)*x := by positivity
    have h2 : 0 ≤ (1-m)*(1/5-m)*y :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hy
    unfold P Q
    linarith only [h1,h2,sq_nonneg m]
  next hl =>
    let d := (1+m)/(x+1+(1+m))
    have hd : 0 < d := by unfold d;positivity
    rw [show (x+1)/(x+1+(1+m)) = 1-d by unfold d;field_simp;ring]
    have h : (2*(m-1/5)+Q m*d)^2 ≤
        4*d*(m^2+(2*P m*(m+1/5)-(1+m)*(P m)^2)*x) :=
      discriminant (le_of_not_ge hl) hu hx
    have hs := sq_nonneg (2*d*Q m*y-(2*(m-1/5)+Q m*d))
    apply nonneg_of_mul_nonneg_right _ hd
    unfold P Q at *
    linarith only [h,hs]

end OrdinaryLieb.Fock
