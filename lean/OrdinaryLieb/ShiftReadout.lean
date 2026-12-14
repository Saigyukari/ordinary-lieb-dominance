module
public import OrdinaryLieb.ResidualTangent

/-! Read the Newton expansion of the maximal row by two finite-difference identities. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m n b q j l i d : ℕ} {x t : ℝ} {μ : m.Partition} {S : Finset ℕ}


theorem diff_shift (u : ℝ) (q : ℕ) :
    Δ (fun z => falling (z+u) (q+1)) = ((q:ℝ)+1) • (fun z => falling (z+u) q) := by
  funext z
  change falling (z+1+u) (q+1) - falling (z+u) (q+1) = _ * falling (z+u) q
  rw [add_right_comm z 1 u]
  exact congrFun (diff_basis q) (z+u)

theorem atZero_shift (u : ℝ) (h : i ≤ q) :
    atZero i (fun z => falling (z+u) q) = falling q i * falling u (q-i) := by
  induction i generalizing q with
  | zero => rw [atZero_zero,zero_add,falling_zero,one_mul,Nat.sub_zero]
  | succ i ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [atZero_succ,diff_shift,map_smul,smul_eq_mul,ih (by omega),Nat.cast_succ,
        fall_first,Nat.succ_sub_succ_eq_sub,mul_assoc]

theorem diff_z (f : ℝ → ℝ) :
    Δ (fun z => z*f z) = (fun z => z*Δ f z) + (fun z => f (z+1)) := by
  funext z
  change (z+1)*f (z+1) - z*f z = z*(f (z+1)-f z) + f (z+1)
  ring

theorem atZero_z (i : ℕ) (f : ℝ → ℝ) :
    atZero (i+1) (fun z => z*f z) = ((i:ℝ)+1) * atZero i (fun z => f (z+1)) := by
  induction i generalizing f with
  | zero => rw [atZero_succ,diff_z,map_add,atZero_zero,atZero_zero];simp
  | succ i ih =>
    rw [atZero_succ,diff_z,map_add,ih,atZero_succ,
      show Δ (fun z => f (z+1)) = fun z => Δ f (z+1) by rfl,Nat.cast_succ]
    ring

def maxForm (b q : ℕ) (z : ℝ) := z*falling (z+(2*b-1)) q

theorem atZero_max (hb : b=q+1) (hl : l ≤ q) :
    atZero (b-l) (maxForm b q) =
      ((b:ℝ)-l) * (falling q (q-l) * falling (2*b) l) := by
  unfold maxForm
  rw [show b-l=q-l+1 by omega,atZero_z]
  have he : (fun z : ℝ => falling (z+1+(2*b-1)) q) = fun z => falling (z+2*b) q := by
    funext z
    rw [show z+1+(2*b-1)=z+2*b by ring]
  rw [he,atZero_shift (2*b) (Nat.sub_le ..),Nat.sub_sub_self hl,Nat.cast_sub hl,hb,Nat.cast_succ]
  ring

end OrdinaryLieb.Spectral
