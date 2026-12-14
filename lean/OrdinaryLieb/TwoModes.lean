module
public import OrdinaryLieb.Interference

/-! A two-mode inequality with the exact adjacent-occupation interference. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Fock
open Gauss MeasureTheory Polynomial Finset ComplexConjugate

theorem wave_bound {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (N : ℕ) (f : ℕ → Poly) :
    0 ≤ 5*norm2 (fun w => ((P m:ℂ)*w.1^2-(Q m:ℂ)*w.2^2)*wave N 0 f w) -
      8*(P m*norm2 (fun w => w.1*wave N 0 f w)+Q m*norm2 (fun w => w.2*wave N 0 f w)) +
      3*norm2 (wave N 0 f) := by
  have hx := wave_cross_bound (P m) (Q m) (shift_nn m) N f
  have he := square ((scalar.fst.pow 2).mul (wave_ok N 0 f))
    ((scalar.snd.pow 2).mul (wave_ok N 0 f)) (P m) (Q m)
  simp only [← mul_assoc,← sub_mul] at he
  change norm2 _ = _ at he
  have h1 (d : ℕ) : norm2 (fun w => w.1^d*wave N 0 f w) =
      ∑ i ∈ range N, ((i+d).factorial:ℝ)*massAt (f i) 0 := by
    simpa using weighted_norm N d 0 f
  have h2 (d : ℕ) : norm2 (fun w => w.2^d*wave N 0 f w) =
      ∑ i ∈ range N, (i.factorial:ℝ)*massAt (f i) d := by
    simpa using weighted_norm N 0 d f
  have he' : norm2 (fun w => ((P m:ℂ)*w.1^2-(Q m:ℂ)*w.2^2)*wave N 0 f w) =
      (P m)^2*norm2 (fun w => w.1^2*wave N 0 f w) +
      (Q m)^2*norm2 (fun w => w.2^2*wave N 0 f w) -
      2*P m*Q m*(overlap (fun w => w.1^2*wave N 0 f w)
        (fun w => w.2^2*wave N 0 f w)).re := he
  rw [he']
  suffices hn : 0 ≤ 5*((P m)^2*norm2 (fun w => w.1^2*wave N 0 f w) +
      (Q m)^2*norm2 (fun w => w.2^2*wave N 0 f w) -
      ∑ i ∈ range N, (leftCost (P m) (shift m) i (f i)+rightCost (Q m) (shift m) i (f i))) -
      8*(P m*norm2 (fun w => w.1*wave N 0 f w)+Q m*norm2 (fun w => w.2*wave N 0 f w)) +
      3*norm2 (wave N 0 f) by linarith only [hx,hn]
  rw [h1 2,h2 2,show norm2 (fun w => w.1*wave N 0 f w) = _ from by simpa using h1 1,
    show norm2 (fun w => w.2*wave N 0 f w) = _ from by simpa using h2 1,wave_norm]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro i _
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.factorial)
    (column hm hu (Nat.cast_nonneg i) (f i))
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.add_zero]
  simp only [Nat.add_zero]
  push_cast
  unfold head at h
  unfold leftCost rightCost
  linarith only [h]

def bi (f : Polynomial Poly) (w : ℂ × ℂ) : ℂ :=
  (f.eval (C w.1)).eval w.2

theorem bi_wave (f : Polynomial Poly) : bi f = wave (f.natDegree+1) 0 f.coeff := by
  funext w
  unfold bi wave component
  rw [eval_eq_sum_range (C w.1),eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem two_modes {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (f : Polynomial Poly) :
    0 ≤ 5*norm2 (fun w => ((P m:ℂ)*w.1^2-(Q m:ℂ)*w.2^2)*bi f w) -
      8*(P m*norm2 (fun w => w.1*bi f w)+Q m*norm2 (fun w => w.2*bi f w)) +
      3*norm2 (bi f) := by
  rw [bi_wave]
  exact wave_bound hm hu _ _

end OrdinaryLieb.Fock
