module
public import OrdinaryLieb.TransferCommutes

/-! Solve the exchange equation without dividing by a content gap.
In particular the formula holds unchanged at the interpolation nodes. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange.Elim
open Finset Young
open scoped Classical
variable {X Y : Finset ℤ} {y z w : ℤ} {l m : ℕ} {α : l.Partition} {μ : m.Partition}

def kernel (Y : Finset ℤ) (y : ℤ) (x : ℝ) :=
  poly ((nodes Y).erase (y-1)) x / poly (tips Y) x

theorem coeff_kernel (Y : Finset ℤ) (y : ℤ) (x : ℝ) :
    coeff Y y x = residue Y y * kernel Y y x := by rw [coeff,kernel,mul_div_assoc]

theorem kernel_mul (hy : y ∈ Y) (h : y-1 ∉ Y) (x : ℝ) :
    kernel Y y x * (x+1-y) = gain Y x := by
  apply mul_left_cancel₀ (residue_pos h).ne'
  rw [← mul_assoc,← coeff_kernel,gain_mul hy]

theorem solve_linear {r t : ℝ} {f U : ℤ → ℝ} (hw : w ∉ tips Y) (hr : 0 < r)
    (hs : ∑ y ∈ Y, U y = r*t)
    (h0 : ∀ y ∈ Y, y-1 ∈ Y → U y = 0)
    (he : ∀ y ∈ Y, ((w:ℝ)+1-y)*U y = residue Y y*r*(f y+t)) :
    t = ∑ y ∈ Y, coeff Y y w * f y := by
  have hh (y : ℤ) (hy : y ∈ Y) :
      gain Y w * U y = r*(coeff Y y w * f y + coeff Y y w * t) := by
    by_cases hn : y-1 ∈ Y
    · rw [h0 y hy hn,coeff_zero hn];ring
    rw [← kernel_mul hy hn (w:ℝ),mul_assoc,he y hy,coeff_kernel]
    ring
  have hsum := sum_congr rfl hh
  rw [← mul_sum,hs,← mul_sum,sum_add_distrib,← sum_mul,total hw] at hsum
  apply mul_left_cancel₀ hr.ne'
  linarith only [hsum]

theorem first_group (k : l+1 ≤ m) (a : Horizontal α μ) (f : ℤ → ℝ) :
    (∑ β ∈ firsts α μ, (m-l:ℝ)*firstMass k α μ β * f (entry α β)) =
      ∑ y ∈ cs α μ, residue (cs α μ) y * f y := by
  calc
    _ = ∑ β ∈ firsts α μ, ∑ y ∈ cs α μ,
          (if entry α β = y then (m-l:ℝ)*firstMass k α μ β else 0) * f y := by
      refine sum_congr rfl fun β hb => ?_
      simp only [ite_mul,zero_mul,sum_ite_eq,(a.first hb).1,ite_true]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y hy => by rw [← sum_mul,first_residue k a hy]

theorem solve (k : l+1 ≤ m) (a : Horizontal α μ)
    {r t : ℝ} {f : ℤ → ℝ} {T : (l+1).Partition → ℝ}
    (hw : w ∉ tips (cs α μ)) (hr : 0 < r)
    (hs : ∑ β ∈ firsts α μ, T β = r*t)
    (h0 : ∀ β ∈ firsts α μ, firstMass k α μ β = 0 → T β = 0)
    (he : ∀ β ∈ firsts α μ, ((w:ℝ)+1-entry α β)*T β =
       (m-l:ℝ)*firstMass k α μ β*r*(f (entry α β)+t)) :
    t = ∑ y ∈ cs α μ, coeff (cs α μ) y w * f y := by
  let U := fun y => ∑ β ∈ firsts α μ, if entry α β = y then T β else 0
  apply solve_linear (U := U) hw hr
  · unfold U
    rw [sum_comm,← hs]
    exact sum_congr rfl fun β hb => by rw [sum_ite_eq,ite_eq_left (a.first hb).1]
  · intro y hy hy'
    have hh := first_residue k a hy
    rw [residue_zero hy'] at hh
    have hu := (sum_eq_zero_iff_of_nonneg (fun β _ => show 0 ≤
        (if entry α β = y then (m-l:ℝ)*firstMass k α μ β else 0) from by
      split
      · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
          (observeLine_nonneg (strip_proj _ _ _) ((P_proj _).map _))
      exact le_rfl)).mp hh
    apply sum_eq_zero
    intro β hb
    split
    · rename_i h
      have hz := hu β hb
      have ht : 0 < (m-l:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr k)
      rw [ite_eq_left h,mul_eq_zero] at hz
      exact h0 β hb (hz.resolve_left ht.ne')
    rfl
  intro y hy
  unfold U
  rw [← first_residue k a hy,sum_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun β hb => ?_
  by_cases h : entry α β = y
  · subst y;rw [ite_eq_left rfl,ite_eq_left rfl,he β hb]
  rw [ite_eq_right h,ite_eq_right h,mul_zero,zero_mul,zero_mul]

end OrdinaryLieb.Exchange.Elim
