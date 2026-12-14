module
public import OrdinaryLieb.TransferLaw

/-! Two-step symmetry and arbitrary elimination order, including the
values where an uncancelled expression would have a zero denominator. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange.Elim
open Finset
open scoped Classical
variable {X Y : Finset ℤ} {y j z w : ℤ}

theorem correction (hz : z ∉ tips Y) (hw : w ∉ tips Y)
    (hy : y ∈ Y) (hj : j ∈ Y) (hn : j ≠ y) :
    coeff Y y z * (coeff (Y.erase y) j w - coeff Y j w) =
    coeff Y y w * (coeff (Y.erase y) j z - coeff Y j z) := by
  by_cases h : y-1 ∈ Y
  · rw [coeff_zero h,coeff_zero h,zero_mul,zero_mul]
  apply mul_left_cancel₀ (residue_pos h).ne'
  rw [mul_left_comm (residue Y y), mul_left_comm (residue Y y) (coeff Y y w),
    mul_sub (residue Y y),mul_sub (residue Y y),update hw hy h hj hn,update hz hy h hj hn]
  ring

theorem two_step (hz : z ∉ tips Y) (hw : w ∉ tips Y) (f : Finset ℤ → ℝ) :
    (∑ y ∈ Y, coeff Y y z * ∑ j ∈ Y.erase y, coeff (Y.erase y) j w * f ((Y.erase y).erase j)) =
    (∑ y ∈ Y, coeff Y y w * ∑ j ∈ Y.erase y, coeff (Y.erase y) j z * f ((Y.erase y).erase j)) := by
  have h (z w : ℤ) :
      (∑ y ∈ Y, ∑ j ∈ Y.erase y, coeff Y y z * (coeff Y j w * f ((Y.erase y).erase j))) =
      (∑ y ∈ Y, ∑ j ∈ Y.erase y, coeff Y y w * (coeff Y j z * f ((Y.erase y).erase j))) := by
    rw [sum_comm' (s' := fun j => Y.erase j) (t' := Y) (by
      intro y j
      simp only [mem_erase,ne_eq]
      grind)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by rw [erase_right_comm,mul_left_comm]
  simp_rw [mul_sum]
  refine (sub_left_inj (a := ∑ y ∈ Y, ∑ j ∈ Y.erase y,
    coeff Y y z * (coeff Y j w * f ((Y.erase y).erase j)))).mp ?_
  conv_rhs => rhs; rw [h]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro y hy
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  rw [← mul_sub,← mul_sub,← sub_mul,← sub_mul,← mul_assoc,← mul_assoc,correction hz hw hy hj hn]

def steps : List ℤ → Finset ℤ → ℝ
  | [], _ => 1
  | z :: zs, Y => ∑ y ∈ Y, coeff Y y z * steps zs (Y.erase y)

theorem order {a b : List ℤ} (e : a.Perm b) (h : ∀ z ∈ a, z ∉ tips Y) :
    steps a Y = steps b Y := by
  induction e generalizing Y with
  | nil => rfl
  | cons z _ ih =>
    rw [steps,steps]
    refine sum_congr rfl fun y _ => ?_
    by_cases hn : y-1 ∈ Y
    · rw [coeff_zero hn,zero_mul,zero_mul]
    exact congrArg (_ * ·) (ih fun w hw => allowed_erase (h w (List.mem_cons_of_mem _ hw)) hn)
  | swap z w zs =>
    simp only [steps]
    exact two_step (h _ (by simp)) (h _ (by simp)) _
  | trans e _ i j => exact (i h).trans (j fun z hz => h z (e.mem_iff.mpr hz))

def Z (X Y : Finset ℤ) := steps X.toList Y

@[simp] theorem Z_empty (Y : Finset ℤ) : Z ∅ Y = 1 := by simp [Z,steps]

theorem recursion (hx : ∀ w ∈ X, w ∉ tips Y) (hz : z ∈ X) :
    Z X Y = ∑ y ∈ Y, coeff Y y z * Z (X.erase z) (Y.erase y) := by
  have he : X.toList.Perm (z :: (X.erase z).toList) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.mpr
      ⟨by simp,nodup_toList _⟩)]
    intro x
    simp only [mem_toList,List.mem_cons,mem_erase]
    grind
  exact (order he fun w hw => hx w (mem_toList.mp hw)).trans (by rw [steps];rfl)

end OrdinaryLieb.Exchange.Elim
