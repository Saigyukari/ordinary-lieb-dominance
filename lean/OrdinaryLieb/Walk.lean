module
public import OrdinaryLieb.CycleEstimate

/-! Exclusion without a tensor product. A state records one current label
per cycle and a set of unused labels. A move to q erases q. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Walk
open Finset Equiv Matrix Function
open scoped Classical
variable {C ι : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    {B : Matrix ι ι ℂ} {b : ℝ}

def Bounded (B : Matrix ι ι ℂ) (b : ℝ) : Prop :=
  ∀ x : ι → ℂ, ∑ i, ‖∑ j, B i j * x j‖^2 ≤ b^2 * ∑ j, ‖x j‖^2

omit [DecidableEq ι] in
theorem Bounded.restrict (h : Bounded B b) (x : ι → ℂ) (s : Finset ι) :
    ∑ i, ‖∑ j ∈ s, B i j * x j‖^2 ≤ b^2 * ∑ j ∈ s, ‖x j‖^2 := by
  have he := h (fun j => if j ∈ s then x j else 0)
  simpa only [mul_ite,mul_zero,apply_ite (fun x : ℂ => ‖x‖),norm_zero,ite_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter,filter_mem_eq_inter,
    univ_inter] using he

abbrev State (C ι : Type) := (C → ι) → Finset ι → ℂ

def step (B : Matrix ι ι ℂ) (c : C) (f : State C ι) : State C ι :=
  fun g s => ∑ q ∈ s, B (g c) q * f (update g c q) (s.erase q)

def travel (B : Matrix ι ι ℂ) (L : List C) (f : State C ι) : State C ι :=
  L.foldr (step B) f

def energy (f : State C ι) : ℝ := ∑ s, ∑ g, ‖f g s‖^2

def pin (c : C) (k : {i : C // i ≠ c} → ι) (z : ι) : C → ι :=
  (piSplitAt c (fun _ => ι)).symm (z,k)

omit [Fintype ι] [DecidableEq ι] [Fintype C] in
@[simp] theorem pin_at (c : C) (k : {i : C // i ≠ c} → ι) (z : ι) :
    pin c k z c = z := by simp [pin,piSplitAt_symm_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype C] in
@[simp] theorem pin_update (c : C) (k : {i : C // i ≠ c} → ι) (z q : ι) :
    update (pin c k z) c q = pin c k q := by
  funext i
  by_cases hi : i = c
  · subst i; simp
  · simp [hi,pin,piSplitAt_symm_apply]

omit [DecidableEq ι] in
theorem split_sum {R : Type*} [AddCommMonoid R] (c : C) (f : (C → ι) → R) :
    ∑ g, f g = ∑ k, ∑ z, f (pin c k z) := by
  rw [← Equiv.sum_comp (piSplitAt c (fun _ => ι)).symm,Fintype.sum_prod_type,sum_comm]
  rfl

theorem marked (q : ι) (f : Finset ι → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ s : Finset ι, (if q ∈ s then f (s.erase q) else 0) ≤ ∑ s, f s := by
  rw [← sum_filter]
  let S := univ.filter (fun s : Finset ι => q ∈ s)
  have hi : Set.InjOn (fun s : Finset ι => s.erase q) S := by
    intro a ha b hb he
    exact (insert_erase (mem_filter.mp ha).2).symm.trans
      ((congrArg (insert q) he).trans (insert_erase (mem_filter.mp hb).2))
  exact (sum_image hi).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _))

theorem step_bound (h : Bounded B b) (c : C) (f : State C ι) :
    energy (step B c f) ≤ b^2*energy f := by
  unfold energy
  simp_rw [split_sum c]
  rw [sum_comm, sum_comm (f := fun (s : Finset ι) k => ∑ z, ‖f (pin c k z) s‖^2),mul_sum]
  apply sum_le_sum
  intro k _
  simp only [step,pin_at,pin_update]
  refine (sum_le_sum (fun s _ => h.restrict (fun q => f (pin c k q) (s.erase q)) s)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have he (s : Finset ι) : ∑ q ∈ s, ‖f (pin c k q) (s.erase q)‖^2 =
      ∑ q, if q ∈ s then ‖f (pin c k q) (s.erase q)‖^2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [sum_comm,sum_comm (f := fun s z => ‖f (pin c k z) s‖^2)]
  exact sum_le_sum (fun q _ => marked q (fun s => ‖f (pin c k q) s‖^2) (fun _ => sq_nonneg _))

theorem travel_bound (h : Bounded B b) (L : List C) (f : State C ι) :
    energy (travel B L f) ≤ (b^L.length)^2 * energy f := by
  induction L with
  | nil => simp [travel]
  | cons c L ih =>
    refine (step_bound h c (travel B L f)).trans ?_
    rw [List.length_cons,pow_succ' b L.length,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

end OrdinaryLieb.Walk
