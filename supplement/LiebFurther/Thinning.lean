module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Bernoulli thinning of labelled subsets. The joint inclusion
probabilities uniquely determine the law, including for a signed measure. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Noise
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def thin (u : ℝ) (s t : Finset ι) : ℝ :=
  if t ⊆ s then u^t.card * (1-u)^(s \ t).card else 0

omit [Fintype ι] in
theorem thin_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (s t : Finset ι) :
    0 ≤ thin u s t := by
  unfold thin
  split
  · exact mul_nonneg (pow_nonneg hu _) (pow_nonneg (sub_nonneg.mpr hu') _)
  exact le_rfl

omit [Fintype ι] in
theorem thin_self (u : ℝ) (s : Finset ι) : thin u s s = u^s.card := by simp [thin]

theorem inclusion (u : ℝ) (s b : Finset ι) :
    ∑ t, (if b ⊆ t then thin u s t else 0) = if b ⊆ s then u^b.card else 0 := by
  by_cases hb : b ⊆ s
  · rw [ite_eq_left hb, ← sum_subset (subset_univ s.powerset)
      (f := fun t => if b ⊆ t then thin u s t else 0)
      (fun t _ ht => by simp [thin,mt mem_powerset.mpr ht])]
    have e : u^b.card = ∏ i ∈ s, (u + if i ∈ b then 0 else 1-u) := by
      rw [← prod_const,← inter_eq_right.mpr hb,← prod_ite_mem]
      apply prod_congr rfl
      intro i hi
      by_cases h : i ∈ b <;> simp [h,hi]
    rw [e,prod_add]
    refine sum_congr rfl fun t ht => ?_
    rw [thin,ite_eq_left (mem_powerset.mp ht),prod_const]
    by_cases h : b ⊆ t
    · rw [ite_eq_left h]
      congr 1
      rw [← prod_const]
      exact prod_congr rfl fun x hx => (ite_eq_right (fun hx' => (mem_sdiff.mp hx).2 (h hx'))).symm
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    rw [ite_eq_right h,prod_eq_zero (f := fun i => if i ∈ b then (0:ℝ) else 1-u)
      (mem_sdiff.mpr ⟨hb hx,hx'⟩) (ite_eq_left hx),mul_zero]
  rw [ite_eq_right hb]
  apply sum_eq_zero
  intro t _
  by_cases ht : b ⊆ t
  · simp [thin,show ¬ t ⊆ s from fun h => hb (ht.trans h)]
  simp [ht]

theorem thin_total (u : ℝ) (s : Finset ι) : ∑ t, thin u s t = 1 := by
  simpa using inclusion u s ∅

theorem inclusion_ext {p q : Finset ι → ℝ}
    (h : ∀ b : Finset ι, (∑ t, if b ⊆ t then p t else 0) =
      ∑ t, if b ⊆ t then q t else 0) : p = q := by
  funext s
  refine strongDownwardInduction (p := fun t => p t = q t) ?_ s (card_le_univ s)
  intro t ih _
  have he := h t
  rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _
    (fun x => if t ⊆ x then q x else 0) (mem_univ t),
    ite_eq_left (Subset.refl _),ite_eq_left (Subset.refl _)] at he
  apply add_right_cancel (b := ∑ x ∈ univ.erase t, if t ⊆ x then q x else 0)
  refine Eq.trans ?_ he
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases htx : t ⊆ x
  · rw [ih (card_le_univ x) (Finset.ssubset_iff_subset_ne.mpr ⟨htx,(mem_erase.mp hx).1.symm⟩)]
  simp [htx]

theorem thin_mul (u v : ℝ) (s b : Finset ι) :
    (∑ t, thin u s t * thin v t b) = thin (u*v) s b := by
  suffices (fun b => ∑ t, thin u s t * thin v t b) = thin (u*v) s from congrFun this b
  apply inclusion_ext
  intro c
  simp_rw [ite_sum_zero,← mul_ite_zero]
  rw [sum_comm]
  simp_rw [← mul_sum,inclusion, mul_ite, mul_zero, mul_comm (thin u s _) (v^c.card),
    ← mul_ite_zero,← mul_sum,inclusion]
  split <;> simp [mul_pow,mul_comm]

end OrdinaryLieb.Noise
