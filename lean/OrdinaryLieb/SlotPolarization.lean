module
public import OrdinaryLieb.KernelTransfer

/-! A finite polarization formula. Inclusion–exclusion retains precisely
the permutations of the input vectors. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} {m k n : ℕ}

open Function
theorem select_maps (f : Fin n → Fin n) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      (if ∀ i, f i ∉ s then (-1:ℂ)^s.card else 0)) = if Bijective f then 1 else 0 := by
  let g (i : Fin n) : ℂ := if ∀ j, f j ≠ i then 1 else 0
  have h : ∏ i : Fin n, (1 - g i) = if Bijective f then 1 else 0 := by
    simp only [← Finite.surjective_iff_bijective]
    by_cases he : Surjective f
    · rw [ite_eq_left he]
      refine prod_eq_one fun i _ => ?_
      obtain ⟨j,hj⟩ := he i
      simp only [g,ite_eq_right (show ¬ ∀ r, f r ≠ i from fun h => h j hj),sub_zero]
    rw [ite_eq_right he]
    unfold Surjective at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact prod_eq_zero (mem_univ i) (by simp only [g,ite_eq_left hi,sub_self])
  rw [← h,prod_sub]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_const_one,mul_one]
  by_cases he : ∀ i, f i ∉ s
  · rw [ite_eq_left he,prod_eq_one (fun i hi => show g i = 1 from
      ite_eq_left (fun j (e : f j=i) => he j (e.symm ▸ hi))),mul_one]
  rw [ite_eq_right he]
  push Not at he
  obtain ⟨j,hj⟩ := he
  rw [prod_eq_zero hj (by exact (ite_eq_right (show ¬ ∀ r, f r ≠ f j from fun h => h j rfl) : g (f j)=0)),mul_zero]

def productKet (v : Fin n → D → ℂ) : Ket n D := fun w => ∏ i, v i (w i)
def off (v : Fin n → D → ℂ) (s : Finset (Fin n)) := fun a => ∑ i, if i ∉ s then v i a else 0

theorem polarization (v : Fin n → D → ℂ) (w : Words n D) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset, (-1:ℂ)^s.card * power (off v s) n w) =
      ∑ g : SG n, productKet v (w ∘ g) := by
  simp only [power,off,Fintype.prod_sum,Fintype.prod_ite_zero,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have he (f : Fin n → Fin n) :
      (∑ s ∈ (univ : Finset (Fin n)).powerset, if ∀ i, f i ∉ s then
        (-1:ℂ)^s.card * ∏ i, v (f i) (w i) else 0) =
      if Bijective f then ∏ i, v (f i) (w i) else 0 := by
    simpa only [sum_mul,ite_mul,one_mul,zero_mul] using
      congrArg (fun a => a * ∏ i, v (f i) (w i)) (select_maps f)
  simp only [he,← sum_filter]
  symm
  refine sum_bij (fun g _ => ⇑g⁻¹) (fun g _ => mem_filter.mpr ⟨mem_univ _,g⁻¹.bijective⟩)
    (fun a _ b _ h => inv_injective (Equiv.ext (congrFun h))) ?_ ?_
  · intro f hf
    exact ⟨(Equiv.ofBijective f (mem_filter.mp hf).2).symm,mem_univ _,rfl⟩
  intro g _
  rw [productKet,← Equiv.prod_comp g (fun i => v (g⁻¹ i) (w i))]
  simp

end OrdinaryLieb.Slots
