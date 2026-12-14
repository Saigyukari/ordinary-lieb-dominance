module
public import OrdinaryLieb.Central

/-! The two endpoint characters. The determinant estimate uses the
same one-slot removal as the reduction to singular inputs. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem det_update (A : Matrix ι ι ℂ) (i : ι) (t : ℂ) :
    (A + Matrix.single i i t).det = A.det + t * (deleting A i).det := by
  simpa only [det_apply', word, Perm.sign_ofSubtype] using
    weighted_update (fun g => ((Perm.sign g : ℤ) : ℂ)) A i t

theorem det_le_diag (ha : A.PosSemidef) : A.det ≤ ∏ i, A i i := by
  induction hn : Fintype.card ι using Nat.strongRecOn generalizing ι with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl h => simp
    | inr h =>
      by_cases hz : A.det = 0
      · rw [hz]
        exact prod_nonneg fun _ _ => ha.diag_nonneg
      let i := Classical.choice h
      have hlt : Fintype.card (Others i) < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      obtain ⟨B,t,hb,hzB,ht,rfl⟩ := subtract_one_diagonal (ha.posDef_iff_det_ne_zero.mpr hz) i
      rw [det_update,hzB,zero_add,← mul_prod_erase _ _ (mem_univ i), prod_others]
      have he : ∏ j : Others i, (B + Matrix.single i i t) j.val j.val =
          ∏ j : Others i, deleting B i j j := by
        apply prod_congr rfl
        intro j _
        simp [deleting,Ne.symm j.property]
      rw [he]
      apply le_trans (mul_le_mul_of_nonneg_left
        (ih _ hlt (deleting_psd hb i) rfl) ht)
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => (deleting_psd hb i).diag_nonneg)
      rw [Matrix.add_apply,Matrix.single_apply,ite_eq_left ⟨rfl,rfl⟩]
      exact le_add_of_nonneg_left hb.diag_nonneg

theorem det_le_permanent (ha : A.PosSemidef) : A.det ≤ A.permanent :=
  (det_le_diag ha).trans (prod_diag_le_permanent ha)

theorem row_value {χ : Perm ι → ℂ} (A : Matrix ι ι ℂ)
    (hr : ∀ g, characterRatio χ g = 1) : value χ A = A.permanent := by
  simp [value, hr, permanent_eq_sum]

theorem column_value {χ : Perm ι → ℂ} (A : Matrix ι ι ℂ)
    (hc : ∀ g, characterRatio χ g = ((Perm.sign g : ℤ) : ℂ)) : value χ A = A.det := by
  simp only [value, hc, word, det_apply']

theorem column_dominance {χ : Perm ι → ℂ}
    (hc : ∀ g, characterRatio χ g = ((Perm.sign g : ℤ) : ℂ))
    (ha : A.PosSemidef) : value χ A ≤ A.permanent :=
  (column_value A hc).trans_le (det_le_permanent ha)

end OrdinaryLieb
