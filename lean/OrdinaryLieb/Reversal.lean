module
public import OrdinaryLieb.RestrictionState

/-! Realizing the exchange operators on the unused labels by reversing
the order of the labels. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
variable {k m n : ℕ}

theorem sum_reversed {M : Type*} [AddCommMonoid M] (h : m ≤ n) (hk : k ≤ n)
    (he : m+k = n) (f : Fin n → M) :
    (∑ i : Fin k, f (Fin.revPerm (i.castLE hk))) = ∑ i ∈ unseen h, f i := by
  apply sum_bij (fun i _ => Fin.revPerm (i.castLE hk))
  · intro i _
    rw [mem_unseen,Fin.revPerm_apply,Fin.val_rev,Fin.val_castLE]
    omega
  · exact fun _ _ _ _ hi => Fin.castLE_injective hk (Fin.revPerm.injective hi)
  · intro j hj
    rw [mem_unseen] at hj
    have ha : j.rev.val < k := by rw [Fin.val_rev]; omega
    refine ⟨⟨_,ha⟩,mem_univ _,?_⟩
    exact Fin.rev_rev j
  · exact fun _ _ => rfl

theorem placed_J (h : m+1 ≤ n) (hk : k+1 ≤ n) (he : m+(k+1) = n) :
    placed hk Fin.revPerm (J k) = Y h := by
  have hr : Fin.revPerm ((Fin.last k).castLE hk) = marked h := by
    ext
    rw [Fin.revPerm_apply,Fin.val_rev,Fin.val_castLE,Fin.val_last,val_marked]
    omega
  rw [J,Z,Fin.sum_univ_castSucc,T_diag,add_zero,map_sum,Y_sum]
  simp_rw [placed_T,hr]
  exact sum_reversed h (prev hk) (by omega) (T (marked h))

def interior (h : m ≤ n) : A n := ∑ i : Fin m, Z (i.castLE h)

theorem twice_C (n : ℕ) : (2:ℝ) • C n = ∑ i : Fin n, Z i := by
  rw [C,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]

theorem placed_C (h : m ≤ n) (hk : k ≤ n) (he : m+k = n) :
    (2:ℝ) • placed hk Fin.revPerm (C k) =
      (2:ℝ) • C n - (interior h + (interior h - (2:ℝ) • incl h (C m))) := by
  have hA : (2:ℝ) • placed hk Fin.revPerm (C k) =
      ∑ i ∈ unseen h, ∑ j ∈ unseen h, T i j := by
    rw [← map_smul,twice_C,map_sum]
    simp_rw [Z,map_sum,placed_T]
    simp_rw [sum_reversed h hk he]
    exact sum_reversed h hk he fun i => ∑ j ∈ unseen h, T i j
  have hB : interior h - (2:ℝ) • incl h (C m) =
      ∑ i : Fin m, ∑ j ∈ unseen h, T (i.castLE h) j := by
    rw [interior,← map_smul,twice_C,map_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Z,sum_split h,Z,map_sum]
    simp only [incl_T,add_sub_cancel_right]
  rw [hA,hB,twice_C,sum_split h Z,← sub_sub,interior,add_sub_cancel_right]
  simp_rw [Z,fun i => sum_split h (T i),sum_add_distrib]
  rw [sum_comm (s := unseen h) (t := univ)]
  simp_rw [fun (i : Fin n) (j : Fin m) => T_comm i (j.castLE h)]
  abel

end OrdinaryLieb.Exchange
