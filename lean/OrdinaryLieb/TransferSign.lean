module
public import OrdinaryLieb.ColumnProfiles

/-! Signs of the transfer in the two separated regimes, and cancellation
of common columns. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange.Elim
open Finset
open scoped Classical
variable {X Y : Finset ℤ} {y z : ℤ}

theorem high_gain (h : ∀ y ∈ Y, y < z) : 0 < gain Y z := by
  have hx (y : ℤ) (hy : y ∈ Y) : (y:ℝ) < z := by exact_mod_cast h y hy
  rw [gain_raw (fun y hy => (hx y hy).ne')]
  exact div_pos (prod_pos fun y hy => by linarith [hx y hy])
    (prod_pos fun y hy => sub_pos.mpr (hx y hy))

theorem low_gain (h : ∀ y ∈ Y, z+1 < y) : 0 < gain Y z := by
  have hx (y : ℤ) (hy : y ∈ Y) : (z:ℝ)+1 < y := by exact_mod_cast h y hy
  rw [gain_raw (fun y hy => by linarith [hx y hy]),poly,poly,← prod_div_distrib]
  exact prod_pos fun y hy => div_pos_of_neg_of_neg (sub_neg.mpr (hx y hy)) (by linarith [hx y hy])

theorem high (h : ∀ y ∈ Y, y < z) (hy : y ∈ Y) (hs : y-1 ∉ Y) :
    0 < coeff Y y z := by
  have hh : (y:ℝ) < z := by exact_mod_cast h y hy
  rw [coeff_eval hy (by linarith : (z:ℝ)+1 ≠ y)]
  exact div_pos (mul_pos (residue_pos hs) (high_gain h)) (by linarith)

theorem low (h : ∀ y ∈ Y, z+1 < y) (hy : y ∈ Y) :
    coeff Y y z ≤ 0 := by
  by_cases hs : y-1 ∈ Y
  · rw [coeff_zero hs]
  have hh : (z:ℝ)+1 < y := by exact_mod_cast h y hy
  rw [coeff_eval hy hh.ne]
  exact (div_neg_of_pos_of_neg (mul_pos (residue_pos hs) (low_gain h)) (sub_neg.mpr hh)).le

theorem node (hz : z+1 ∈ Y) (hs : z ∉ Y) (f : ℤ → ℝ) :
    (∑ y ∈ Y, coeff Y y z * f y) = -f (z+1) := by
  have hg : gain Y z = 0 := by
    rw [gain,poly,prod_eq_zero (mem_nodes.mpr ⟨hz,hs⟩) (sub_self (z:ℝ)),zero_div]
  have ho (y) (hy : y ∈ Y) (hne : y ≠ z+1) : coeff Y y z = 0 := by
    have ht : (z:ℝ)+1 ≠ y := by exact_mod_cast (Ne.symm hne)
    rw [coeff_eval hy ht,hg,mul_zero,zero_div]
  have he := total (allowed_iff.mpr (fun h => (hs h).elim))
  rw [sum_eq_single_of_mem (z+1) hz ho,hg,zero_sub] at he
  rw [sum_eq_single_of_mem (z+1) hz (fun y hy hn => by rw [ho y hy hn,zero_mul]),he,neg_one_mul]

theorem separated (h : ∀ z ∈ X, ∀ y ∈ Y, z+1 < y) :
    0 ≤ (-1:ℝ)^X.card * Z X Y := by
  induction X using Finset.induction_on generalizing Y with
  | empty => simp
  | @insert z X hz ih =>
    have hh : ∀ w ∈ insert z X, w ∉ tips Y := by
      intro w hw
      rw [allowed_iff]
      exact fun he => (show False by have := h w hw w he;omega).elim
    rw [recursion hh (mem_insert_self _ _),card_insert_of_notMem hz,pow_succ,mul_sum]
    refine sum_nonneg fun y hy => ?_
    rw [erase_insert hz,show ∀ a b c : ℝ, a*(-1)*(b*c) = (-b)*(a*c) from by intros;ring]
    exact mul_nonneg (neg_nonneg.mpr (low (h _ (mem_insert_self _ _)) hy))
      (ih fun w hw j hj => h w (mem_insert_of_mem hw) j (mem_erase.mp hj).2)

def Compatible (X Y : Finset ℤ) :=
  ∀ z ∈ X, (z+1 ∈ Y ∨ ∀ y ∈ Y, z+1 < y) ∧ (z ∈ Y → z-1 ∈ X)

theorem signed {X Y : Finset ℤ} (h : Compatible X Y) :
    0 ≤ (-1:ℝ)^X.card * Z X Y := by
  by_cases he : ∀ z ∈ X, ∀ y ∈ Y, z+1 < y
  · exact separated he
  push Not at he
  let S := X.filter fun z => z+1 ∈ Y
  obtain ⟨a,ha,b,hb,hab⟩ := he
  have hs : S.Nonempty := ⟨a,mem_filter.mpr ⟨ha,(h a ha).1.resolve_right
    (fun ht => (ht b hb).not_ge hab)⟩⟩
  let z := S.min' hs
  obtain ⟨hz,hy⟩ := mem_filter.mp (S.min'_mem hs)
  have hn : z ∉ Y := by
    intro ht
    have hp := S.min'_le (z-1) (mem_filter.mpr ⟨(h z hz).2 ht,by simpa⟩)
    exact (sub_lt_self z one_pos).not_ge hp
  have hw (w) (hw : w ∈ X) : w ∉ tips Y :=
    allowed_iff.mpr fun ht => (h w hw).1.resolve_right (fun hu => by have := hu w ht;omega)
  have hc : Compatible (X.erase z) (Y.erase (z+1)) := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    obtain ⟨h1,h2⟩ := h w hw
    constructor
    · exact h1.imp (fun he => mem_erase.mpr ⟨by omega,he⟩)
        fun he y ht => he y (mem_erase.mp ht).2
    intro ht
    have hh := mem_erase.mp ht
    exact mem_erase.mpr ⟨by omega,h2 hh.2⟩
  rw [recursion hw hz,node hy hn,← card_erase_add_one hz,pow_succ,mul_neg_one,neg_mul_neg]
  exact signed hc
termination_by X.card
decreasing_by exact card_erase_lt_of_mem hz

end OrdinaryLieb.Exchange.Elim
