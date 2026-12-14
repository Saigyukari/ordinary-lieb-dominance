module
public import OrdinaryLieb.StripResidues

/-! Partial fractions and the rank-one change under deletion. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange.Elim
open Finset Filter Topology
open scoped Classical
variable {Y : Finset ℤ} {y j w : ℤ} {x : ℝ}

theorem fractions (Y : Finset ℤ) (t : ℝ) (ht : ∀ y ∈ Y, t ≠ (y:ℝ)) :
    ∏ y ∈ Y, (t-1-y)/(t-y) = 1 - ∑ y ∈ Y, residue Y y/(t-y) := by
  induction Y using Finset.induction_on generalizing t with
  | empty => simp
  | @insert y Y hy ih =>
    have h0 := ht y (mem_insert_self _ _)
    have h1 (j) (hj : j ∈ Y) := ht j (mem_insert_of_mem hj)
    have h2 (j) (hj : j ∈ Y) : (y:ℝ) ≠ j :=
      Int.cast_injective.ne (by rintro rfl;contradiction)
    have hb : residue (insert y Y) y = 1 - ∑ j ∈ Y, residue Y j / ((y:ℝ)-j) := by
      rw [residue,erase_insert hy,ih _ h2]
    rw [prod_insert hy,sum_insert hy,hb,ih _ h1]
    have he : (∑ j ∈ Y, residue (insert y Y) j / (t-j)) =
        ((t-1-y)/(t-y))*(∑ j ∈ Y, residue Y j / (t-j)) +
        (∑ j ∈ Y, residue Y j / ((y:ℝ)-j))/(t-y) := by
      rw [mul_sum,sum_div,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [residue_remove (mem_insert_self y Y) (by rintro rfl;contradiction),erase_insert hy]
      have hn := h2 j hj
      have hu := h1 j hj
      field_simp [sub_ne_zero.mpr h0,sub_ne_zero.mpr hn,sub_ne_zero.mpr (Ne.symm hn),
        sub_ne_zero.mpr hu]
      ring
    rw [he]
    field_simp [sub_ne_zero.mpr h0]
    ring

theorem coeff_eval (hy : y ∈ Y) (hx : x+1 ≠ (y:ℝ)) :
    coeff Y y x = residue Y y * gain Y x / (x+1-y) :=
  (eq_div_iff (sub_ne_zero.mpr hx)).mpr (gain_mul hy x)

theorem total_generic (hx : Generic Y x) : ∑ y ∈ Y, coeff Y y x = gain Y x - 1 := by
  have hn (y) (hy : y ∈ Y) := (hx y hy).1
  have h1 (y) (hy : y ∈ Y) := (hx y hy).2
  have he := fractions Y (x+1) h1
  simp only [add_sub_cancel_right,prod_div_distrib] at he
  change poly Y x / poly Y (x+1) = _ at he
  calc
    _ = (∑ y ∈ Y, residue Y y / (x+1-y))*gain Y x := by
      rw [sum_mul]
      exact sum_congr rfl fun y hy => by rw [coeff_eval hy (h1 _ hy),div_mul_eq_mul_div]
    _ = _ := by
      rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq'.mp he),gain_raw hn]
      field_simp [poly_ne hn,poly_ne h1]

theorem total (hw : w ∉ tips Y) : ∑ y ∈ Y, coeff Y y w = gain Y w - 1 := by
  refine generic_extend (Y := Y) (x := w) (f := fun x => ∑ y ∈ Y, coeff Y y x)
    (g := fun x => gain Y x-1) (tendsto_finsetSum (f := coeff Y) Y (fun j _ => (coeff_cont hw j).tendsto))
    ((gain_cont hw).sub continuousAt_const) fun _ h => total_generic h

theorem gain_erase (hx : Generic Y x) (hy : y ∈ Y) :
    gain (Y.erase y) x = gain Y x * ((x-y)/(x+1-y)) := by
  have hn (j) (hj : j ∈ Y) := (hx j hj).1
  rw [gain_raw (fun j hj => hn j (mem_erase.mp hj).2),gain_raw hn]
  have he (w : ℝ) : poly Y w = (w-y)*poly (Y.erase y) w :=
    (mul_prod_erase _ (fun j : ℤ => w-j) hy).symm
  rw [he x,he (x+1)]
  field_simp [sub_ne_zero.mpr (hx _ hy).1,sub_ne_zero.mpr (hx _ hy).2]
  
theorem update_generic (hx : Generic Y x) (hy : y ∈ Y) (hj : j ∈ Y) (hne : j ≠ y) :
    residue Y y * coeff (Y.erase y) j x =
      residue Y y * coeff Y j x + residue (Y.erase y) j / ((j:ℝ)-y) * coeff Y y x := by
  rw [coeff_eval (mem_erase.mpr ⟨hne,hj⟩) (hx j hj).2,coeff_eval hj (hx j hj).2,
    coeff_eval hy (hx y hy).2,gain_erase hx hy,residue_remove hy hne]
  have hn : (j:ℝ) ≠ y := Int.cast_injective.ne hne
  field_simp [sub_ne_zero.mpr (hx j hj).2,sub_ne_zero.mpr (hx y hy).2,sub_ne_zero.mpr hn]
  ring

theorem update (hw : w ∉ tips Y) (hy : y ∈ Y) (h : y-1 ∉ Y) (hj : j ∈ Y) (hne : j ≠ y) :
    residue Y y * coeff (Y.erase y) j w =
      residue Y y * coeff Y j w + residue (Y.erase y) j / ((j:ℝ)-y) * coeff Y y w :=
  generic_extend (Y := Y) (x := w)
    (f := fun z => residue Y y * coeff (Y.erase y) j z)
    (g := fun z => residue Y y * coeff Y j z + residue (Y.erase y) j / ((j:ℝ)-y) * coeff Y y z)
    (continuousAt_const.mul (coeff_cont (allowed_erase hw h) j))
    ((continuousAt_const.mul (coeff_cont hw j)).add (continuousAt_const.mul (coeff_cont hw y)))
    fun _ hx => update_generic hx hy hj hne

end OrdinaryLieb.Exchange.Elim
