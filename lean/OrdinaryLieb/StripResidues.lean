module
public import OrdinaryLieb.StripDistribution

/-! Rational interpolation on an integer set. Nodes and poles are kept
disjoint so that every permitted evaluation is literally defined. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange.Elim
open Finset Filter Topology
open scoped Classical
variable {Y : Finset ℤ} {y j w : ℤ} {x : ℝ}

def shifted (Y : Finset ℤ) := Y.image (fun y => y-1)
def nodes (Y : Finset ℤ) := shifted Y \ Y
def tips (Y : Finset ℤ) := Y \ shifted Y
def poly (Y : Finset ℤ) (x : ℝ) := ∏ y ∈ Y, (x-y)
def gain (Y : Finset ℤ) (x : ℝ) := poly (nodes Y) x / poly (tips Y) x
def coeff (Y : Finset ℤ) (y : ℤ) (x : ℝ) :=
  residue Y y * poly ((nodes Y).erase (y-1)) x / poly (tips Y) x

@[simp] theorem mem_shifted : w ∈ shifted Y ↔ w+1 ∈ Y := by
  simp only [shifted,mem_image]
  exact ⟨by rintro ⟨y,hy,rfl⟩;simpa,fun h => ⟨w+1,h,by omega⟩⟩
@[simp] theorem mem_nodes : w ∈ nodes Y ↔ w+1 ∈ Y ∧ w ∉ Y := by simp [nodes]
@[simp] theorem mem_tips : w ∈ tips Y ↔ w ∈ Y ∧ w+1 ∉ Y := by simp [tips]
theorem allowed_iff : w ∉ tips Y ↔ (w ∈ Y → w+1 ∈ Y) := by simp

theorem allowed_erase (hw : w ∉ tips Y) (hy : y-1 ∉ Y) : w ∉ tips (Y.erase y) := by
  rw [allowed_iff] at hw ⊢
  intro hm
  refine mem_erase.mpr ⟨?_, hw (mem_erase.mp hm).2⟩
  intro he
  exact hy (by rw [← he,add_sub_cancel_right];exact (mem_erase.mp hm).2)

theorem residue_pos (hy : y-1 ∉ Y) : 0 < residue Y y := by
  refine prod_pos fun j hj => ?_
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  have hh : j ≠ y-1 := by rintro rfl;contradiction
  by_cases he : y < j
  · apply div_pos_of_neg_of_neg
    · have : (y:ℝ) < j := by exact_mod_cast he
      linarith
    exact sub_neg.mpr (by exact_mod_cast he)
  have ht : (j:ℝ) < (y:ℝ)-1 := by exact_mod_cast (show j < y-1 by omega)
  exact div_pos (sub_pos.mpr ht) (by linarith)

theorem residue_zero (hy : y-1 ∈ Y) : residue Y y = 0 := by
  exact prod_eq_zero (mem_erase.mpr ⟨by omega,hy⟩) (by push_cast;rw [sub_self,zero_div])

theorem residue_remove (hy : y ∈ Y) (hn : j ≠ y) :
    residue Y j = residue (Y.erase y) j * (((j:ℝ)-1-y)/(j-y)) := by
  rw [residue,residue,erase_right_comm,
    prod_erase_mul _ _ (mem_erase.mpr ⟨Ne.symm hn,hy⟩)]

theorem coeff_zero (hy : y-1 ∈ Y) (x : ℝ) : coeff Y y x = 0 := by
  rw [coeff,residue_zero hy,zero_mul,zero_div]

theorem poly_ne (hx : ∀ y ∈ Y, x ≠ (y:ℝ)) : poly Y x ≠ 0 :=
  prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (hx y hy)

theorem poly_tips (hw : w ∉ tips Y) : poly (tips Y) w ≠ 0 :=
  poly_ne fun _ hy => Int.cast_injective.ne (by rintro rfl;contradiction)

theorem coeff_cont (hw : w ∉ tips Y) (y : ℤ) : ContinuousAt (coeff Y y) (w:ℝ) := by
  unfold coeff
  apply ContinuousAt.div _ _ (poly_tips hw) <;> unfold poly <;> fun_prop

theorem gain_cont (hw : w ∉ tips Y) : ContinuousAt (gain Y) (w:ℝ) := by
  unfold gain
  apply ContinuousAt.div _ _ (poly_tips hw) <;> unfold poly <;> fun_prop

theorem gain_mul (hy : y ∈ Y) (x : ℝ) :
    coeff Y y x * (x+1-y) = residue Y y * gain Y x := by
  by_cases hn : y-1 ∈ Y
  · rw [coeff_zero hn,residue_zero hn,zero_mul,zero_mul]
  have he : y-1 ∈ nodes Y := mem_nodes.mpr ⟨by simpa,hn⟩
  have hp : poly ((nodes Y).erase (y-1)) x * (x+1-y) = poly (nodes Y) x := by
    rw [show x+1-y = x-((y-1:ℤ):ℝ) by push_cast;ring]
    exact prod_erase_mul _ (fun v : ℤ => x-v) he
  rw [coeff,gain,div_mul_eq_mul_div,mul_assoc,hp,mul_div_assoc]

def Generic (Y : Finset ℤ) (x : ℝ) := ∀ y ∈ Y, x ≠ y ∧ x+1 ≠ y

theorem generic_extend {f g : ℝ → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ z, Generic Y z → f z = g z) : f x = g x := by
  have he : ∀ᶠ z in 𝓝[≠] x, Generic Y z := by
    apply (eventually_all_finite Y.finite_toSet).mpr
    intro i _
    apply Eventually.filter_mono (nhdsNE_le_cofinite _)
    apply eventually_cofinite.mpr
    apply (Set.finite_singleton (i:ℝ) |>.insert ((i:ℝ)-1)).subset
    intro t ht
    simp only [Set.mem_ofPred_eq,not_and,not_not] at ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    by_cases hn : t = (i:ℝ)
    · exact Or.inr hn
    exact Or.inl (eq_sub_of_add_eq (ht hn))
  have eh : f =ᶠ[𝓝[≠] x] g := he.mono fun z hz => h z hz
  exact tendsto_nhds_unique ((hf.mono_left nhdsWithin_le_nhds).congr' eh)
    (hg.mono_left nhdsWithin_le_nhds)

theorem split_product (Y Z : Finset ℤ) (x : ℝ) :
    poly (Y \ Z) x * poly (Y ∩ Z) x = poly Y x := by
  unfold poly
  rw [← sdiff_inter_self_left Y Z,prod_sdiff inter_subset_left]

theorem gain_raw (hx : ∀ y ∈ Y, x ≠ (y:ℝ)) :
    gain Y x = poly Y (x+1) / poly Y x := by
  have h1 := poly_ne hx
  have h2 := poly_ne (Y := tips Y) (x := x) (fun y hy => hx y (mem_sdiff.mp hy).1)
  have h : poly Y (x+1) = poly (shifted Y) x := by
    unfold poly shifted
    rw [prod_image (fun _ _ _ _ he => sub_left_inj.mp he)]
    refine prod_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [h,gain,div_eq_div_iff h2 h1]
  conv_lhs =>
    rhs
    rw [← split_product Y (shifted Y) x]
  conv_rhs =>
    lhs
    rw [← split_product (shifted Y) Y x]
  rw [inter_comm Y]
  unfold tips nodes
  ring

end OrdinaryLieb.Exchange.Elim
