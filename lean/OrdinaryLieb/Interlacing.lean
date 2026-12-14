module
public import OrdinaryLieb.Mixture

/-! An elementary monotonicity lemma for the two possible orders of
consecutive boxes. Values between corner contents can be filled in
monotonically since their weights vanish when the order cannot switch. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young
open scoped Classical

theorem monotone_extension {ι : Type*} (s : Finset ι) (c f : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, c i ≤ c j → f i ≤ f j) :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∀ i ∈ s, f i = g (c i) := by
  rcases s.eq_empty_or_nonempty with he | hn
  · exact ⟨fun _ => 0,monotone_const,by simp [he]⟩
  let l := (s.image f).min' (hn.image f)
  let r (x : ℝ) := insert l ((s.filter fun i => c i ≤ x).image f)
  have hr (x : ℝ) : (r x).Nonempty := ⟨l,mem_insert_self l _⟩
  refine ⟨fun x => (r x).max' (hr x),?_,?_⟩
  · intro x y hxy
    have hsub : r x ⊆ r y := by
      apply insert_subset_insert l
      apply image_subset_image
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hxy⟩
    exact le_max' _ _ (hsub (max'_mem _ (hr x)))
  intro i hi
  refine le_antisymm ?_ (max'_le _ _ _ ?_)
  · have hit : i ∈ s.filter (fun j => c j ≤ c i) := mem_filter.mpr ⟨hi,le_rfl⟩
    have hm : f i ∈ r (c i) := mem_insert_of_mem (mem_image_of_mem f hit)
    exact le_max' _ _ hm
  intro y hy
  change y ∈ insert l ((s.filter fun j => c j ≤ c i).image f) at hy
  rcases mem_insert.mp hy with rfl | hy
  · exact min'_le _ _ (mem_image_of_mem f hi)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact h _ (mem_filter.mp hj).1 _ hi (mem_filter.mp hj).2

theorem mix_mono {a b d : ℝ} {f : ℝ → ℝ} (hf : Monotone f) (hbd : b ≤ d)
    (hb : 1 ≤ (a-b)^2) (hd : 1 ≤ (a-d)^2) : mix f a b ≤ mix f a d := by
  have hb' := inv_le_one_of_one_le₀ hb
  have hd' := inv_le_one_of_one_le₀ hd
  have hb0 := lt_of_lt_of_le zero_lt_one hb
  have hd0 := lt_of_lt_of_le zero_lt_one hd
  rw [mix,mix,inv_pow,inv_pow]
  rcases le_total d a with hda | had
  · have he : (a-d)^2 ≤ (a-b)^2 := sq_le_sq' (by linarith) (by linarith)
    have h₁ := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (hf hbd))
    have h₂ := mul_nonneg (sub_nonneg.mpr (inv_anti₀ hd0 he)) (sub_nonneg.mpr (hf hda))
    linarith only [h₁,h₂]
  rcases le_total a b with hab | hba
  · have he : (a-b)^2 ≤ (a-d)^2 := by
      rw [← neg_sq (a-b),← neg_sq (a-d)]
      exact sq_le_sq' (by linarith) (by linarith)
    have h₁ := mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr (hf hbd))
    have h₂ := mul_nonneg (sub_nonneg.mpr (inv_anti₀ hb0 he)) (sub_nonneg.mpr (hf hab))
    linarith only [h₁,h₂]
  have h₁ := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (hf hba))
  have h₂ := mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr (hf had))
  linarith only [h₁,h₂]

variable {m n : ℕ}
theorem axial_separation {ρ : m.Partition} {ν : (m+1).Partition} {μ : (m+2).Partition}
    (h : ρ ∈ parents ν) (k : ν ∈ parents μ) : 1 ≤ (c ν μ - c ρ ν)^2 := by
  have he := c_ne h k
  obtain ⟨i,_,_,h₁⟩ := has_content h
  obtain ⟨j,_,_,h₂⟩ := has_content k
  rw [h₁,h₂] at he ⊢
  have hz : YoungDiagram.cellContent j ≠ YoungDiagram.cellContent i := by exact_mod_cast he
  rcases lt_or_gt_of_ne hz with e | e
  · have he' : 1 ≤ (YoungDiagram.cellContent i:ℝ) - YoungDiagram.cellContent j := by
      exact_mod_cast (show (1:ℤ) ≤ YoungDiagram.cellContent i - YoungDiagram.cellContent j by omega)
    rw [← neg_sq,neg_sub]
    exact one_le_pow₀ he'
  have he' : 1 ≤ (YoungDiagram.cellContent j:ℝ) - YoungDiagram.cellContent i := by
    exact_mod_cast (show (1:ℤ) ≤ YoungDiagram.cellContent j - YoungDiagram.cellContent i by omega)
  exact one_le_pow₀ he'

end OrdinaryLieb.Exchange
