module
public import OrdinaryLieb.ActiveReduction

/-! Choose the fresh subspace by its actual rank. Zero padding handles singular Gram matrices. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n b : ℕ}


open Module
omit [DecidableEq D] in
theorem coordinates (V : Fin b → D → ℂ) :
    ∃ Z : (D → ℂ) → (Fin b ⊕ D → ℂ), ∃ F : Fin b → Fin b → ℂ,
      (∀ x y, ip (Z x) (Z y) = ip x y) ∧ ∀ i, Z (V i) = padLeft D (F i) := by
  let S := Submodule.span ℂ (Set.range V)
  obtain ⟨W,hW,_,he⟩ := orthogonal_coordinates S
  let d := finrank ℂ S
  have hd : d ≤ b := (finrank_range_le_card (R:=ℂ) V).trans_eq (Fintype.card_fin _)
  let a (x : D → ℂ) (i : Fin b) := if hi : i.val < d then ip (W ⟨i,hi⟩) x else 0
  let p (x : D → ℂ) := ∑ i, ip (W i) x • W i
  have hp (x y) : ip x (p y) = ip (a x) (a y) := by
    simp only [p,ip_sum,ip_smul]
    rw [ip_eq (a x)]
    refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ ?_ ?_
    · intro i hi
      have ha : ¬ i.val < d := fun h => hi ⟨⟨_,h⟩,rfl⟩
      simp [a,ha]
    intro i
    simp only [a,Fin.val_castLE,dite_eq_left i.isLt,ip_conj,mul_comm];rfl
  have hr (x y) : ip (p x) y = ip (a x) (a y) := by
    rw [← ip_conj,hp,ip_conj]
  have hq (x y) : ip (p x) (p y) = ip (a x) (a y) := by
    have h : p x ∈ S := Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hW _)
    have hx : p (p x) = p x := he _ h
    rw [hp,← hr,hx,hr]
  refine ⟨fun x => Sum.elim (a x) (x-p x),a ∘ V,fun x y => ?_,fun i => ?_⟩
  · rw [ip_eq,Fintype.sum_sum_type]
    change ip (a x) (a y) + ip (x-p x) (y-p y) = _
    rw [ip_sub,show ∀ u v w : D → ℂ, ip (u-v) w = ip u w-ip v w from
      fun u v w => by simp [ip_eq,sub_mul,sum_sub_distrib]]
    rw [show ip (x-p x) (p y) = ip x (p y)-ip (p x) (p y) by
      simp [ip_eq,sub_mul,sum_sub_distrib],hp,hr,hq]; ring
  have hi : p (V i) = V i := he _ (Submodule.subset_span (Set.mem_range_self _))
  dsimp only [Function.comp_apply]
  rw [hi,sub_self];rfl

theorem splitGram {H : Matrix (Fin (m+k)) (Fin (m+k)) ℂ} (hh : H.PosSemidef) :
    ∃ W : Fin (m+k) → Fin k ⊕ Fin (m+k) → ℂ, ∃ F : Fin k → Fin k → ℂ,
    (∀ i j, H i j = ip (W j) (W i)) ∧ W ∘ Fin.natAdd m = padLeft (Fin (m+k)) ∘ F := by
  obtain ⟨M,rfl⟩ := Cap.factor_psd hh
  obtain ⟨Z,F,hZ,hF⟩ := coordinates (M ∘ Fin.natAdd m)
  refine ⟨Z ∘ M,F,fun i j => ?_,funext hF⟩
  change _ = ip (Z (M j)) (Z (M i))
  rw [hZ,Matrix.mul_apply,ip_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _ 

end OrdinaryLieb.Slots
