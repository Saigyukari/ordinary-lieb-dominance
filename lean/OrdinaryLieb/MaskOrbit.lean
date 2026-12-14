module
public import OrdinaryLieb.MaskTail

/-! Moving the marked positions and averaging over a complete permutation
orbit of the old state. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Slots
open Equiv Finset Young Exchange Matrix Gauss ComplexConjugate
open scoped Classical ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {m k n : ℕ}

variable {b : ℕ} (u v : D → ℂ)
theorem op_perm (g : SG m) (i : Fin m) (y : Ket m D) :
    op u v (g i) *ᵥ run (U g) y = run (U g) (op u v i *ᵥ y) := by
  funext w
  simp only [op_at,run_U,Function.update_comp_eq_of_injective _ g.injective,
    Function.comp_apply]

theorem mask_perm (g : SG m) (s : Finset (Fin m)) (y : Ket m D) :
    mask u v (s.image g) *ᵥ run (U g) y = run (U g) (mask u v s *ᵥ y) := by
  induction s using Finset.induction_on with
  | empty => rw [image_empty,mask_empty,one_mulVec,one_mulVec]
  | @insert i s hi ih =>
    rw [image_insert,mask_insert _ _ (show g i ∉ s.image g from
      fun h => hi (by simpa using h)),mask_insert _ _ hi,← mulVec_mulVec,ih,
      op_perm,mulVec_mulVec]

theorem hit_perm (g : SG m) (s : Finset (Fin m)) (y : Ket m D) (V : Fin b → D → ℂ) :
    hit (run (U g) y) V (s.image g) = hit y V s := by
  rw [hit,hit,card_image_of_injective _ g.injective]
  congr 1
  apply probe_congr
  intro u v
  rw [mask_perm,run_move,dag_U,← run_mul,← map_mul,inv_mul_cancel,map_one,run_one]

theorem perms_move {s t : Finset (Fin m)} (he : s.card = t.card) : ∃ g : SG m, s.image g=t := by
  let e := equivOfCardEq he
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le (image_subset_iff.mpr
    (fun i hi => e.extendSubtype_mem i hi)) ?_⟩
  rw [card_image_of_injective _ (Equiv.injective _),he]

theorem perm_subsets (s : Finset (Fin m)) (g : SG m) (j : ℕ) {I : Type} [AddCommMonoid I]
    (F : Finset (Fin m) → I) :
    ∑ t ∈ powersetCard j (s.image g), F t = ∑ t ∈ powersetCard j s, F (t.image g) := by
  symm
  have h (x : SG m) (t : Finset (Fin m)) : (t.image x).image (⇑x⁻¹) = t := by
    rw [image_image];simp
  have hn (s) (x : SG m) (t) (ht : t ∈ powersetCard j s) :
      t.image x ∈ powersetCard j (s.image x) :=
    mem_powersetCard.mpr ⟨image_mono _ (mem_powersetCard.mp ht).1,
      (card_image_of_injective _ x.injective).trans (mem_powersetCard.mp ht).2⟩
  refine sum_bij' (fun t _ => t.image g) (fun t _ => t.image (⇑g⁻¹)) (hn _ _) ?_
    (fun t _ => h g t) (fun t _ => ?_) (fun _ _ => rfl)
  · intro t ht
    simpa only [h] using hn _ g⁻¹ t ht
  simpa only [inv_inv] using h g⁻¹ t

theorem BOn_perm (g : SG m) (s : Finset (Fin m)) (y : Ket m D) (V : Fin b → D → ℂ) (j : ℕ) :
    BOn (run (U g) y) V (s.image g) j = BOn y V s j := by
  rw [BOn,BOn,perm_subsets]
  exact sum_congr rfl fun t _ => hit_perm _ _ _ _

theorem B_perm (g : SG m) (y : Ket m D) (V : Fin b → D → ℂ) (j : ℕ) :
    B (run (U g) y) V j = B y V j := by
  simpa only [B,image_univ_of_surjective g.surjective] using BOn_perm g univ y V j

theorem B_average (y : Ket (m+k) D) (V : Fin (n+k) → D → ℂ) :
    ((m+k).factorial:ℝ) * B y V k =
      ((m+k).choose k:ℝ) * ∑ g : SG (m+k), cutTest (run (U g) y) (built V) := by
  let t := unseen (cut m k)
  have ht : t.card = k := by rw [show t=unseen _ from rfl,card_unseen];omega
  have hc (s) (hs : s ∈ powersetCard k (univ : Finset (Fin (m+k)))) :
      ∑ g : SG (m+k), hit (run (U g) y) V s =
      ∑ g : SG (m+k), cutTest (run (U g) y) (built V) := by
    obtain ⟨a,rfl⟩ := perms_move (ht.trans (mem_powersetCard.mp hs).2.symm)
    rw [← Equiv.sum_comp (Equiv.mulLeft a)]
    exact sum_congr rfl fun g _ => by
      change hit (run (U (a*g)) y) V _ = _
      rw [map_mul,run_mul,hit_perm];exact hit_tail _ _
  have hh := sum_congr (s₁:=univ) rfl fun g _ => B_perm g y V k
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [← hh]
  unfold B BOn
  rw [sum_comm,sum_congr rfl hc,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

end OrdinaryLieb.Slots
