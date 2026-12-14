module
public import OrdinaryLieb.ColorCount
public import OrdinaryLieb.ShapeBounds
public import TauCeti.Combinatorics.Young.BetaNumbers

/-! Count all possible first factors using distinct occupied sites. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open YoungDiagram Finset Young
open scoped Classical
variable {h n w : ℕ} {Λ : n.Partition} {α β : YoungDiagram}

def sites (h : ℕ) (α : YoungDiagram) : Finset ℕ :=
  univ.image fun i : Fin h => α.betaNumber h i

theorem sites_mem (v : Window Λ h w) (e : α ≤ ofPartition Λ) :
    sites h α ∈ (range (h+w)).powersetCard h := by
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have ht := ((rowLen_le_of_le e j).trans ((ofPartition Λ).rowLen_anti 0 j (Nat.zero_le _))).trans v.width
    rw [mem_range,betaNumber_def]
    omega
  · rw [sites,card_image_of_injective _ (α.strictAnti_betaNumber h).injective,card_univ,Fintype.card_fin]

theorem sites_inj (ha : α.colLen 0 ≤ h) (hb : β.colLen 0 ≤ h)
    (e : sites h α = sites h β) : α = β := by
  have he := congrArg (fun t : Finset ℕ => (t : Set ℕ)) e
  simp only [sites,coe_image,coe_univ,Set.image_univ] at he
  have ht := StrictMono.eq_of_range_eq (α.strictAnti_betaNumber h).dual_right
    (β.strictAnti_betaNumber h).dual_right (by rw [Set.range_comp,Set.range_comp,he])
  exact eq_of_betaNumber_eq ha hb (fun i hi => congrFun ht ⟨i,hi⟩)

abbrev Diags := (Σ m : ℕ, m.Partition)
def candidates (Λ : n.Partition) : Finset Diags :=
  ((range (n+1)).sigma fun m => (univ : Finset m.Partition)).filter
    (fun d => ofPartition d.2 ≤ ofPartition Λ)

theorem candidates_le (v : Window Λ h w) :
    (candidates Λ).card ≤ (h+w).choose h := by
  rw [← card_range (h+w),← card_powersetCard]
  refine card_le_card_of_injOn (fun d => sites h (ofPartition d.2))
    (fun _ hd => sites_mem v (mem_filter.mp hd).2) ?_
  rintro ⟨m,a⟩ ha ⟨k,b⟩ hb he
  have ht : ofPartition a = ofPartition b := sites_inj
    ((colLen_le_of_le (mem_filter.mp ha).2 0).trans v.height)
    ((colLen_le_of_le (mem_filter.mp hb).2 0).trans v.height) he
  have hh : m = k := by simpa only [card_ofPartition] using congrArg (fun x => x.cells.card) ht
  subst k
  rw [ofPartition_injective ht]

theorem multiplicities_le (v : Window Λ h w) :
    ∑ m ∈ range (n+1), multiplicities Λ m (n-m) ≤
      (h+w).choose h * dimension h (ofPartition Λ)^2 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (candidates_le v))
  rw [← Nat.nsmul_eq_mul,← sum_const,candidates,sum_filter,sum_sigma]
  exact sum_le_sum fun m _ => sum_le_sum fun α _ => lr_sq_mask v.height (ofPartition α) (n-m)

end OrdinaryLieb.Colors
