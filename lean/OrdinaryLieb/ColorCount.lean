module
public import OrdinaryLieb.TwoColors

/-! Transport an arbitrary coloring to consecutive blocks, then cancel
the choice of the subset against the factorials of the two blocks. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Colors
open Equiv TauCeti Finset Young YoungDiagram
open scoped Classical
variable {n m k : ℕ}

theorem perm_subset (s : Finset (Fin (m+k))) (hs : s.card = m) :
    ∃ π : Perm (Fin (m+k)), ∀ x, π x ∈ s ↔ (x:ℕ) < m := by
  let t := (univ : Finset (Fin m)).map (Fin.castAddEmb k)
  have ht : t.card = s.card := by simp [t,hs]
  obtain ⟨π,hπ⟩ := Perm.exists_map_finset_eq t s ht
  refine ⟨π,fun x => ?_⟩
  rw [← hπ,mem_map_equiv,π.symm_apply_apply]
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.isLt
  · exact fun hx => mem_map.mpr ⟨⟨x.val,hx⟩,mem_univ _,Fin.ext rfl⟩

theorem fixed_block (Λ : (m+k).Partition) (s : Finset (Fin (m+k))) (hs : s.card = m) :
    fixed Λ s = m.factorial*k.factorial*(multiplicities Λ m k:ℝ)/(degree Λ:ℝ)^2 := by
  obtain ⟨π,hπ⟩ := perm_subset s hs
  have he (σ : Perm (Fin (m+k))) :
      invariant (π.permCongr σ) s ↔ σ ∈ (Perm.finSumPermHom m k).range := by
    rw [invariant,Perm.mem_range_finSumPermHom_iff]
    constructor
    · intro h x
      simpa only [permCongr_apply,π.symm_apply_apply,hπ] using h (π x)
    · intro h x
      obtain ⟨x,rfl⟩ := π.surjective x
      simpa only [permCongr_apply,π.symm_apply_apply,hπ] using h x
  rw [fixed,← block_norm Λ,← Equiv.sum_comp π.permCongr]
  simp only [he]
  simp only [permCongr_eq_mul,score_conj]
  rw [← sum_filter]
  symm
  refine sum_bij (fun p _ => Perm.finSumPermHom m k p) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun p _ => mem_filter.mpr ⟨mem_univ _,⟨p,rfl⟩⟩
  · exact fun _ _ _ _ hh => Perm.finSumPermHom_injective m k hh
  · intro σ hσ
    obtain ⟨p,hp⟩ := (mem_filter.mp hσ).2
    exact ⟨p,mem_univ _,hp⟩

theorem fixed_card (Λ : n.Partition) (s : Finset (Fin n)) (hm : s.card = m)
    (he : n = m+k) :
    fixed Λ s = m.factorial*k.factorial*(multiplicities Λ m k:ℝ)/(degree Λ:ℝ)^2 := by
  subst n
  exact fixed_block Λ s hm

theorem counted (Λ : n.Partition) :
    (2:ℝ)^n*coloredReturns (S Λ) (1/2) 2 =
      (n.factorial:ℝ)*(∑ m ∈ range (n+1), (multiplicities Λ m (n-m):ℝ))/(degree Λ:ℝ)^2 := by
  let f := fun m : ℕ => m.factorial*(n-m).factorial*(multiplicities Λ m (n-m):ℝ)/(degree Λ:ℝ)^2
  have he : ∀ s : Finset (Fin n), fixed Λ s = f s.card := fun s =>
    fixed_card Λ s rfl (Nat.add_sub_of_le (by simpa using card_le_univ s)).symm
  rw [average_fixed,sum_congr (s₂ := univ) rfl (fun s _ => he s),
    ← powerset_univ,sum_powerset_apply_card f,card_univ,Fintype.card_fin,mul_sum,sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hh : (n.choose m:ℝ)*m.factorial*(n-m).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hm))
  rw [nsmul_eq_mul,← hh]
  dsimp only [f]
  ring

end OrdinaryLieb.Colors
