module
public import OrdinaryLieb.Character

/-! Finite character decomposition without a choice of character table.
We use only trace additivity on an invariant subspace and its quotient.
The resulting characters are realized on explicit complex coordinate spaces. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Module LinearMap

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V)

def inCoordinates (e : V ≃ₗ[ℂ] W) : Representation ℂ G W :=
  (e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp ρ

theorem inCoordinates_apply (e : V ≃ₗ[ℂ] W) (g : G) (w : W) :
    inCoordinates ρ e g w = e (ρ g (e.symm w)) := rfl

theorem char_coordinates [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (e : V ≃ₗ[ℂ] W) :
    (inCoordinates ρ e).character = ρ.character := by
  funext g
  exact LinearMap.trace_conj' (ρ g) e

theorem nontrivial_subreps [Nontrivial V] : Nontrivial (Subrepresentation ρ) := by
  refine ⟨⊥,⊤,fun h => ?_⟩
  exact bot_ne_top (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule ℂ V) = ⊤)

theorem coordinates_irreducible [Nontrivial W] [ρ.IsIrreducible] (e : V ≃ₗ[ℂ] W) :
    (inCoordinates ρ e).IsIrreducible := by
  let _ := nontrivial_subreps (inCoordinates ρ e)
  constructor
  intro S
  let U : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule.comap e.toLinearMap
      apply_mem_toSubmodule := by
        intro g x hx
        change e (ρ g x) ∈ S.toSubmodule
        have ht := S.apply_mem_toSubmodule g (v := e x) hx
        rwa [inCoordinates_apply, e.symm_apply_apply] at ht }
  have mem (x : V) : x ∈ U.toSubmodule ↔ e x ∈ S.toSubmodule := Iff.rfl
  rcases IsSimpleOrder.eq_bot_or_eq_top U with hu | hu
  · left
    apply Subrepresentation.toSubmodule_injective
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨x,rfl⟩ := e.surjective w
    have hx := (mem x).mpr hw
    rw [hu] at hx
    change x = 0 at hx
    change e x = 0
    rw [hx,map_zero]
  · right
    apply Subrepresentation.toSubmodule_injective
    apply eq_top_iff.mpr
    intro w _
    obtain ⟨x,rfl⟩ := e.surjective w
    apply (mem x).mp
    rw [hu]
    exact Submodule.mem_top

/-- A concrete ordinary irreducible character, independent of the
universe of its initial realization. -/
def SimpleChar (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (π : Representation ℂ G (Fin d → ℂ)),
    π.IsIrreducible ∧ χ = π.character

variable [FiniteDimensional ℂ V]

theorem simple_of_irreducible [Nontrivial V] [ρ.IsIrreducible] : SimpleChar ρ.character := by
  let e := (Module.finBasis ℂ V).equivFun
  let hd : NeZero (finrank ℂ V) := ⟨(finrank_pos (R := ℂ) (M := V)).ne'⟩
  exact ⟨_,hd,inCoordinates ρ e,coordinates_irreducible ρ e,(char_coordinates ρ e).symm⟩

theorem char_split (U : Subrepresentation ρ) :
    ρ.character = U.toRepresentation.character + U.quotient.character := by
  let p := U.toSubmodule
  let q := p.mkQ
  let i := p.subtype
  obtain ⟨t,ht⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr p.mkQ_surjective)
  have hqt (y) : q (t y) = y := DFunLike.congr_fun ht y
  let r : V →ₗ[ℂ] p :=
    (LinearMap.id - t.comp q).codRestrict p (by
      intro x
      apply (Submodule.Quotient.mk_eq_zero p).mp
      change q (x - t (q x)) = 0
      rw [map_sub, hqt, sub_self])
  have hri (x : p) : r (i x) = x := by
    apply Subtype.ext
    change (x : V) - t (q x) = x
    have hx : q x = 0 := (Submodule.Quotient.mk_eq_zero p).mpr x.property
    rw [hx,map_zero,sub_zero]
  funext g
  have he : ρ g = ((ρ g).comp i).comp r + ((ρ g).comp t).comp q := by
    ext x
    change ρ g x = ρ g (x - t (q x)) + ρ g (t (q x))
    rw [map_sub, sub_add_cancel]
  have e1 : r.comp ((ρ g).comp i) = U.toRepresentation g := by
    apply LinearMap.ext
    intro x
    exact hri (U.toRepresentation g x)
  have e2 : q.comp ((ρ g).comp t) = U.quotient g := by
    apply LinearMap.ext
    intro y
    change U.quotient g (q (t y)) = U.quotient g y
    rw [hqt]
  change trace ℂ V (ρ g) =
    trace ℂ p (U.toRepresentation g) + trace ℂ (V ⧸ p) (U.quotient g)
  rw [he, map_add, trace_comp_comm' r, trace_comp_comm' q, e1, e2]

omit [FiniteDimensional ℂ V] in
theorem reducible_subspace [Nontrivial V] (h : ¬ρ.IsIrreducible) :
    ∃ U : Subrepresentation ρ, U.toSubmodule ≠ ⊥ ∧ U.toSubmodule ≠ ⊤ := by
  let _ := nontrivial_subreps ρ
  by_contra! h'
  apply h
  constructor
  intro U
  by_cases hu : U.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hu)
  · exact Or.inr (Subrepresentation.toSubmodule_injective (h' U hu))

/-- Multiplicities are recorded as repetitions in the list. No
classification of irreducibles is used. -/
theorem decompose_char [Nontrivial V] :
    ∃ l : List (G → ℂ), (∀ χ ∈ l, SimpleChar χ) ∧ ρ.character = l.sum := by
  induction hn : finrank ℂ V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases h : ρ.IsIrreducible
    · exact ⟨[ρ.character],by simpa using simple_of_irreducible ρ,by simp⟩
    obtain ⟨U,hu,hu'⟩ := reducible_subspace ρ h
    have ht := Submodule.finrank_lt hu'
    let _ : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hu
    have hp := finrank_pos (R := ℂ) (M := U.toSubmodule)
    have hq := U.toSubmodule.finrank_quotient_add_finrank
    let _ : Nontrivial (V ⧸ U.toSubmodule) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
    obtain ⟨l,hl,he⟩ := ih _ (ht.trans_eq hn) U.toRepresentation rfl
    obtain ⟨l',hl',he'⟩ :=
      ih (finrank ℂ (V ⧸ U.toSubmodule)) (by omega) U.quotient rfl
    refine ⟨l ++ l',?_,?_⟩
    · intro χ hχ
      exact (List.mem_append.mp hχ).elim (hl χ) (hl' χ)
    · rw [List.sum_append,← he,← he',char_split ρ U]

end OrdinaryLieb
