module
public import OrdinaryLieb.ProductFilter
public import OrdinaryLieb.WindowDominance

/-! The only remaining input to dominance is now a scalar family of polynomial inequalities. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Spectral
open Equiv Finset Young Exchange Slots YoungDiagram
open scoped Classical
variable {m k n p r b q l : ℕ}


open scoped ComplexOrder
variable {Λ : n.Partition} {H : Matrix (Fin n) (Fin n) ℂ}

theorem one_row (h : height Λ ≤ 1) (H : Matrix (Fin n) (Fin n) ℂ) :
    value (X Λ) H = H.permanent := by
  let μ : Nat.Partition 0 := default
  let a := Nat.zero_le n
  have ha : Horizontal μ Λ := by
    refine horiz_columns.mpr fun i => ?_
    have he := (col_zero μ i).mpr ((width_bound μ).trans (Nat.zero_le i))
    rw [he,zero_add]
    exact ⟨Nat.zero_le _,(col_anti Λ (Nat.zero_le _)).trans h⟩
  have hi (g : SG n) : Inside (unseen a) g :=
    fun i hn => False.elim (hn ((mem_unseen _ _).mpr (Nat.zero_le _)))
  have hc (z : A n) : Commute (symmOn (unseen a)) z := by
    induction z using MonoidAlgebra.induction_on with
    | of g => exact (sym_right (hi g)).trans (sym_left (hi g)).symm
    | add _ _ h₁ h₂ => exact h₁.add_right h₂
    | smul _ _ h => exact h.smul_right _
  have hP : P μ = 1 := by simpa only [Fintype.sum_unique] using sum_P 0
  have hh := pieri a μ Λ
  rw [ite_eq_left ha,filterBlock,hP,map_one,one_mul] at hh
  have ht (g : SG n) : tr Λ (U g) = 1 := by
    apply mul_left_cancel₀ (fraction_pos μ Λ).ne'
    rw [← hh,← tr_central Λ hc,sym_right (hi g),mul_one]
  rw [value,permanent_eq_sum]
  refine sum_congr rfl fun g _ => ?_
  have e := shape_ratio false Λ g
  rw [ht] at e
  simp [shape,sgn] at e
  rw [e,one_mul]

def Outside :=
  ∀ h b : ℕ, 2 ≤ h → h ≤ b → ¬ Envelope.Region h b → AllTypes b (h-1)

theorem exclude (hob : Outside) (d : Least H Λ) : False := by
  have hh : 2 ≤ height Λ := by
    by_contra! hh
    have he := d.violates
    rw [excess,one_row (by omega),sub_self] at he
    exact lt_irrefl _ he
  have hb : height Λ ≤ width Λ := d.square 0 (by omega)
  by_cases ht : Envelope.Region (height Λ) (width Λ)
  · exact d.violates.not_ge ((excess_iff d.psd Λ).mpr (window_bound (d.window (by omega)) ht H d.psd))
  have ha : AllTypes (width Λ) (height Λ-1) := hob _ _ hh hb ht
  obtain ⟨μ,hμ,he⟩ := remove_top Λ rfl
  have hw : width μ ≤ width Λ := le_iff_forall_rowLen_le.mp hμ.sub 0
  have hm : height μ ≤ height Λ-1 := by
    have := he 0 (by omega)
    unfold height at *
    omega
  have hn := width_bound Λ
  have hl : n-(n-width Λ) = width Λ := by omega
  have ht' := d.obstructs (Nat.sub_le n _) hμ hl.symm (by omega) (by omega) hm
  apply ht'
  exact AllTypes.first_row _ (hw.trans hl.ge) hm (by omega) (hl.symm ▸ ha)

theorem from_outside (hob : Outside) (n : ℕ) : OrdinaryDominance n := by
  apply (target_iff n).mpr
  intro Λ H ha
  rw [← excess_iff ha]
  by_contra! hv
  let bad := univ.filter fun ν : n.Partition => 0 < excess H ν
  obtain ⟨μ,hμ,hm⟩ := exists_min_image bad height ⟨Λ,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  refine exclude hob (H:=H) (Λ:=μ) ⟨ha,(mem_filter.mp hμ).2,fun ν hh => ?_⟩
  exact le_of_not_gt fun hg => hh.not_ge (hm ν (mem_filter.mpr ⟨mem_univ _,hg⟩))

end OrdinaryLieb.Spectral
