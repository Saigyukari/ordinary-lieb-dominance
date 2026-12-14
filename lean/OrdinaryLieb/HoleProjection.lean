module
public import OrdinaryLieb.HoleBranch

/-! A rectangular projection with a fixed initial type has a nonzero
trace and a uniquely determined complementary type. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Exchange
open Equiv Finset Young YoungDiagram
open scoped Classical
variable {m k n b p : ℕ} {μ : m.Partition} {α : k.Partition} {Λ : (m+k).Partition}

abbrev back (m k : ℕ) : k ≤ m+k := Nat.le_add_left _ _

theorem after_reverse (m : ℕ) (g : SG k) :
    Fin.revPerm * extend (back m k) g * Fin.revPerm⁻¹ =
      after m k (Fin.revPerm * g * Fin.revPerm⁻¹) := by
  have he (j : Fin k) : Fin.revPerm (j.castLE (back m k)) = j.rev.natAdd m := by
    ext
    simp only [Fin.revPerm_apply,Fin.val_rev,Fin.val_castLE,Fin.val_natAdd]
    omega
  have hu : (Fin.revPerm (n:=m+k))⁻¹ = Fin.revPerm := rfl
  have hv : (Fin.revPerm (n:=k))⁻¹ = Fin.revPerm := rfl
  rw [hu,hv]
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [Perm.mul_apply,Perm.mul_apply,after_out,extend_out _ _ (by
      rw [Fin.revPerm_apply,Fin.val_rev,Fin.val_castAdd];omega)]
    exact Fin.rev_rev _
  | right j =>
    have hx : Fin.revPerm (j.natAdd m) = j.rev.castLE (back m k) := by
      ext
      simp only [Fin.revPerm_apply,Fin.val_rev,Fin.val_castLE,Fin.val_natAdd]
      omega
    rw [Perm.mul_apply,Perm.mul_apply,after_in,hx,extend_in,he]
    rfl

theorem after_P (m : ℕ) (α : k.Partition) :
    placed (back m k) Fin.revPerm (P α) = induce (after m k) (P α) := by
  have he (x : A k) : placed (back m k) Fin.revPerm x =
      induce (after m k) (placed le_rfl Fin.revPerm x) := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      change placed _ _ (U g) = induce _ (placed _ _ (U g))
      rw [placed_eq,placed_eq,incl_refl,incl_U,← map_mul,← map_mul,← map_mul U Fin.revPerm g,
        ← map_mul,after_reverse,induce_U]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | smul _ _ hx => rw [map_smul,map_smul,map_smul,hx]
  rw [he,placed_P_self]

theorem mirror_unique {δ : k.Partition} (a : Mirror b p μ α) (d : Mirror b p μ δ) : α=δ := by
  apply col_ext
  intro i
  by_cases hi : i<p
  · have h1 := a.symm.cols i hi
    have h2 := d.symm.cols i hi
    omega
  rw [(col_zero α i).mpr (by have := a.right;omega),(col_zero δ i).mpr (by have := d.right;omega)]

theorem mirror_projection (hr : ofPartition Λ = rect b p) (a : Mirror b p μ α) :
    P Λ * incl (cut m k) (P μ) * induce (after m k) (P α) =
    P Λ * incl (cut m k) (P μ) := by
  rw [← after_P]
  symm
  calc
    _ = ∑ ξ : k.Partition, P Λ * incl (cut m k) (P μ) * placed (back m k) Fin.revPerm (P ξ) := by
      rw [← mul_sum,← map_sum,sum_P,map_one,mul_one]
    _ = _ := by
      rw [sum_eq_single_of_mem α (mem_univ _)]
      intro ξ _ hn
      by_contra he
      exact hn (mirror_unique (rectangle_mirror _ _ rfl hr he) a)

theorem inside_rect (hh : height μ ≤ b) (hw : width μ ≤ p) :
    ofPartition μ ≤ rect b p := by
  intro i hi
  exact mem_rect.mpr ⟨(lt_colLen_zero_of_mem (μ := ofPartition μ) hi).trans_le hh,
    (mem_iff_lt_rowLen.mp hi).trans_le (((ofPartition μ).rowLen_anti 0 i.1 (Nat.zero_le _)).trans hw)⟩

theorem rectangle_trace (hr : ofPartition Λ = rect b p)
    (hh : height μ ≤ b) (hw : width μ ≤ p) :
    0 < reg (P Λ * incl (cut m k) (P μ)) := by
  rw [reg_P_mul,tr_incl_P]
  apply mul_pos (pl_pos Λ)
  exact mass_pos (Chains.paths_pos (by rw [hr];exact inside_rect hh hw)).ne'

theorem mirror_exists (hr : ofPartition Λ = rect b p)
    (hh : height μ ≤ b) (hw : width μ ≤ p) :
    ∃ α : k.Partition, Mirror b p μ α := by
  have hn : P Λ * incl (cut m k) (P μ) ≠ 0 := fun e =>
    (rectangle_trace hr hh hw).ne' (by rw [e,map_zero])
  have he : (∑ ξ : k.Partition, P Λ * incl (cut m k) (P μ) * placed (back m k) Fin.revPerm (P ξ)) ≠ 0 := by
    rw [← mul_sum,← map_sum,sum_P,map_one,mul_one]
    exact hn
  obtain ⟨ξ,_,hξ⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨ξ,rectangle_mirror _ _ rfl hr hξ⟩

end OrdinaryLieb.Exchange
