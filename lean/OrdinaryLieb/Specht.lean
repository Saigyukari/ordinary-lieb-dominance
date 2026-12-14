module
public import OrdinaryLieb.Kernel
public import OrdinaryLieb.AllReps
public import TauCeti.RepresentationTheory.Simple.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
public import TauCeti.RepresentationTheory.Symmetric.Specht.Transposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-! Bridge to the classification by partitions. We use the complex Specht
modules and the integral trace formulas of the Tau Ceti library. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open TauCeti Equiv Module Finset YoungDiagram CategoryTheory
open scoped ComplexOrder
variable {n : ℕ}

abbrev S (μ : n.Partition) : Representation ℂ (Perm (Fin n)) (spechtModuleℂ μ) := (spechtModuleℂ μ).ρ
def X (μ : n.Partition) : Perm (Fin n) → ℂ := (spechtModuleℂ μ).character

theorem X_eq (μ : n.Partition) (g : Perm (Fin n)) : X μ g = (spechtChar μ g : ℂ) :=
  character_spechtModuleℂ_intCast μ g

theorem X_char (μ : n.Partition) : X μ = (S μ).character := rfl

instance irrep (μ : n.Partition) : (S μ).IsIrreducible :=
  FDRep.isIrreducible_of_simple (spechtModuleℂ μ)

instance nonempty_module (μ : n.Partition) : Nontrivial (spechtModuleℂ μ) := by
  apply (finrank_pos_iff (R := ℂ)).mp
  rw [finrank_spechtModuleℂ]
  have he := spechtChar_one_pos μ
  rw [spechtChar_one] at he
  exact_mod_cast he

theorem simple (μ : n.Partition) : SimpleChar (X μ) :=
  simple_of_irreducible (S μ)

theorem all_simple {χ : Perm (Fin n) → ℂ} (h : SimpleChar χ) :
    ∃! μ : n.Partition, χ = X μ := by
  obtain ⟨d,hd,ρ,hρ,rfl⟩ := h
  let _ : Simple (FDRep.of ρ) := (FDRep.simple_iff_isIrreducible _).mpr hρ
  have e : ∀ μ : n.Partition, X μ = fun σ => (spechtChar μ σ : ℂ) :=
    fun μ => funext (X_eq μ)
  simp_rw [e]
  exact existsUnique_character_eq_spechtChar (FDRep.of ρ)

theorem X_injective : Function.Injective (X (n := n)) :=
  spechtModuleℂ_character_injective

def shapeEquiv (n : ℕ) : n.Partition ≃ ↥(table (Perm (Fin n))) :=
  Equiv.ofBijective (fun μ => ⟨X μ, mem_table.mpr (simple μ)⟩)
    ⟨fun _ _ h => X_injective (congrArg Subtype.val h), fun χ => by
      obtain ⟨μ,hμ,_⟩ := all_simple (table_simple χ.property)
      exact ⟨μ, Subtype.ext hμ.symm⟩⟩

theorem target_iff (n : ℕ) : OrdinaryDominance n ↔
    ∀ μ : n.Partition, ∀ A : Matrix (Fin n) (Fin n) ℂ,
      A.PosSemidef → value (X μ) A ≤ A.permanent := by
  constructor
  · intro h μ A ha
    rw [X_char,value_rep]
    exact of_all_irreducibles (S μ) A (fun d _ ρ hρ => h d ρ hρ A ha)
  · intro h d _ ρ hρ A ha
    obtain ⟨μ,hμ,_⟩ := all_simple (simple_of_irreducible ρ)
    rw [← value_rep, hμ]
    exact h μ A ha

theorem hook_degree (μ : n.Partition) :
    X μ 1 * ∏ c ∈ (ofPartition μ).cells, ((ofPartition μ).hookLength c : ℂ) =
      (n.factorial : ℂ) := by
  rw [X_eq, spechtChar_one]
  exact_mod_cast finrank_spechtModule_mul_prod_hookLength μ

def contentSum (μ : n.Partition) := ∑ c ∈ (ofPartition μ).cells, cellContent c

theorem swap_ratio (μ : n.Partition) {i j : Fin n} (hij : i ≠ j) :
    (n:ℂ) * (n-1) * characterRatio (X μ) (swap i j) = 2 * (contentSum μ : ℂ) := by
  unfold characterRatio
  rw [← mul_div_assoc]
  apply (div_eq_iff (simple μ).degree_ne).mpr
  rw [X_eq,X_eq]
  exact_mod_cast mul_spechtChar_swap μ hij

theorem transposed (μ : n.Partition) (g : Perm (Fin n)) :
    X μ.conjugate g = (Perm.sign g : ℤ) * X μ g := by
  rw [X_eq, X_eq, spechtChar_conjugate, Int.cast_mul]

theorem transposed_ratio (μ : n.Partition) (g : Perm (Fin n)) :
    characterRatio (X μ.conjugate) g = (Perm.sign g : ℤ) * characterRatio (X μ) g := by
  simp [characterRatio, transposed, mul_div_assoc]

end OrdinaryLieb.Young
