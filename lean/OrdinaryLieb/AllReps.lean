module
public import OrdinaryLieb.Decomposition
public import OrdinaryLieb.Permanent

/-! Passing dominance between irreducibles, arbitrary nonzero finite-dimensional
representations, and arbitrary finite label types. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Module Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Perm ι) V)

def charGap (A : Matrix ι ι ℂ) (χ : Perm ι → ℂ) : ℂ :=
  χ 1 * A.permanent - ∑ g : Perm ι, χ g * word A g

theorem charGap_add (A : Matrix ι ι ℂ) (χ ψ : Perm ι → ℂ) :
    charGap A (χ + ψ) = charGap A χ + charGap A ψ := by
  simp only [charGap, Pi.add_apply, add_mul, sum_add_distrib]
  ring

theorem charGap_iff [FiniteDimensional ℂ V] [Nontrivial V] (A : Matrix ι ι ℂ) :
    0 ≤ charGap A ρ.character ↔ immanant ρ A ≤ A.permanent := by
  have hd : (finrank ℂ V : ℂ) ≠ 0 := deg_ne_zero
  have hde : (0 : ℝ) < ↑(finrank ℂ V) := by exact_mod_cast (finrank_pos (R := ℂ) (M := V))
  have h : charGap A ρ.character =
      (finrank ℂ V : ℂ) * (A.permanent - immanant ρ A) := by
    rw [charGap, Representation.char_one, immanant, mul_sub, mul_sum]
    simp only [score, ← mul_assoc, mul_div_cancel₀ _ hd]
  rw [h, ← sub_nonneg (a := A.permanent) (b := immanant ρ A),
    Complex.nonneg_iff, Complex.nonneg_iff, Complex.mul_re, Complex.mul_im]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero,
    mul_nonneg_iff_of_pos_left hde, eq_comm (a := (0 : ℝ)), mul_eq_zero, hde.ne',
    false_or]

theorem charGap_sum (A : Matrix ι ι ℂ)
    (h : ∀ χ : Perm ι → ℂ, SimpleChar χ → 0 ≤ charGap A χ)
    (l : List (Perm ι → ℂ)) (hl : ∀ χ ∈ l, SimpleChar χ) : 0 ≤ charGap A l.sum := by
  induction l with
  | nil => simp [charGap]
  | cons χ l ih =>
    rw [List.sum_cons, charGap_add]
    exact add_nonneg (h χ (hl χ (List.mem_cons_self ..)))
      (ih (fun ψ hp => hl ψ (List.mem_cons_of_mem _ hp)))

theorem of_all_irreducibles [FiniteDimensional ℂ V] [Nontrivial V]
    (A : Matrix ι ι ℂ)
    (h : ∀ (d : ℕ) [NeZero d] (π : Representation ℂ (Perm ι) (Fin d → ℂ)),
      π.IsIrreducible → immanant π A ≤ A.permanent) : immanant ρ A ≤ A.permanent := by
  obtain ⟨l,hl,e⟩ := decompose_char ρ
  rw [← charGap_iff, e]
  refine charGap_sum A ?_ l hl
  rintro χ ⟨d,hd,π,hπ,rfl⟩
  exact (charGap_iff π A).mpr (h d π hπ)

def relabel (e : κ ≃ ι) : Representation ℂ (Perm κ) V :=
  MonoidHom.comp ρ e.permCongrHom.toMonoidHom

omit [DecidableEq ι] [DecidableEq κ] in
theorem word_congr (e : κ ≃ ι) (A : Matrix ι ι ℂ) (σ : Perm κ) :
    word (A.submatrix e e) σ = word A (e.permCongr σ) := by
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  simp [Equiv.permCongr_apply]

theorem permanent_congr (e : κ ≃ ι) (A : Matrix ι ι ℂ) :
    (A.submatrix e e).permanent = A.permanent :=
  Fintype.sum_equiv e.permCongr _ _ (word_congr e A)

theorem immanant_congr (e : κ ≃ ι) (A : Matrix ι ι ℂ) :
    immanant (relabel ρ e) (A.submatrix e e) = immanant ρ A := by
  refine Fintype.sum_equiv e.permCongr _ _ ?_
  intro σ
  rw [word_congr]
  rfl

theorem of_cardinality [FiniteDimensional ℂ V] [Nontrivial V]
    (h : OrdinaryDominance (Fintype.card ι)) : Dominates ρ := by
  intro A ha
  let e := (Fintype.equivFin ι).symm
  rw [← immanant_congr ρ e, ← permanent_congr e]
  exact of_all_irreducibles _ _ (fun d _ π hπ => h d π hπ _ (ha.submatrix _))

end OrdinaryLieb
