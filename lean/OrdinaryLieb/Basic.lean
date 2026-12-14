module

public import OrdinaryLieb.Character
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! The ordinary immanant on complex matrices. The order on ℂ means the
difference is real and nonnegative. We derive positivity and monotonicity
from the Schur product theorem and the character correlation identity. -/

@[expose] public section
noncomputable section

namespace OrdinaryLieb
open Finset Module Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ (Perm ι) V)

/-- Column order agrees with Mathlib's permanent. -/
def word (A : Matrix ι ι ℂ) (σ : Perm ι) : ℂ := ∏ i, A (σ i) i

def immanant (A : Matrix ι ι ℂ) : ℂ := ∑ σ : Perm ι, score ρ σ * word A σ

/-- The claim for a fixed representation. -/
def Dominates : Prop :=
  ∀ A : Matrix ι ι ℂ, A.PosSemidef → immanant ρ A ≤ A.permanent

/-- All finite-dimensional complex ordinary irreducible representations at order n.
This declaration sets the target. -/
def OrdinaryDominance (n : ℕ) : Prop :=
  ∀ (d : ℕ) [NeZero d] (π : Representation ℂ (Perm (Fin n)) (Fin d → ℂ)),
    π.IsIrreducible → Dominates π

theorem permanent_eq_sum (A : Matrix ι ι ℂ) : A.permanent = ∑ σ : Perm ι, word A σ := rfl

omit [FiniteDimensional ℂ V] in
theorem gap (A : Matrix ι ι ℂ) :
    A.permanent - immanant ρ A = ∑ σ : Perm ι, (1 - score ρ σ) * word A σ := by
  simp only [permanent_eq_sum, immanant, ← sum_sub_distrib, sub_mul, one_mul]

/-- Hadamard product over the occupied tensor slots. -/
def orbitGram (A : Matrix ι ι ℂ) (s : Finset ι) : Matrix (Perm ι) (Perm ι) ℂ :=
  Matrix.of fun g h => ∏ i ∈ s, A (g⁻¹ i) (h⁻¹ i)

omit [Fintype ι] [DecidableEq ι] in
theorem orbitGram_empty (A : Matrix ι ι ℂ) :
    orbitGram A ∅ = vecMulVec (fun _ => (1 : ℂ)) (star (fun _ => (1 : ℂ))) := by
  apply Matrix.ext
  intro i j
  simp [orbitGram, vecMulVec]

omit [Fintype ι] in
theorem orbitGram_insert (A : Matrix ι ι ℂ) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    orbitGram A (insert i s) =
    A.submatrix (fun g : Perm ι => g⁻¹ i) (fun g : Perm ι => g⁻¹ i) ⊙ orbitGram A s := by
  apply Matrix.ext
  intro g h
  simp [orbitGram, prod_insert hi]

omit [Fintype ι] in
theorem orbitGram_psd {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (s : Finset ι) :
    (orbitGram A s).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    rw [orbitGram_empty]
    exact Matrix.posSemidef_vecMulVec_self_star _
  | @insert i s hi ih =>
    rw [orbitGram_insert _ _ _ hi]
    exact (ha.submatrix _).hadamard ih

omit [Fintype ι] in
theorem orbitGram_mono {A B : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hab : (B - A).PosSemidef) (s : Finset ι) :
    (orbitGram B s - orbitGram A s).PosSemidef := by
  have hb : B.PosSemidef := by simpa using hab.add ha
  induction s using Finset.induction_on with
  | empty =>
    rw [orbitGram_empty, orbitGram_empty, sub_self]
    exact Matrix.PosSemidef.zero
  | @insert i s hi ih =>
    let e : Perm ι → ι := fun g => g⁻¹ i
    have h := ((hab.submatrix e).hadamard (orbitGram_psd hb s)).add
      ((ha.submatrix e).hadamard ih)
    rw [show orbitGram B (insert i s) - orbitGram A (insert i s) =
       (B-A).submatrix e e ⊙ orbitGram B s + A.submatrix e e ⊙
         (orbitGram B s - orbitGram A s) by
       rw [orbitGram_insert _ _ _ hi, orbitGram_insert _ _ _ hi]
       apply Matrix.ext
       intro g h
       simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply,
          Matrix.submatrix_apply, e]
       ring]
    exact h

omit [DecidableEq ι] in
theorem orbitGram_word (A : Matrix ι ι ℂ) (g x : Perm ι) :
    orbitGram A univ g (g * x) = word A x := by
  symm
  refine Fintype.prod_equiv (g * x) _ _ ?_
  intro i
  simp

section Irreducible
variable [Nontrivial V] [ρ.IsIrreducible]

theorem immanant_formula (A : Matrix ι ι ℂ) :
    (charMass ρ : ℂ) * immanant ρ A =
        star ρ.character ⬝ᵥ (orbitGram A univ *ᵥ ρ.character) := by
  rw [immanant, Finset.mul_sum]
  simp_rw [← mul_assoc, ← char_correlation, sum_mul]
  rw [sum_comm]
  unfold mulVec dotProduct
  apply sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro x
  change _ = star (ρ.character g) * (orbitGram A univ g (g * x) * ρ.character (g*x))
  rw [orbitGram_word, Complex.star_def]
  ring

omit [ρ.IsIrreducible] in
theorem nonneg_of_mass_mul {w : ℂ} (h : 0 ≤ (charMass ρ : ℂ)*w) : 0 ≤ w := by
  rw [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im] at h
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right h.1 (charMass_pos ρ),
    (mul_eq_zero.mp h.2.symm |>.resolve_left (charMass_pos ρ).ne').symm⟩

theorem immanant_nonneg {A : Matrix ι ι ℂ} (ha : A.PosSemidef) : 0 ≤ immanant ρ A := by
  apply nonneg_of_mass_mul ρ
  rw [immanant_formula]
  exact (orbitGram_psd ha _).dotProduct_mulVec_nonneg _

theorem immanant_mono {A B : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hab : (B-A).PosSemidef) : immanant ρ A ≤ immanant ρ B := by
  apply sub_nonneg.mp
  apply nonneg_of_mass_mul ρ
  rw [mul_sub, immanant_formula, immanant_formula, ← dotProduct_sub, ← Matrix.sub_mulVec]
  exact (orbitGram_mono ha hab _).dotProduct_mulVec_nonneg _

theorem gap_nonneg_of_word_nonneg (A : Matrix ι ι ℂ)
    (h : ∀ σ : Perm ι, 0 ≤ (word A σ).re) (ha : A.PosSemidef) :
    immanant ρ A ≤ A.permanent := by
  have hr : (immanant ρ A).re ≤ A.permanent.re := by
    apply sub_nonneg.mp
    rw [← Complex.sub_re, gap, Complex.re_sum]
    apply sum_nonneg
    intro σ _
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, score_im,
      Complex.one_im, sub_zero, zero_mul]
    exact mul_nonneg (sub_nonneg.mpr (score_re_le_one _ _)) (h σ)
  have hp : conj A.permanent = A.permanent := by
    rw [permanent_eq_sum, map_sum]
    refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
    intro σ
    rw [word, map_prod]
    refine Fintype.prod_equiv σ _ _ ?_
    intro i
    change conj (A (σ i) i) = A (σ⁻¹ (σ i)) (σ i)
    rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
    exact Matrix.ext_iff.mpr ha.isHermitian.eq i (σ i)
  exact Complex.le_def.mpr ⟨hr, (Complex.nonneg_iff.mp (immanant_nonneg ρ ha)).2.symm.trans
    (Complex.conj_eq_iff_im.mp hp).symm⟩

end Irreducible
end OrdinaryLieb
