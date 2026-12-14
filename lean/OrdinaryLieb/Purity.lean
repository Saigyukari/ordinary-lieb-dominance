module
public import OrdinaryLieb.Dilution

/-! The purity and overlap interpretations on the space of permutation paths. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

def pathState (f : Perm ι → ℂ) : Matrix (Perm ι) (Perm ι) ℂ :=
  Matrix.of fun g h => f (g⁻¹*h) / Fintype.card (Perm ι)

def sector := pathState (score ρ)
def gramState (A : Matrix ι ι ℂ) := pathState (word A)
def atten (v : ℝ) (f : Perm ι → ℂ) (σ : Perm ι) : ℂ := (v:ℂ)^σ.supportFinset.card * f σ

theorem path_diag (f : Perm ι → ℂ) : (pathState f).trace = f 1 := by
  have nz : (Fintype.card (Perm ι) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [trace, diag_apply, pathState, of_apply, inv_mul_cancel, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp

theorem dephase_path (f : Perm ι → ℂ) (v : ℝ) :
    dephase v (pathState f) = pathState (atten v f) := by
  apply Matrix.ext
  intro g h
  simp [dephase, tagKernel, pathState, atten, mul_div_assoc]

theorem dephase_gram (A : Matrix ι ι ℂ) (v : ℝ) :
    dephase v (gramState A) = gramState (dilute v A) := by
  rw [gramState, gramState, dephase_path]
  congr 1
  funext σ
  exact (word_dilute A σ v).symm

theorem path_overlap (f g : Perm ι → ℂ) :
    (Fintype.card (Perm ι) : ℂ) * (pathState f * pathState g).trace =
      ∑ σ, f σ * g σ⁻¹ := by
  let N : ℂ := Fintype.card (Perm ι)
  have hn : N ≠ 0 := by unfold N; exact_mod_cast Fintype.card_ne_zero
  have hh (r : Perm ι) :
      (pathState f * pathState g) r r = (∑ σ, f σ * g σ⁻¹) / N ^ 2 := by
    rw [Matrix.mul_apply, Finset.sum_div]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ ?_
    intro x
    change _ = f (r⁻¹ * (r*x)) / N * (g ((r*x)⁻¹ * r) / N)
    rw [inv_mul_cancel_left, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    ring
  simp only [Matrix.trace, diag_apply, hh, sum_const, card_univ, nsmul_eq_mul]
  change N * (N * _) = _
  field_simp

theorem gram_trace (A : Matrix ι ι ℂ) (h : ∀ i, A i i = 1) : (gramState A).trace = 1 := by
  rw [gramState, path_diag]
  simp [word, h]

theorem psd_div_pos {α : Type*} {M : Matrix α α ℂ} (hM : M.PosSemidef)
    {C : ℝ} (hc : 0 < C) : (Matrix.of (fun i j => M i j / (C:ℂ))).PosSemidef := by
  have h := hM.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le))
  convert h using 1
  apply Matrix.ext
  intro i j
  simp [div_eq_mul_inv, mul_comm]

theorem gram_psd {A : Matrix ι ι ℂ} (ha : A.PosSemidef) : (gramState A).PosSemidef := by
  have h := psd_div_pos (orbitGram_psd ha univ)
    (show (0 : ℝ) < Fintype.card (Perm ι) by exact_mod_cast Fintype.card_pos)
  convert h using 1
  apply Matrix.ext
  intro g h
  obtain ⟨x,rfl⟩ := (Equiv.mulLeft g).surjective h
  change word A (g⁻¹*(g*x)) / _ = orbitGram A univ g (g*x) / _
  rw [inv_mul_cancel_left, orbitGram_word, Complex.ofReal_natCast]

theorem immanant_overlap (A : Matrix ι ι ℂ) :
    (Fintype.card (Perm ι) : ℂ) * (gramState A * sector ρ).trace = immanant ρ A := by
  simp only [gramState, sector, path_overlap, score_inv, immanant, mul_comm (word _ _)]

variable [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]

omit [ρ.IsIrreducible] in
theorem sector_trace : (sector ρ).trace = 1 := by rw [sector, path_diag, score_one]

theorem sector_psd : (sector ρ).PosSemidef := by
  let U : Matrix (Perm ι) (Perm ι) ℂ := Matrix.of fun k g => ρ.character (k*g)
  have he (g h : Perm ι) : (Uᴴ * U) g h = (charMass ρ : ℂ) * score ρ (g⁻¹*h) := by
    rw [Matrix.mul_apply, ← char_correlation]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
    intro k
    change star (ρ.character (k*g)) * ρ.character (k*h) =
      conj (ρ.character (k*g)) * ρ.character (k*g*(g⁻¹*h))
    rw [Complex.star_def, mul_assoc, mul_inv_cancel_left]
  have hn : (0 : ℝ) < Fintype.card (Perm ι) := by exact_mod_cast Fintype.card_pos
  have hm := charMass_pos ρ
  have t := psd_div_pos (posSemidef_conjTranspose_mul_self U) (mul_pos hm hn)
  convert t using 1
  apply Matrix.ext
  intro g h
  simp only [sector, pathState, of_apply, he, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [mul_div_mul_left _ _ (show (charMass ρ : ℂ) ≠ 0 by exact_mod_cast hm.ne')]

/-- At half the dephasing time, purity is the normalized return kernel
divided by the number of permutation paths. -/
theorem purity_identity (v : ℝ) :
    (Fintype.card (Perm ι) : ℂ) * (dephase v (sector ρ) * dephase v (sector ρ)).trace =
      (returns ρ (v^2) : ℂ) := by
  rw [sector, dephase_path, path_overlap, returns, Complex.ofReal_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [atten, Perm.supportFinset_inv, ← conj_score, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  ring

theorem purity_sqrt {u : ℝ} (hu : 0 ≤ u) :
    (Fintype.card (Perm ι) : ℂ) *
      (dephase (Real.sqrt u) (sector ρ) * dephase (Real.sqrt u) (sector ρ)).trace =
      (returns ρ u : ℂ) := by rw [purity_identity, Real.sq_sqrt hu]

end OrdinaryLieb
