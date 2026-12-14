module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.Group

/-! A normalized irreducible character is a matrix coefficient of the regular
representation. We derive that fact using an average over conjugates. -/

@[expose] public section
noncomputable section

namespace OrdinaryLieb
open Finset Module Equiv ComplexConjugate

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

/-- Character divided by degree. -/
def score (x : G) : ℂ := ρ.character x / (finrank ℂ V : ℂ)

theorem deg_ne_zero [Nontrivial V] : (finrank ℂ V : ℂ) ≠ 0 := by
  exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'

omit [Fintype G] in
@[simp] theorem score_one [Nontrivial V] : score ρ 1 = 1 := by
  rw [score, Representation.char_one, div_self deg_ne_zero]

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem score_conj (x r : G) : score ρ (r * x * r⁻¹) = score ρ x := by
  rw [score, score, Representation.char_conj]

/-- Averaging the operator over the conjugacy orbit makes it scalar. -/
theorem sum_conjugates [Nontrivial V] [ρ.IsIrreducible] (x : G) :
    ∑ r : G, ρ (r * x * r⁻¹) = ((Fintype.card G : ℂ) * score ρ x) • (1 : End ℂ V) := by
  let T : ρ.IntertwiningMap ρ :=
    { toLinearMap := ∑ r : G, ρ (r * x * r⁻¹)
      isIntertwining' := by
        intro h
        change (∑ r : G, ρ (r * x * r⁻¹)) * ρ h = ρ h * (∑ r : G, ρ (r * x * r⁻¹))
        rw [Finset.sum_mul, Finset.mul_sum]
        symm
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
        intro r
        change _ = ρ (h * r * x * (h * r)⁻¹) * ρ h
        simp only [← map_mul]
        congr 1
        group }
  obtain ⟨u, hu⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective T
  have ht : ∑ r : G, ρ (r * x * r⁻¹) = u • (1 : End ℂ V) := by
    exact congrArg (fun t : ρ.IntertwiningMap ρ => t.toLinearMap) hu.symm
  have tr := congrArg (LinearMap.trace ℂ V) ht
  rw [map_sum, map_smul, LinearMap.trace_one, smul_eq_mul] at tr
  change (∑ r : G, ρ.character (r * x * r⁻¹)) = _ at tr
  simp only [Representation.char_conj, sum_const, card_univ, nsmul_eq_mul] at tr
  rw [ht, score, ← mul_div_assoc, ← ((eq_div_iff deg_ne_zero).mpr tr.symm)]

theorem sum_char_conj_mul [Nontrivial V] [ρ.IsIrreducible] (x g : G) :
    ∑ r : G, ρ.character (g * (r * x * r⁻¹)) =
    (Fintype.card G : ℂ) * score ρ x * ρ.character g := by
  simp only [Representation.character, map_mul ρ g]
  rw [← map_sum, ← Finset.mul_sum, sum_conjugates, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul]

def charMass : ℝ := ∑ g : G, Complex.normSq (ρ.character g)

theorem charMass_pos [Nontrivial V] : 0 < charMass ρ := by
  refine Finset.sum_pos' (fun g _ => Complex.normSq_nonneg _) ⟨1, mem_univ _, ?_⟩
  rw [Complex.normSq_pos, Representation.char_one]
  exact deg_ne_zero

theorem char_correlation [Nontrivial V] [ρ.IsIrreducible] (x : G) :
    ∑ g : G, conj (ρ.character g) * ρ.character (g*x) = (charMass ρ : ℂ) * score ρ x := by
  have aux (r : G) : ∑ g : G, conj (ρ.character g) * ρ.character (g*x) =
      ∑ g : G, conj (ρ.character g) * ρ.character (g*(r*x*r⁻¹)) := by
    refine Fintype.sum_equiv (MulAut.conj r).toEquiv _ _ ?_
    intro g
    change _ = conj (ρ.character (r*g*r⁻¹)) * ρ.character (r*g*r⁻¹*(r*x*r⁻¹))
    rw [show r*g*r⁻¹*(r*x*r⁻¹) = r*(g*x)*r⁻¹ by group, ρ.char_conj, ρ.char_conj]
  apply mul_left_cancel₀ (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  calc
    _ = ∑ _r : G, (∑ g : G, conj (ρ.character g) * ρ.character (g*x)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ r : G, ∑ g : G, conj (ρ.character g) * ρ.character (g*(r*x*r⁻¹)) :=
      sum_congr rfl fun r _ => aux r
    _ = _ := by
      rw [sum_comm, charMass, Complex.ofReal_sum, sum_mul, mul_sum]
      refine sum_congr rfl ?_
      intro g _
      rw [← mul_sum, sum_char_conj_mul, ← Complex.mul_conj]
      ring

variable [Nontrivial V] [ρ.IsIrreducible]

theorem conj_score (x : G) : conj (score ρ x) = score ρ x⁻¹ := by
  apply mul_left_cancel₀ (show (charMass ρ : ℂ) ≠ 0 by exact_mod_cast (charMass_pos ρ).ne')
  conv_lhs => lhs; rw [← Complex.conj_ofReal (charMass ρ)]
  rw [← map_mul, ← char_correlation, ← char_correlation, map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ ?_
  intro g
  change _ = conj (ρ.character (g * x)) * ρ.character (g * x * x⁻¹)
  rw [map_mul, starRingEnd_self_apply, mul_inv_cancel_right, mul_comm]

theorem deficit_eq (x : G) :
    2 * charMass ρ * (1 - (score ρ x).re) =
      ∑ g : G, Complex.normSq (ρ.character (g*x) - ρ.character g) := by
  have re := congrArg Complex.re (char_correlation ρ x)
  rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at re
  have re' : ∑ g : G, (ρ.character (g*x) * conj (ρ.character g)).re =
      charMass ρ * (score ρ x).re := by
    simpa only [mul_comm (conj _)] using re
  have shift : ∑ g : G, Complex.normSq (ρ.character (g*x)) = charMass ρ :=
    Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
  simp only [Complex.normSq_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum, re', shift]
  change _ = charMass ρ + charMass ρ - _
  ring

theorem score_re_le_one (x : G) : (score ρ x).re ≤ 1 := by
  have h : 0 ≤ 2 * charMass ρ * (1 - (score ρ x).re) := by
    rw [deficit_eq]
    exact sum_nonneg fun i _ => Complex.normSq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (mul_pos two_pos (charMass_pos ρ)))

theorem score_re_ge_neg_one (x : G) : -1 ≤ (score ρ x).re := by
  have l (a b : ℂ) : Complex.normSq (a - b) ≤
      2 * Complex.normSq a + 2 * Complex.normSq b := by
    have t := Complex.normSq_nonneg (a+b)
    rw [Complex.normSq_add] at t
    rw [Complex.normSq_sub]; linarith
  have shift : ∑ g : G, Complex.normSq (ρ.character (g*x)) = charMass ρ :=
    Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
  have h := sum_le_sum (s := univ) (fun (g : G) _ => l (ρ.character (g*x)) (ρ.character g))
  rw [← deficit_eq, sum_add_distrib, ← mul_sum, ← mul_sum, shift] at h
  change _ ≤ 2 * charMass ρ + 2 * charMass ρ at h
  apply le_of_mul_le_mul_left _ (charMass_pos ρ)
  linarith

section Permutations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (π : Representation ℂ (Perm ι) V) [π.IsIrreducible]

omit [FiniteDimensional ℂ V] [Nontrivial V] [π.IsIrreducible] in
theorem score_inv (x : Perm ι) : score π x⁻¹ = score π x := by
  obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr x.cycleType_inv)
  exact (score_conj π x⁻¹ u).symm.trans (congrArg (score π) hu)

@[simp] theorem score_im (x : Perm ι) : (score π x).im = 0 :=
  Complex.conj_eq_iff_im.mp ((conj_score π x).trans (score_inv π x))

theorem score_real (x : Perm ι) : ((score π x).re : ℂ) = score π x := by
  apply Complex.ext <;> simp

theorem norm_score_le (x : Perm ι) : ‖score π x‖ ≤ 1 := by
  rw [← score_real π x, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨score_re_ge_neg_one π x, score_re_le_one π x⟩

end Permutations
end OrdinaryLieb
