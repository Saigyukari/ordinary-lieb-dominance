module
public import OrdinaryLieb.Purity
public import OrdinaryLieb.Correlation

/-! Negative three-cycle terms are controlled by swaps. The relative
coefficient follows by testing the sector state in the alternating direction. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

/-- Projection on the alternating sector is nonnegative. -/
theorem sign_test {f : Perm ι → ℂ} (hp : (pathState f).PosSemidef) :
    0 ≤ ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * f σ := by
  let v : Perm ι → ℂ := fun g => ((Perm.sign g : ℤ) : ℂ)
  let N : ℂ := Fintype.card (Perm ι)
  have hn : N ≠ 0 := by unfold N; exact_mod_cast Fintype.card_ne_zero
  have hrow (g : Perm ι) :
      star (v g) * (pathState f *ᵥ v) g = (∑ x, v x * f x) / N := by
    simp only [mulVec, dotProduct, mul_sum, sum_div]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro x
    change v x * f x / N = star (v g) * ((f (g⁻¹ * (g*x)) / N) * v (g*x))
    have hv : v g * v g = 1 := by
      dsimp [v]
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have hv' : star (v g) = v g := by simp [v]
    have hm : v (g*x) = v g * v x := by simp [v]
    rw [inv_mul_cancel_left, hv', hm]
    calc
      _ = (v g * v g) * (v x * f x / N) := by rw [hv, one_mul]
      _ = _ := by ring
  have h := hp.dotProduct_mulVec_nonneg v
  rw [dotProduct] at h
  simp only [Pi.star_apply, hrow, sum_const, card_univ, nsmul_eq_mul] at h
  change 0 ≤ N * ((∑ x, v x * f x) / N) at h
  rw [mul_div_cancel₀ _ hn] at h
  exact h

omit [Fintype ι] in
theorem score_swap {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    score ρ (swap i j) = score ρ (swap k l) := by
  obtain ⟨r,e⟩ := isConj_iff.mp (Perm.isConj_swap hij hkl)
  exact (score_conj ρ _ r).symm.trans (congrArg (score ρ) e)

variable [FiniteDimensional ℂ V] [Nontrivial V] [ρ.IsIrreducible]

omit [DecidableEq ι] in
theorem word_one {A : Matrix ι ι ℂ} (h : Correlation A) : word A 1 = 1 := by
  simp [word, h.unit]

theorem word_swap {A : Matrix ι ι ℂ} (h : Correlation A) (i j : ι) (hij : i ≠ j) :
    word A (swap i j) = (Complex.normSq (A i j) : ℂ) := by
  have ei : i ∈ (univ : Finset ι) := mem_univ _
  have ej : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [word, ← mul_prod_erase _ _ ei, ← mul_prod_erase _ _ ej, swap_apply_left,
    swap_apply_right, ← ha, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  suffices (∏ k ∈ (univ.erase i).erase j, A ((swap i j) k) k) = 1 by rw [this, mul_one]
  apply prod_eq_one
  intro k hk
  rw [swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1,
    h.unit]
  where ha : conj (A i j) = A j i := h.psd.isHermitian.apply _ _

theorem dominance_le_two (hcard : Fintype.card ι ≤ 2) : Dominates ρ := by
  apply (dominates_iff_correlation ρ).mpr
  intro A ha
  apply gap_nonneg_of_word_nonneg ρ A _ ha.psd
  intro σ
  have hle := (card_le_univ σ.supportFinset).trans hcard
  by_cases h : σ.supportFinset.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Perm.card_supportFinset_eq_two.mp h
    rw [word_swap ha i j hij, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hne := σ.card_supportFinset_ne_one
  have : σ = 1 := Perm.supportFinset_eq_empty_iff.mp (card_eq_zero.mp (by omega))
  simp [this, word_one ha]

omit [DecidableEq ι] in
theorem word_inverse {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (σ : Perm ι) :
    word A σ⁻¹ = conj (word A σ) := by
  unfold word
  rw [map_prod]
  symm
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
  exact ha.apply i (σ i)

section Three
local notation "S" => Perm (Fin 3)
local notation "x" => (swap (0 : Fin 3) 1 : S)
local notation "y" => (swap (1 : Fin 3) 2 : S)
local notation "z" => (swap (0 : Fin 3) 2 : S)

private theorem sum_three {R : Type*} [AddCommMonoid R] (f : S → R) :
    ∑ σ, f σ = f 1 + (f x + (f y + (f z + (f (x*y) + f (y*x))))) := by
  have he : ({1,x,y,z,x*y,y*x} : Finset S) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]

variable (π : Representation ℂ S V) [π.IsIrreducible]

omit [FiniteDimensional ℂ V] [Nontrivial V] [π.IsIrreducible] in
private theorem score_sym :
    score π y = score π x ∧ score π z = score π x ∧ score π (y*x) = score π (x*y) := by
  refine ⟨score_swap π (by decide) (by decide), score_swap π (by decide) (by decide), ?_⟩
  simpa only [_root_.mul_inv_rev, swap_inv] using (score_inv π (x*y))

theorem three_cycle_deficit :
    2 * (1 - (score π (x*y)).re) ≤ 3 * (1 - (score π x).re) := by
  have hs := (Complex.nonneg_iff.mp (sign_test (sector_psd π))).1
  obtain ⟨h1,h2,h3⟩ := score_sym π
  rw [sum_three] at hs
  simp only [h1,h2,h3, score_one, Perm.sign_mul, Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide),
    Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide),
    Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide), map_one, Units.val_one, Units.val_neg,
    mul_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul,
    Complex.add_re, Complex.neg_re, Complex.one_re] at hs
  linarith

private theorem tri_bound {a b c : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    3 * (a * b * c) ≤ a^2 + b^2 + c^2 := by
  have e1 := mul_le_mul_of_nonneg_left ha (mul_nonneg h2 h3)
  have e2 := mul_le_mul_of_nonneg_left hb (mul_nonneg h1 h3)
  have e3 := mul_le_mul_of_nonneg_left hc (mul_nonneg h1 h2)
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

private theorem tri_gram {A : Matrix (Fin 3) (Fin 3) ℂ} (ha : Correlation A) :
    3 * ‖word A (x*y)‖ ≤
    Complex.normSq (A 0 1) + Complex.normSq (A 1 2) + Complex.normSq (A 0 2) := by
  have hx : word A (x*y) = A 1 0 * A 2 1 * A 0 2 := by
    rw [word, Fin.prod_univ_three]
    rfl
  have h1 : A 1 0 = conj (A 0 1) := (ha.psd.isHermitian.apply _ _).symm
  have h2 : A 2 1 = conj (A 1 2) := (ha.psd.isHermitian.apply _ _).symm
  rw [hx,h1,h2]
  simp only [norm_mul, RCLike.norm_conj, Complex.normSq_eq_norm_sq]
  exact tri_bound (ha.entry_le_one 0 1) (ha.entry_le_one 1 2) (ha.entry_le_one 0 2)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

theorem dominance_three : Dominates π := by
  apply (dominates_iff_correlation π).mpr
  intro A ha
  have hw : word A (y*x) = conj (word A (x*y)) := by
    simpa only [_root_.mul_inv_rev, swap_inv] using word_inverse ha.psd.isHermitian (x*y)
  obtain ⟨h1,h2,h3⟩ := score_sym π
  let u := (score π x).re
  let v := (score π (x*y)).re
  let t := word A (x*y)
  let w := Complex.normSq (A 0 1) + Complex.normSq (A 1 2) + Complex.normSq (A 0 2)
  have eq : A.permanent - immanant π A =
      (((1-u) * w + 2 * (1-v) * t.re : ℝ) : ℂ) := by
    rw [gap, sum_three, h1, h2, h3, hw, score_one,
      word_swap ha 0 1 (by decide), word_swap ha 1 2 (by decide), word_swap ha 0 2 (by decide)]
    have ht := Complex.add_conj t
    dsimp only [u,v,w]
    push_cast
    rw [score_real, score_real]
    change _ = _ + _ * (t.re : ℂ)
    unfold t at *
    push_cast at ht
    linear_combination (1 - score π (x*y)) * ht
  have hu : 0 ≤ 1-u := sub_nonneg.mpr (score_re_le_one _ _)
  have hv : 0 ≤ 1-v := sub_nonneg.mpr (score_re_le_one _ _)
  have et : -‖t‖ ≤ t.re := (abs_le.mp (Complex.abs_re_le_norm t)).1
  have e : 2 * (1-v) * ‖t‖ ≤ (1-u) * w := calc
    _ ≤ 3 * (1-u) * ‖t‖ := mul_le_mul_of_nonneg_right (three_cycle_deficit π) (norm_nonneg _)
    _ = (1-u) * (3 * ‖t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tri_gram ha) hu
  apply sub_nonneg.mp
  rw [eq, Complex.zero_le_real]
  linarith [mul_le_mul_of_nonneg_left et (mul_nonneg two_pos.le hv)]

end Three

theorem ordinary_le_three {n : ℕ} (hn : n ≤ 3) : OrdinaryDominance n := by
  intro d hd π hπ
  rcases eq_or_lt_of_le hn with rfl | h
  · exact dominance_three π
  · exact dominance_le_two π (by rw [Fintype.card_fin]; omega)

end OrdinaryLieb
