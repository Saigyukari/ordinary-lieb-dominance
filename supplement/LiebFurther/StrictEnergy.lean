module
public import OrdinaryLieb.WindowDominance
public import OrdinaryLieb.CentralTest
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! A positive off-diagonal energy gives strictness with no change in constants.
Even the first unused Taylor term is enough at the origin. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Energy
open Finset Young Matrix
open scoped Classical ComplexOrder
variable {n a b : ℕ} {E : ℝ} {D : ℕ → ℝ}

theorem slot_strict (hE : 0 < E) (n : ℕ) :
    ∑ a ∈ range (n / 2 + 1), slot E a < Real.exp (rate * E) := by
  refine lt_of_lt_of_le ?_
    (Real.sum_le_exp_of_nonneg (mul_nonneg rate_pos.le hE.le) (n / 2 + 2))
  conv_rhs => rw [sum_range_succ]
  exact lt_add_of_pos_right _ (div_pos (pow_pos (mul_pos rate_pos hE) _) (by positivity))

theorem Coefficients.strict_below (h : Coefficients n b D) (hn : 0 < n)
    (hE : 0 < E) (hc : E ≤ cutoff n) :
    poly D n E < Real.exp (rate * E) := by
  let s := range (n / 2 + 1)
  have hb : b ∈ s := mem_range.mpr (Nat.lt_succ_of_le h.index)
  have hsum := sum_le_sum (s := s.erase b)
    (fun i hi => h.bound_below hn hE.le hc
      (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hi))))
  rw [sum_add_distrib, sum_const, card_erase_of_mem hb, nsmul_eq_mul,
    show s.card = n / 2 + 1 by simp [s], Nat.add_sub_cancel] at hsum
  have hpay : (↑(n / 2) : ℝ) * (slot E b / n) ≤ slot E b / 2 := by
    have hdiv : (↑(n / 2) : ℝ) ≤ (n : ℝ) / 2 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 2))
    refine (mul_le_mul_of_nonneg_right hdiv
      (div_nonneg (slot_nonneg hE.le b) (Nat.cast_nonneg _))).trans ?_
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    exact le_rfl
  apply lt_of_le_of_lt _ (slot_strict hE n)
  unfold poly
  rw [← add_sum_erase s _ hb, ← add_sum_erase s (slot E) hb]
  linarith [mul_le_mul_of_nonneg_right h.reserve (slot_nonneg hE.le b)]

theorem Coefficients.strict_above (h : Coefficients n b D) (hn : 0 < n)
    (hc : cutoff n ≤ E) :
    poly D n E < Real.exp (9 / 40 * E - 91 / 200 * n) := by
  let t := E / cutoff n
  let k := (n : ℝ) / 2 * (t-1)
  have hc0 := cutoff_pos hn
  have ht : 1 ≤ t := (one_le_div hc0).mpr hc
  have he : E = t * cutoff n := (div_mul_cancel₀ _ hc0.ne').symm
  calc
    poly D n E ≤ Real.exp k * poly D n (cutoff n) := by
      rw [he, poly, poly, mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_left_comm (Real.exp k)]
      exact mul_le_mul_of_nonneg_left (scale_bound hc0.le ht hi') (h.nonneg _ hi')
    _ < Real.exp k * Real.exp (rate * cutoff n) :=
      mul_lt_mul_of_pos_left (h.strict_below hn hc0 le_rfl) (Real.exp_pos _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, he]
      dsimp only [k, cutoff, rate]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith

theorem Coefficients.strict (h : Coefficients n b D) (hn : 0 < n) (hE : 0 < E) :
    poly D n E < Real.exp (lower n E) := by
  rcases le_total E (cutoff n) with hc | hc
  · exact (h.strict_below hn hE hc).trans_le (Real.exp_monotone (le_max_left _ _))
  · exact (h.strict_above hn hc).trans_le (Real.exp_monotone (le_max_right _ _))


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem energy_pos (h : ¬ A.IsDiag) : 0 < offEnergy A := by
  unfold Matrix.IsDiag Pairwise at h
  push Not at h
  obtain ⟨i,j,hij,ha⟩ := h
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨i,mem_univ _,?_⟩
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j,mem_erase.mpr ⟨hij.symm,mem_univ _⟩,Complex.normSq_pos.mpr ha⟩

omit [Fintype ι] [DecidableEq ι] in
theorem rescale_diag {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    (rescale d A).IsDiag ↔ A.IsDiag := by
  refine ⟨fun h i j hij => ?_,fun h i j hij => ?_⟩
  · have he := h hij
    change d i * star (d j) * A i j = 0 at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (hd i) (star_ne_zero.mpr (hd j)))
  simp [rescale,h hij]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V] (ρ : Representation ℂ (Equiv.Perm ι) V) [ρ.IsIrreducible]

theorem strict_scaled (ha : A.PosSemidef) (ho : ¬ A.IsDiag) (hn : 0 < Fintype.card ι)
    (h : Scaled A) {b : ℕ} (hc : Coefficients (Fintype.card ι) b (OrdinaryLieb.Energy.D ρ)) :
    (immanant ρ A).re < A.permanent.re := by
  have hm := (Complex.le_def.mp (immanant_mono ρ ha (completeDiag_psd h.diagonal))).1
  exact (hm.trans (immanant_le_poly ρ h.matching)).trans_lt
    ((hc.strict hn (energy_pos ho)).trans_le h.gaussian)

theorem strict_window {h w : ℕ} {Λ : n.Partition}
    (v : Window Λ h w) (r : Envelope.Region h w) {H : Matrix (Fin n) (Fin n) ℂ}
    (ha : H.PosSemidef) (hd : ∀ i, H i i ≠ 0) (ho : ¬ H.IsDiag) :
    Exchange.excess H Λ < 0 := by
  obtain ⟨B,d,hB,rfl⟩ := exists_correlation ha hd
  obtain ⟨e,he,hs⟩ := scaling_exists B hB
  have hd' (i) : d i ≠ 0 := by
    intro hz
    exact hd i (by simp [rescale,vecMulVec,hz])
  have hB' := (rescale_diag he).not.mpr ((rescale_diag hd').not.mp ho)
  have hn : 0 < n := (pow_pos v.pos 2).trans_le v.size.1
  have hh := strict_scaled (S Λ) (rescale_psd e hB.psd) hB' (by simpa) hs
    (diagram_coefficients v r)
  rw [immanant_rescale,permanent_rescale,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh
  have ht := lt_of_mul_lt_mul_left hh (Complex.normSq_nonneg _)
  rw [Exchange.excess,sub_neg,X_char,value_rep,immanant_rescale,permanent_rescale,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact mul_lt_mul_of_pos_left ht
    (Complex.normSq_pos.mpr (prod_ne_zero_iff.mpr (fun i _ => hd' i)))

end OrdinaryLieb.Energy
