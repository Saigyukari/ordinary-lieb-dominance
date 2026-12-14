module
public import OrdinaryLieb.Reduction

/-! The first permanent cofactor form is positive. It yields a one-slot
Fischer inequality and the product-diagonal bound, including singular matrices.
All matrices are complex and no rank assumption is imposed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A K : Matrix ι ι ℂ}

def markWord (A K : Matrix ι ι ℂ) (σ : Perm ι) (i : ι) : ℂ :=
  K (σ i) i * ∏ j ∈ univ.erase i, A (σ j) j

def marked (A K : Matrix ι ι ℂ) : ℂ :=
  ∑ σ : Perm ι, ∑ i, markWord A K σ i

def markedOrbit (A K : Matrix ι ι ℂ) (i : ι) : Matrix (Perm ι) (Perm ι) ℂ :=
  let e : Perm ι → ι := fun g => g⁻¹ i
  K.submatrix e e ⊙ orbitGram A (univ.erase i)

theorem markedOrbit_psd (ha : A.PosSemidef) (hk : K.PosSemidef) (i : ι) :
    (markedOrbit A K i).PosSemidef :=
  (hk.submatrix _).hadamard (orbitGram_psd ha _)

theorem markedOrbit_word (A K : Matrix ι ι ℂ) (g σ : Perm ι) (i : ι) :
    markedOrbit A K ((g*σ) i) g (g*σ) = markWord A K σ i := by
  simp only [markedOrbit, orbitGram, hadamard_apply, submatrix_apply, Matrix.of_apply, markWord]
  congr 1
  · simp
  symm
  refine Finset.prod_equiv (g*σ) ?_ ?_
  · intro j
    simp
  · intro j _
    simp

omit [DecidableEq ι] in
theorem psd_total_nonneg {M : Matrix ι ι ℂ} (h : M.PosSemidef) :
    0 ≤ ∑ i, ∑ j, M i j := by
  simpa only [dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one]
    using h.dotProduct_mulVec_nonneg (fun _ => (1 : ℂ))

theorem marked_nonneg (ha : A.PosSemidef) (hk : K.PosSemidef) : 0 ≤ marked A K := by
  have he (g : Perm ι) :
      ∑ h : Perm ι, ∑ j, markedOrbit A K j g h = marked A K := by
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro σ
    refine Fintype.sum_equiv (g*σ) _ _ ?_
    intro i
    exact (markedOrbit_word _ _ _ _ _).symm
  have hh : 0 ≤ ∑ g : Perm ι, ∑ h : Perm ι, ∑ j, markedOrbit A K j g h := by
    rw [sum_comm_cycle]
    exact sum_nonneg fun j _ => psd_total_nonneg (markedOrbit_psd ha hk j)
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hh
  have hn : (0 : ℝ) < Fintype.card (Perm ι) := by exact_mod_cast Fintype.card_pos
  rw [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im] at hh
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hh
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hh.1 hn,
    (mul_eq_zero.mp hh.2.symm |>.resolve_left hn.ne').symm⟩

abbrev Others (i : ι) := {j : ι // j ≠ i}

def deleting (A : Matrix ι ι ℂ) (i : ι) : Matrix (Others i) (Others i) ℂ :=
  A.submatrix Subtype.val Subtype.val

def incident (A : Matrix ι ι ℂ) (i : ι) : Matrix (Others i) (Others i) ℂ :=
  Matrix.of fun j k => A j i * A i k

omit [Fintype ι] [DecidableEq ι] in
theorem deleting_psd (ha : A.PosSemidef) (i : ι) : (deleting A i).PosSemidef :=
  ha.submatrix _

omit [Fintype ι] [DecidableEq ι] in
theorem incident_psd (ha : A.IsHermitian) (i : ι) : (incident A i).PosSemidef := by
  let v : Others i → ℂ := fun j => A j i
  have he : incident A i = vecMulVec v (star v) := by
    apply Matrix.ext
    intro j k
    change _ = A j i * star (A k i)
    rw [ha.apply]
    rfl
  rw [he]
  exact posSemidef_vecMulVec_self_star _

def insertPerm (i : ι) (p : Perm (Others i) × ι) : Perm ι :=
  Perm.ofSubtype p.1 * swap i p.2

omit [Fintype ι] in
theorem insertPerm_inv (i : ι) (p : Perm (Others i) × ι) : (insertPerm i p)⁻¹ i = p.2 := by
  rw [insertPerm, _root_.mul_inv_rev, swap_inv, ← map_inv, Perm.mul_apply,
    Perm.ofSubtype_apply_of_not_mem (p.1⁻¹) (show ¬i ≠ i from not_not.mpr rfl), swap_apply_left]

theorem insertPerm_bijective (i : ι) : Function.Bijective (insertPerm i) := by
  constructor
  · rintro ⟨σ,k⟩ ⟨τ,l⟩ h
    have e : k = l := by
      simpa only [insertPerm_inv] using congrArg (fun g : Perm ι => g⁻¹ i) h
    subst l
    exact Prod.ext (Perm.ofSubtype_injective (mul_right_cancel h)) rfl
  · intro g
    let k := g⁻¹ i
    have he : (g * swap i k) i = i := by simp [k]
    have hf : g * swap i k ∈ (Perm.ofSubtype : Perm (Others i) →* Perm ι).range := by
      apply Perm.mem_range_ofSubtype_iff.mpr
      intro j hj
      change j ≠ i
      rintro rfl
      exact Perm.mem_supportFinset_iff.mp hj he
    obtain ⟨σ,hσ⟩ := hf
    exact ⟨(σ,k),by simp only [insertPerm,hσ,mul_assoc,swap_mul_self,mul_one]⟩

theorem sum_insertPerm {R : Type*} [AddCommMonoid R] (i : ι) (f : Perm ι → R) :
    ∑ g, f g = ∑ σ : Perm (Others i), ∑ j : ι, f (insertPerm i (σ,j)) := by
  rw [← Fintype.sum_prod_type (fun p => f (insertPerm i p))]
  exact (Fintype.sum_bijective (insertPerm i) (insertPerm_bijective i) _ _ (fun _ => rfl)).symm

omit [Fintype ι] in
theorem fix_deleted (i : ι) (σ : Perm (Others i)) : Perm.ofSubtype σ i = i :=
  Perm.ofSubtype_apply_of_not_mem σ (not_not.mpr rfl)

theorem prod_others {M : Type*} [CommMonoid M] (i : ι) (f : ι → M) :
    ∏ k ∈ univ.erase i, f k = ∏ k : Others i, f k.val :=
  Finset.prod_subtype _ (fun k => by simp) _

theorem word_insert_self (A : Matrix ι ι ℂ) (i : ι) (σ : Perm (Others i)) :
    word A (insertPerm i (σ,i)) = A i i * word (deleting A i) σ := by
  rw [word, ← mul_prod_erase _ _ (mem_univ i), prod_others, insertPerm]
  simp only [swap_self, Perm.mul_apply, Equiv.refl_apply, fix_deleted]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [Perm.ofSubtype_apply_of_mem σ k.property]
  rfl

theorem word_insert_other (A : Matrix ι ι ℂ) (i : ι) (σ : Perm (Others i)) (j : Others i) :
    word A (insertPerm i (σ,j.val)) = markWord (deleting A i) (incident A i) σ j := by
  rw [word, ← mul_prod_erase _ _ (mem_univ i), prod_others,
    ← mul_prod_erase _ _ (mem_univ j), insertPerm]
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, fix_deleted]
  rw [Perm.ofSubtype_apply_of_mem σ j.property, ← mul_assoc]
  unfold markWord
  congr 1
  apply prod_congr rfl
  intro k hk
  have hkj : k.val ≠ j.val := fun he => (mem_erase.mp hk).1 (Subtype.ext he)
  rw [swap_apply_of_ne_of_ne k.property hkj, Perm.ofSubtype_apply_of_mem σ k.property]
  rfl

/-- The contribution of permutations moving i is a positive cofactor form. -/
theorem permanent_mark (A : Matrix ι ι ℂ) (i : ι) :
    A.permanent = A i i * (deleting A i).permanent + marked (deleting A i) (incident A i) := by
  rw [permanent_eq_sum, sum_insertPerm i, permanent_eq_sum, marked, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  rw [← add_sum_erase _ _ (mem_univ i),word_insert_self,
    sum_subtype (p := fun j => j ≠ i) _ (fun j => by simp)]
  congr 1
  apply sum_congr rfl
  intro j _
  exact word_insert_other A i σ j

theorem delete_le_permanent (ha : A.PosSemidef) (i : ι) :
    A i i * (deleting A i).permanent ≤ A.permanent := by
  rw [permanent_mark A i]
  exact le_add_of_nonneg_right (marked_nonneg (deleting_psd ha i)
    (incident_psd ha.isHermitian i))

theorem prod_diag_le_permanent (ha : A.PosSemidef) : ∏ i, A i i ≤ A.permanent := by
  induction hn : Fintype.card ι using Nat.strongRecOn generalizing ι with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl h => simp [Matrix.permanent_isEmpty]
    | inr h =>
      let i := Classical.choice h
      have hlt : Fintype.card (Others i) < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      apply le_trans _ (delete_le_permanent ha i)
      rw [← mul_prod_erase _ _ (mem_univ i), prod_others]
      exact mul_le_mul_of_nonneg_left (ih _ hlt (deleting_psd ha i) rfl) ha.diag_nonneg

theorem Correlation.one_le_permanent (ha : Correlation A) : 1 ≤ A.permanent := by
  simpa only [ha.unit, prod_const_one] using prod_diag_le_permanent ha.psd

theorem fixed_sum (A : Matrix ι ι ℂ) (i : ι) :
    (∑ g : Perm ι, if g i = i then word A g else 0) =
      A i i * (deleting A i).permanent := by
  rw [sum_insertPerm i, permanent_eq_sum, mul_sum]
  apply sum_congr rfl
  intro σ _
  have e (j : ι) : insertPerm i (σ,j) i = i ↔ i = j := by
    have he : (insertPerm i (σ,j))⁻¹ i = j := insertPerm_inv i (σ,j)
    calc
      _ ↔ i = (insertPerm i (σ,j))⁻¹ i := (insertPerm i (σ,j)).eq_symm_apply.symm
      _ ↔ _ := by rw [he]
  rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left ((e i).mpr rfl), word_insert_self]
  exact fun j _ hj => ite_eq_right (fun h => hj ((e j).mp h).symm)

theorem support_weight_nonneg (ha : A.PosSemidef) :
    0 ≤ ∑ g : Perm ι, (g.supportFinset.card : ℂ) * word A g := by
  have e (g : Perm ι) : (g.supportFinset.card : ℂ) * word A g =
      ∑ i, (word A g - if g i = i then word A g else 0) := by
    rw [← nsmul_eq_mul, ← sum_const, Perm.supportFinset, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : g i = i <;> simp [h]
  simp_rw [e]
  rw [sum_comm]
  apply sum_nonneg
  intro i _
  rw [sum_sub_distrib, fixed_sum, ← permanent_eq_sum]
  exact sub_nonneg.mpr (delete_le_permanent ha i)

/-- This includes the normalized standard representation, for which
the deficit is the support size divided by n−1. -/
theorem dominance_linear_deficit {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm ι) V) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ g, 1 - score ρ g = (r : ℂ) * g.supportFinset.card) : Dominates ρ := by
  intro A ha
  apply sub_nonneg.mp
  rw [gap]
  simp_rw [h, mul_assoc, ← mul_sum]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) (support_weight_nonneg ha)

end OrdinaryLieb
