module
public import OrdinaryLieb.AllReps
public import OrdinaryLieb.Small

/-! At a smallest counterexample one can subtract a *single* diagonal
entry until the Gram matrix becomes singular. This gives an all-orders
equivalence with the singular case. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Module Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}

/-- Remove an orthogonal component at any chosen label. -/
theorem subtract_one_diagonal (ha : A.PosDef) (i : ι) :
    ∃ (B : Matrix ι ι ℂ) (t : ℂ), B.PosSemidef ∧ B.det = 0 ∧
      0 ≤ t ∧ A = B + Matrix.single i i t := by
  let t := (A⁻¹ i i)⁻¹
  let S := Matrix.single i i t
  let B := A - S
  have hi := ha.inv.diag_pos (i := i)
  have hr := Complex.nonneg_iff.mp hi.le
  have ht : 0 ≤ t := by
    have he : ((A⁻¹ i i).re : ℂ) = A⁻¹ i i := Complex.ext rfl hr.2
    unfold t
    conv_rhs => rw [← he, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hr.1)
  have hs : Sᴴ = S := by
    rw [show S = Matrix.single i i t from rfl, Matrix.conjTranspose_single,
      Complex.star_def, Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp ht).2.symm]
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
  have hss : S * A⁻¹ * S = S := by
    unfold S t
    rw [Matrix.single_mul_mul_single, inv_mul_cancel₀ hi.ne', one_mul]
  have hzero : S * A⁻¹ * B = 0 := by
    rw [show B = A - S from rfl, mul_sub, hss, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A hu, mul_one, sub_self]
  have hb : B.PosSemidef := by
    let L := 1 - A⁻¹ * S
    have he : Lᴴ * A * L = B := by
      rw [Matrix.mul_assoc, show A * L = B by
        rw [show L = 1 - A⁻¹ * S from rfl, mul_sub, mul_one,
          Matrix.mul_nonsing_inv_cancel_left _ _ hu]]
      rw [show L = 1 - A⁻¹ * S from rfl, conjTranspose_sub, conjTranspose_one,
        conjTranspose_mul, hs, ha.inv.isHermitian.eq, sub_mul, one_mul, hzero, sub_zero]
    exact he ▸ ha.posSemidef.conjTranspose_mul_mul_same L
  have he : B.det = 0 := by
    by_contra hne
    have e := congrArg (fun M : Matrix ι ι ℂ => M * B⁻¹) hzero
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hne),
      mul_one, zero_mul] at e
    have h := Matrix.ext_iff.mpr e i i
    change (Matrix.single i i t * A⁻¹) i i = 0 at h
    rw [Matrix.single_mul_apply_same, show t = (A⁻¹ i i)⁻¹ from rfl, inv_mul_cancel₀ hi.ne'] at h
    exact one_ne_zero h
  exact ⟨B,t,hb,he,ht,by simp [B,S]⟩

def deleteRep (i : ι) : Representation ℂ (Perm (Others i)) V :=
  MonoidHom.comp ρ Perm.ofSubtype

theorem card_others (i : ι) : Fintype.card (Others i) = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq]

theorem word_diagonal_update (A : Matrix ι ι ℂ) (i : ι) (t : ℂ)
    (σ : Perm (Others i)) (j : ι) :
    word (A + Matrix.single i i t) (insertPerm i (σ,j)) = word A (insertPerm i (σ,j)) +
      if j = i then t * word (deleting A i) σ else 0 := by
  by_cases hj : j = i
  · subst j
    have hd : deleting (A + Matrix.single i i t) i = deleting A i := by
      apply Matrix.ext
      intro k l
      simp [deleting, Ne.symm k.property]
    rw [ite_eq_left (rfl : i = i), word_insert_self, word_insert_self, hd, Matrix.add_apply,
      Matrix.single_apply, ite_eq_left ⟨rfl,rfl⟩, add_mul]
  rw [ite_eq_right hj, add_zero]
  apply prod_congr rfl
  intro k _
  rw [Matrix.add_apply, Matrix.single_apply, ite_eq_right, add_zero]
  rintro ⟨h,rfl⟩
  have he : (insertPerm i (σ,j))⁻¹ i = j := insertPerm_inv i (σ,j)
  have h' : (insertPerm i (σ,j))⁻¹ i = i :=
    (insertPerm i (σ,j)).eq_symm_apply.mpr h.symm |>.symm
  exact hj (he.symm.trans h')

theorem weighted_update (f : Perm ι → ℂ) (A : Matrix ι ι ℂ) (i : ι) (t : ℂ) :
    (∑ g, f g * word (A + Matrix.single i i t) g) = (∑ g, f g * word A g) +
      t * ∑ σ : Perm (Others i), f (Perm.ofSubtype σ) * word (deleting A i) σ := by
  rw [sum_insertPerm i, sum_insertPerm i (fun g => f g * word A g), mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  simp only [word_diagonal_update, mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [sum_ite_eq' _ i, ite_eq_left (mem_univ i)]
  have he : insertPerm i (σ,i) = Perm.ofSubtype σ := by
    rw [insertPerm, swap_self]
    exact mul_one _
  rw [he]
  ring

theorem permanent_update (A : Matrix ι ι ℂ) (i : ι) (t : ℂ) :
    (A + Matrix.single i i t).permanent = A.permanent + t * (deleting A i).permanent := by
  simpa only [one_mul, permanent_eq_sum] using weighted_update (fun _ => 1) A i t

theorem immanant_update (A : Matrix ι ι ℂ) (i : ι) (t : ℂ) :
    immanant ρ (A + Matrix.single i i t) =
    immanant ρ A + t * immanant (deleteRep ρ i) (deleting A i) :=
  weighted_update (score ρ) A i t

theorem det_rescale (d : ι → ℂ) (A : Matrix ι ι ℂ) :
    (rescale d A).det = (Complex.normSq (∏ i, d i) : ℂ) * A.det := by
  have e : rescale d A = diagonal d * A * diagonal (star d) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change d i * star (d j) * A i j = d i * A i j * star (d j)
    ring
  rw [e, det_mul, det_mul, det_diagonal, det_diagonal]
  simp only [Pi.star_apply, Complex.star_def, ← map_prod, ← Complex.mul_conj]
  ring

theorem singular_of_correlation
    (h : ∀ B : Matrix ι ι ℂ, Correlation B → B.det = 0 → immanant ρ B ≤ B.permanent)
    (ha : A.PosSemidef) (hz : A.det = 0) : immanant ρ A ≤ A.permanent := by
  by_cases hd : ∀ i, A i i ≠ 0
  · obtain ⟨B,d,hb,rfl⟩ := exists_correlation ha hd
    rw [immanant_rescale, permanent_rescale]
    rw [det_rescale] at hz
    rcases mul_eq_zero.mp hz with he | he
    · rw [he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h B hb he) (Complex.zero_le_real.mpr (Complex.normSq_nonneg _))
  push Not at hd
  obtain ⟨j,hj⟩ := hd
  exact (equal_zero_diag ρ ha hj).le

/-- At one order the induction hypothesis is needed only when putting
back a diagonal term. The representation on the minor can be reducible. -/
theorem dominance_of_singular [FiniteDimensional ℂ V] [Nontrivial V] [Nonempty ι]
    (hprev : OrdinaryDominance (Fintype.card ι - 1))
    (hs : ∀ B : Matrix ι ι ℂ, Correlation B → B.det = 0 → immanant ρ B ≤ B.permanent) :
    Dominates ρ := by
  intro A ha
  by_cases hz : A.det = 0
  · exact singular_of_correlation ρ hs ha hz
  let i := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨B,t,hb,hzB,ht,rfl⟩ := subtract_one_diagonal (ha.posDef_iff_det_ne_zero.mpr hz) i
  have hdel : Dominates (deleteRep ρ i) := of_cardinality _ (by rwa [card_others])
  rw [immanant_update, permanent_update]
  exact add_le_add (singular_of_correlation ρ hs hb hzB)
    (mul_le_mul_of_nonneg_left (hdel _ (deleting_psd hb i)) ht)

def SingularDominance (n : ℕ) : Prop :=
  ∀ (d : ℕ) [NeZero d] (π : Representation ℂ (Perm (Fin n)) (Fin d → ℂ)),
    π.IsIrreducible → ∀ A : Matrix (Fin n) (Fin n) ℂ, Correlation A →
      A.det = 0 → immanant π A ≤ A.permanent

/-- Equivalence for the actual all-orders target, with the base case proved. -/
theorem all_iff_singular : (∀ n, OrdinaryDominance n) ↔ ∀ n, SingularDominance n := by
  refine ⟨fun h n d hd π hπ A ha _ => h n d π hπ A ha.psd, fun h n => ?_⟩
  induction n with
  | zero => exact ordinary_le_three (by decide)
  | succ n ih =>
    intro d hd π hπ
    exact dominance_of_singular π (by rw [Fintype.card_fin, Nat.add_sub_cancel]; exact ih)
      (h (n+1) d π hπ)

end OrdinaryLieb
