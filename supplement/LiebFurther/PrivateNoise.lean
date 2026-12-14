module
public import LiebFurther.AllEquality

/-! Independent private coordinates give nonnegative coefficients for
the entire diagonal perturbation polynomial of the dominance gap. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Noise
open Equiv Matrix Finset ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}

/-- The principal block on s, with the remaining labels orthogonal and of unit length. -/
def keep (A : Matrix ι ι ℂ) (s : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ s then A i j else if i = j then 1 else 0

omit [Fintype ι] in
theorem keep_psd (ha : A.PosSemidef) (s : Finset ι) : (keep A s).PosSemidef := by
  have e : keep A s = rescale (fun i => if i ∈ s then 1 else 0) A +
      diagonal (fun i => if i ∈ s then 0 else (1:ℂ)) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ s <;> simp [hi,keep,rescale,vecMulVec]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [keep,rescale,vecMulVec,hi,hj,h]
  rw [e]
  apply (rescale_psd _ ha).add
  exact posSemidef_diagonal_iff.mpr fun i => by split <;> simp

omit [Fintype ι] in
theorem keep_corr (ha : Correlation A) (s : Finset ι) : Correlation (keep A s) :=
  ⟨keep_psd ha.psd s,fun i => by simp [keep,ha.unit]⟩

@[simp] theorem keep_all (A : Matrix ι ι ℂ) : keep A univ = A := by
  ext i j
  simp [keep]

omit [Fintype ι] in
@[simp] theorem keep_keep (A : Matrix ι ι ℂ) (s t : Finset ι) :
    keep (keep A s) t = keep A (s ∩ t) := by
  ext i j
  simp only [keep,of_apply,mem_inter]
  split_ifs <;> grind

omit [Fintype ι] in
theorem keep_dilute (A : Matrix ι ι ℂ) (s : Finset ι) (u : ℝ) :
    keep (dilute u A) s = dilute u (keep A s) := by
  ext i j
  by_cases h : i = j <;> simp [keep,dilute,h]

theorem word_keep (A : Matrix ι ι ℂ) (s : Finset ι) (g : Perm ι) :
    word (keep A s) g =
    if g.supportFinset ⊆ s then ∏ i ∈ s, A (g i) i else 0 := by
  by_cases hs : g.supportFinset ⊆ s
  · rw [ite_eq_left hs,word,← prod_ite_mem_eq s]
    apply prod_congr rfl
    intro i _
    by_cases h : g i = i
    · simp [h,keep]
    have hm := Perm.mem_supportFinset_iff.mpr h
    simp [keep,hs hm,hs (Perm.apply_mem_supportFinset.mpr hm)]
  rw [ite_eq_right hs]
  obtain ⟨i,hi,hni⟩ := not_subset.mp hs
  exact prod_eq_zero (mem_univ i) (by simp [keep,hni,Perm.mem_supportFinset_iff.mp hi])

theorem word_keep_corr (ha : Correlation A) (s : Finset ι) (g : Perm ι) :
    word (keep A s) g = if g.supportFinset ⊆ s then word A g else 0 := by
  rw [word_keep]
  split
  next hs =>
    exact prod_subset (subset_univ s) fun i _ hi => by
      rw [show g i = i from not_ne_iff.mp (fun h => hi (hs (Perm.mem_supportFinset_iff.mpr h))),
        ha.unit]
  rfl

theorem word_noise (A : Matrix ι ι ℂ) (u : ℂ) (d : ι → ℂ) (g : Perm ι) :
    word (u • A + diagonal d) g =
    ∑ s ∈ (univ : Finset ι).powerset, (u^s.card * ∏ i ∈ univ \ s, d i) * word (keep A s) g := by
  simp only [word, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [prod_add]
  apply sum_congr rfl
  intro s _
  have h : (∀ i ∈ univ \ s, g i = i) ↔ g.supportFinset ⊆ s := by
    constructor
    · intro he i hi
      by_contra hni
      exact Perm.mem_supportFinset_iff.mp hi (he i (mem_sdiff.mpr ⟨mem_univ _,hni⟩))
    intro hs i hi
    by_contra hgi
    exact (mem_sdiff.mp hi).2 (hs (Perm.mem_supportFinset_iff.mpr hgi))
  change _ = _ * word (keep A s) g
  rw [word_keep,prod_mul_distrib,prod_const]
  have hd (i : ι) : diagonal d (g i) i = if g i = i then d i else 0 := by
    by_cases hi : g i = i <;> simp [hi]
  simp_rw [hd]
  rw [prod_ite_zero]
  by_cases hh : g.supportFinset ⊆ s
  · rw [ite_eq_left (h.mpr hh),ite_eq_left hh]
    ring
  rw [ite_eq_right (mt h.mp hh),ite_eq_right hh,mul_zero,mul_zero]

def deficit (A : Matrix ι ι ℂ) := A.permanent - immanant ρ A

theorem deficit_noise (A : Matrix ι ι ℂ) (u : ℂ) (d : ι → ℂ) :
    deficit ρ (u • A + diagonal d) =
    ∑ s ∈ (univ : Finset ι).powerset, (u^s.card * ∏ i ∈ univ \ s, d i) * deficit ρ (keep A s) := by
  simp only [deficit,gap,word_noise,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun g _ => mul_left_comm ..

theorem deficit_dilute (ha : Correlation A) (u : ℝ) :
    deficit ρ (dilute u A) =
    ∑ s ∈ (univ : Finset ι).powerset, maskWeight (u:ℂ) s * deficit ρ (keep A s) := by
  have he : dilute u A = (u:ℂ) • A + diagonal (fun _ => 1-(u:ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij,dilute,ha.unit]
  rw [he,deficit_noise]
  simp only [maskWeight,prod_const]

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem deficit_nonneg (ha : A.PosSemidef) : 0 ≤ deficit ρ A :=
  sub_nonneg.mpr (permanental_dominance ρ ha)

theorem coefficient_pos (ha : Correlation A) (hr : ¬ ρ.IsTrivial)
    {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (he : A i j ≠ 0) :
    0 < deficit ρ (keep A s) := by
  have hc := keep_corr ha s
  refine sub_pos.mpr (strict_dominance ρ hc.psd hr ?_ (fun i => by simp [hc.unit]))
  intro hd
  exact he (by simpa [keep,hi,hj] using hd hne)

end OrdinaryLieb.Noise
