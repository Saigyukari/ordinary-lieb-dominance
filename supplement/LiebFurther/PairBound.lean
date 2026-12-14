module
public import LiebFurther.PrivateNoise

/-! The coefficient of an unordered pair gives a lower bound valid
even with arbitrary positive private noise on each of the other sites. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Noise
open Equiv Matrix Finset ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}

theorem only_swap {g : Perm ι} {i j : ι} (hij : i ≠ j)
    (hs : g.supportFinset ⊆ {i,j}) (hne : g ≠ 1) : g = swap i j := by
  have hk : g.supportFinset.card = 2 :=
    le_antisymm ((card_le_card hs).trans_eq (card_pair hij))
      (Perm.two_le_card_supportFinset_of_ne_one hne)
  obtain ⟨k,l,hkl,rfl⟩ := Perm.card_supportFinset_eq_two.mp hk
  rw [Perm.supportFinset_swap hkl] at hs
  have h₁ := hs (show k ∈ ({k,l} : Finset ι) by simp)
  have h₂ := hs (show l ∈ ({k,l} : Finset ι) by simp)
  simp only [mem_insert,mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    first | contradiction | rfl | exact swap_comm _ _

def pairTerm (A : Matrix ι ι ℂ) (s : Finset ι) := ∏ i ∈ s, ∏ j ∈ s.erase i, A i j

def pairEnergy (A : Matrix ι ι ℂ) := ∑ s ∈ powersetCard 2 univ, pairTerm A s

omit [Fintype ι] in
theorem pairTerm_pair (A : Matrix ι ι ℂ) {i j : ι} (hij : i ≠ j) :
    pairTerm A {i,j} = A i j * A j i := by
  rw [pairTerm,prod_pair hij]
  simp [hij,erase_insert_of_ne]

omit [Fintype ι] in
theorem pairTerm_norm (ha : A.IsHermitian) {i j : ι} (hij : i ≠ j) :
    pairTerm A {i,j} = (Complex.normSq (A i j):ℂ) := by
  rw [pairTerm_pair _ hij,← Complex.mul_conj]
  exact congrArg (A i j * ·) (ha.apply j i).symm

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem deficit_pair (A : Matrix ι ι ℂ) {i j : ι} (hij : i ≠ j) :
    deficit ρ (keep A {i,j}) = (1 - score ρ (swap i j)) * pairTerm A {i,j} := by
  rw [deficit, gap, sum_eq_single_of_mem (swap i j) (mem_univ _)]
  · rw [word_keep,Perm.supportFinset_swap hij, ite_eq_left (Subset.refl _),
      prod_pair hij,swap_apply_left,swap_apply_right,pairTerm_pair _ hij,mul_comm (A j i)]
  intro g _ hg
  by_cases he : g = 1
  · rw [he,score_one,sub_self,zero_mul]
  rw [word_keep, ite_eq_right (fun hs => hg (only_swap hij hs he)),mul_zero]

theorem deficit_pairs (A : Matrix ι ι ℂ) {a b : ι} (hab : a ≠ b) :
    ∑ s ∈ powersetCard 2 univ, deficit ρ (keep A s) =
    (1 - score ρ (swap a b)) * pairEnergy A := by
  rw [pairEnergy,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
  rw [deficit_pair ρ A hij, score_swap ρ hij hab]

theorem retained_lower (ha : A.PosSemidef) {u : ℂ} (hu : 0 ≤ u)
    {d : ι → ℂ} (hd : ∀ i, 0 ≤ d i)
    {s : Finset (Finset ι)} (hs : s ⊆ (univ : Finset ι).powerset) :
    ∑ t ∈ s, (u^t.card * ∏ i ∈ univ \ t, d i) * deficit ρ (keep A t) ≤
      deficit ρ (u • A + diagonal d) := by
  rw [deficit_noise]
  refine sum_le_sum_of_subset_of_nonneg hs fun t _ _ => ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (prod_nonneg fun i _ => hd i))
    (deficit_nonneg ρ (keep_psd ha t))

theorem noise_lower (ha : A.PosSemidef) {u v : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {a b : ι} (hab : a ≠ b) :
    (u^2 * v^(Fintype.card ι - 2)) * ((1 - score ρ (swap a b)) * pairEnergy A) ≤
    deficit ρ (u • A + diagonal (fun _ => v)) := by
  have hs : powersetCard 2 univ ⊆ (univ : Finset ι).powerset :=
    fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
  apply le_trans _ (retained_lower ρ ha hu (fun _ => hv) hs)
  rw [← deficit_pairs ρ _ hab,mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun t ht => ?_
  rw [prod_const,card_sdiff_of_subset (subset_univ t),card_univ,(mem_powersetCard.mp ht).2]

theorem dilution_lower (ha : Correlation A) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    {a b : ι} (hab : a ≠ b) :
    ((u:ℂ)^2 * (1 - (u:ℂ))^(Fintype.card ι - 2)) *
      ((1 - score ρ (swap a b)) * pairEnergy A) ≤ deficit ρ (dilute u A) := by
  have he : dilute u A = (u:ℂ) • A + diagonal (fun _ => 1-(u:ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij,dilute,ha.unit]
  rw [he]
  exact noise_lower ρ ha.psd (Complex.zero_le_real.mpr hu)
    (sub_nonneg.mpr (by exact_mod_cast hu')) hab

theorem swap_discount (hr : ¬ ρ.IsTrivial) {i j : ι} (hij : i ≠ j) :
    0 < 1 - score ρ (swap i j) := by
  let B := vecMulVec (fun _ : ι => (1:ℂ)) (star (fun _ : ι => (1:ℂ)))
  have hu : Correlation B :=
    ⟨posSemidef_vecMulVec_self_star _,fun i => by simp [B,vecMulVec]⟩
  have hp := coefficient_pos ρ hu hr (s := {i,j}) (by simp) (by simp) hij (by simp [B,vecMulVec])
  rw [deficit_pair ρ B hij,pairTerm_pair _ hij] at hp
  simpa [B,vecMulVec] using hp

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem pair_shift (A : Matrix ι ι ℂ) (d : ι → ℂ) :
    pairEnergy (A - diagonal d) = pairEnergy A := by
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
  simp [pairTerm_pair _ hij,hij,hij.symm]

/-- Take v equal to any nonnegative spectral lower bound on A. -/
theorem spectral_lower {v : ℝ} (hv : 0 ≤ v)
    (ha : (A - (v:ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    {a b : ι} (hab : a ≠ b) :
    (v:ℂ)^(Fintype.card ι - 2) *
      ((1 - score ρ (swap a b)) * pairEnergy A) ≤ deficit ρ A := by
  have he : (v:ℂ) • (1 : Matrix ι ι ℂ) = diagonal (fun _ => (v:ℂ)) := by
    ext i j
    simp [Matrix.one_apply,diagonal_apply]
  rw [he] at ha
  have h := noise_lower ρ ha zero_le_one (Complex.zero_le_real.mpr hv) hab
  rwa [one_pow,one_mul,one_smul,sub_add_cancel,pair_shift] at h

theorem noise_monotone (ha : A.PosSemidef) {d : ι → ℂ} (hd : ∀ i, 0 ≤ d i) :
    deficit ρ A ≤ deficit ρ (A + diagonal d) := by
  have hs : ({univ} : Finset (Finset ι)) ⊆ univ.powerset := by simp
  simpa using retained_lower ρ ha zero_le_one hd hs
end OrdinaryLieb.Noise
