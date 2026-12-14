module
public import OrdinaryLieb.Basic

/-! Exact action of label dilution, Bernoulli retention and dephasing on
permutation paths. The identities include both endpoints of the channel. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Finset Equiv Matrix ComplexConjugate
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

/-- Keep the diagonal, multiply every other entry by u. -/
def dilute (u : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (if i ≠ j then (u : ℂ) else 1) * A i j

omit [Fintype ι] in
theorem dilute_mul (u v : ℝ) (A : Matrix ι ι ℂ) :
    dilute u (dilute v A) = dilute (u*v) A := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [dilute, hij, mul_assoc]

omit [Fintype ι] in
theorem dilute_psd {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : (dilute u A).PosSemidef := by
  let diagA : Matrix ι ι ℂ := Matrix.diagonal A.diag
  have hd : diagA.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ => ha.diag_nonneg
  have he : dilute u A = (u : ℂ) • A + ((1-u : ℝ) : ℂ) • diagA := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j; simp [dilute, diagA]; ring
    simp [dilute, diagA, h]
  rw [he]
  exact (ha.smul (Complex.zero_le_real.mpr hu)).add
    (hd.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hu')))

theorem word_dilute (A : Matrix ι ι ℂ) (σ : Perm ι) (u : ℝ) :
    word (dilute u A) σ = (u : ℂ)^σ.supportFinset.card * word A σ := by
  unfold word
  simp only [dilute, Matrix.of_apply, prod_mul_distrib]
  rw [← Finset.prod_filter]
  simp [Perm.supportFinset]

theorem immanant_dilute (A : Matrix ι ι ℂ) (u : ℝ) :
    immanant ρ (dilute u A) = ∑ σ : Perm ι, (u : ℂ)^σ.supportFinset.card * (score ρ σ * word A σ) := by
  simp only [immanant, word_dilute, mul_left_comm (score ρ _)]

/-- Probability of keeping exactly s under independent retention. -/
def maskWeight {R : Type*} [CommRing R] (u : R) (s : Finset ι) : R :=
  u^s.card * (1-u)^(univ \ s).card

theorem retention {R : Type*} [CommRing R] (u : R) (b : Finset ι) :
    u^b.card = ∑ s ∈ (univ : Finset ι).powerset, if b ⊆ s then maskWeight u s else 0 := by
  classical
  have e : u^b.card =
      ∏ i : ι, (u + if i ∈ b then 0 else 1-u) := by
    rw [← Finset.prod_const, ← Finset.prod_ite_mem_eq b]
    refine prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ b <;> simp [hi]
  rw [e, Finset.prod_add]
  refine sum_congr rfl (fun s _ => ?_)
  rw [prod_const]
  by_cases hb : b ⊆ s
  · rw [ite_eq_left hb, maskWeight, ← prod_const]
    have ee : (∏ i ∈ univ \ s, if i ∈ b then (0:R) else 1-u) =
        (1-u)^(univ \ s).card := by
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      exact ite_eq_right (fun x => (mem_sdiff.mp hi).2 (hb x))
    simp [ee]
  · obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hb
    rw [ite_eq_right hb, Finset.prod_eq_zero (f := fun j => if j ∈ b then (0 : R) else 1-u) (mem_sdiff.mpr ⟨mem_univ i, hni⟩) (ite_eq_left hi), mul_zero]

theorem mask_average {R : Type*} [CommRing R] (u : R) (f : Perm ι → R) :
    (∑ σ : Perm ι, u^σ.supportFinset.card * f σ) =
    ∑ s ∈ (univ : Finset ι).powerset, maskWeight u s *
       ∑ σ : Perm ι, if σ.supportFinset ⊆ s then f σ else 0 := by
  simp_rw [retention u (Perm.supportFinset _), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun s _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  by_cases hs : σ.supportFinset ⊆ s <;> simp [hs]

theorem immanant_retention (A : Matrix ι ι ℂ) (u : ℝ) :
    immanant ρ (dilute u A) =
    ∑ s ∈ (univ : Finset ι).powerset, maskWeight (u : ℂ) s *
       ∑ σ : Perm ι, if σ.supportFinset ⊆ s then score ρ σ * word A σ else 0 := by
  rw [immanant_dilute]
  exact mask_average (u : ℂ) (fun σ => score ρ σ * word A σ)

/-- Return kernel normalized by the Plancherel mass. -/
def returns (u : ℝ) : ℝ := ∑ σ : Perm ι, u^σ.supportFinset.card * Complex.normSq (score ρ σ)

theorem returns_retention (u : ℝ) :
    returns ρ u =
    ∑ s ∈ (univ : Finset ι).powerset, maskWeight u s *
       ∑ σ : Perm ι, if σ.supportFinset ⊆ s then Complex.normSq (score ρ σ) else 0 :=
  mask_average u (fun σ => Complex.normSq (score ρ σ))

/-- Unnormalized dephasing factor in the path basis. -/
def tagKernel (ι : Type*) [Fintype ι] [DecidableEq ι] (u : ℝ) :
    Matrix (Perm ι) (Perm ι) ℂ :=
  Matrix.of fun g h => (u : ℂ)^(g⁻¹*h).supportFinset.card

def dephase (u : ℝ) (M : Matrix (Perm ι) (Perm ι) ℂ) :=
  tagKernel ι u ⊙ M

theorem dephase_mul (u v : ℝ) (M : Matrix (Perm ι) (Perm ι) ℂ) :
    dephase u (dephase v M) = dephase (u*v) M := by
  apply Matrix.ext
  intro g h
  simp [dephase, tagKernel, mul_pow, mul_assoc]

theorem dephase_trace (u : ℝ) (M : Matrix (Perm ι) (Perm ι) ℂ) :
    (dephase u M).trace = M.trace := by simp [trace, dephase, tagKernel]

theorem orbitGram_dilute (A : Matrix ι ι ℂ) (u : ℝ) :
    orbitGram (dilute u A) univ = dephase u (orbitGram A univ) := by
  apply Matrix.ext
  intro g h
  obtain ⟨x,rfl⟩ := (Equiv.mulLeft g).surjective h
  change orbitGram _ univ g (g*x) = (u:ℂ)^(g⁻¹*(g*x)).supportFinset.card * orbitGram _ univ g (g*x)
  rw [orbitGram_word, word_dilute, orbitGram_word, inv_mul_cancel_left]

theorem tagKernel_psd {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : (tagKernel ι u).PosSemidef := by
  let O := vecMulVec (fun _ : ι => (1:ℂ)) (star (fun _ : ι => (1:ℂ)))
  have he : orbitGram (dilute u O) univ = tagKernel ι u := by
    rw [orbitGram_dilute]
    apply Matrix.ext
    intro g h
    simp [dephase, orbitGram, O, vecMulVec]
  rw [← he]
  exact orbitGram_psd (dilute_psd (Matrix.posSemidef_vecMulVec_self_star _) hu hu') _

theorem dephase_psd {M : Matrix (Perm ι) (Perm ι) ℂ} (hm : M.PosSemidef)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : (dephase u M).PosSemidef :=
  (tagKernel_psd hu hu').hadamard hm

end OrdinaryLieb
