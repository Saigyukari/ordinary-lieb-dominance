module
public import OrdinaryLieb.Table
public import OrdinaryLieb.Singular

/-! Conjugation averaging is the bridge from a product-state inequality
to a scalar comparison between normalized immanants. No diagonalization of
the Gram matrix is needed. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Module Finset Equiv Matrix
open scoped ComplexOrder

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Perm ι) V)

def characterRatio (χ : Perm ι → ℂ) (g : Perm ι) := χ g / χ 1

def value (χ : Perm ι → ℂ) (A : Matrix ι ι ℂ) : ℂ :=
  ∑ g, characterRatio χ g * word A g

@[simp] theorem value_rep [FiniteDimensional ℂ V] (A : Matrix ι ι ℂ) :
    value ρ.character A = immanant ρ A := by
  simp only [value, characterRatio, Representation.char_one, score, immanant]

theorem simple_inv {χ : Perm ι → ℂ} (h : SimpleChar χ) (g : Perm ι) : χ g⁻¹ = χ g := by
  obtain ⟨d,_,π,_,rfl⟩ := h
  obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr g.cycleType_inv)
  exact (π.char_conj g⁻¹ u).symm.trans (congrArg π.character hu)

theorem simple_value_nonneg {χ : Perm ι → ℂ} (h : SimpleChar χ)
    {A : Matrix ι ι ℂ} (ha : A.PosSemidef) : 0 ≤ value χ A := by
  obtain ⟨d,_,π,_,rfl⟩ := h
  rw [value_rep]
  exact immanant_nonneg π ha

theorem value_formula {χ : Perm ι → ℂ} (h : SimpleChar χ) (A : Matrix ι ι ℂ) :
    χ 1 * value χ A = ∑ g, word A g * χ g := by
  rw [value, mul_sum]
  apply sum_congr rfl
  intro g _
  rw [characterRatio, ← mul_assoc, mul_div_cancel₀ _ h.degree_ne, mul_comm]

def averaged (f : Perm ι → ℂ) (g : Perm ι) : ℂ :=
  ∑ r, f (r*g*r⁻¹)

/-- Unnormalized twirling, as a consequence of full column orthogonality. -/
theorem averaged_formula (f : Perm ι → ℂ) (g : Perm ι) :
    averaged f g = ∑ χ ∈ table (Perm ι), χ g * ∑ x, f x * χ x := by
  classical
  unfold averaged
  symm
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x, f x * ∑ χ ∈ table (Perm ι), χ x * χ g⁻¹ := by
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro χ hχ
      rw [simple_inv (table_simple hχ)]
      ring
    _ = _ := by
      simp_rw [column_pair, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      simp [mul_ite]

/-- Coefficient of the comparison in the sector χ. -/
def centralCoeff (c : Perm ι → ℂ) (χ : Perm ι → ℂ) : ℂ :=
  (∑ g, c g * χ g) * χ 1

theorem central_identity (c : Perm ι → ℂ) (A : Matrix ι ι ℂ) :
    (∑ r, ∑ g, c g * word A (r*g*r⁻¹)) =
      ∑ χ ∈ table (Perm ι), centralCoeff c χ * value χ A := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ g, c g * averaged (word A) g) = _
  simp_rw [averaged_formula]
  rw [show (∑ g, c g * (∑ χ ∈ table (Perm ι), χ g * ∑ x, word A x * χ x)) =
    ∑ g, ∑ χ ∈ table (Perm ι), c g * (χ g * ∑ x, word A x * χ x) from
     sum_congr rfl fun _ _ => mul_sum _ _ _]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ hχ
  rw [centralCoeff, mul_assoc, value_formula (table_simple hχ), sum_mul]
  apply sum_congr rfl
  intro g _
  ring

theorem central_nonneg (c : Perm ι → ℂ) (A : Matrix ι ι ℂ)
    (h : ∀ r : Perm ι, 0 ≤ ∑ g, c g * word A (r*g*r⁻¹)) :
    0 ≤ ∑ χ ∈ table (Perm ι), centralCoeff c χ * value χ A := by
  rw [← central_identity]
  exact sum_nonneg fun i _ => h i

theorem central_total (c : Perm ι → ℂ) :
    (∑ χ ∈ table (Perm ι), centralCoeff c χ) = c 1 * (Fintype.card (Perm ι) : ℂ) := by
  simp only [centralCoeff, sum_mul]
  rw [sum_comm]
  have e (g : Perm ι) :
      ∑ χ ∈ table (Perm ι), c g * χ g * χ 1 =
        c g * (if g = 1 then (Fintype.card (Perm ι) : ℂ) else 0) := by
    have ht : ∑ χ ∈ table (Perm ι), χ 1 * χ g =
        if g = 1 then (Fintype.card (Perm ι) : ℂ) else 0 := by
      by_cases e : g = 1 <;> simpa [e] using table_sum g
    rw [← ht, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [e, mul_ite]

/-- A zero-sum comparison with just one negative coefficient. Each
positive coefficient must refer to a sector already controlled. -/
theorem central_comparison {c χ : Perm ι → ℂ} {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hχ : SimpleChar χ) (hc : c 1 = 0)
    (h : ∀ r : Perm ι, 0 ≤ ∑ g, c g * word A (r*g*r⁻¹))
    (hneg : centralCoeff c χ < 0)
    (hpos : ∀ ψ : Perm ι → ℂ, SimpleChar ψ → ψ ≠ χ →
      0 ≤ centralCoeff c ψ ∧ (centralCoeff c ψ = 0 ∨ value ψ A ≤ A.permanent)) :
    value χ A ≤ A.permanent := by
  have hval := simple_value_nonneg hχ ha
  have him := (Complex.nonneg_iff.mp hval).2.symm.trans
    (permanent_im_zero ha.isHermitian).symm
  by_contra he
  have hlt : A.permanent < value χ A :=
    Complex.lt_def.mpr ⟨lt_of_not_ge (fun e => he (Complex.le_def.mpr ⟨e,him⟩)),him.symm⟩
  have hb : centralCoeff c χ * (value χ A - A.permanent) < 0 := by
    have hp := Complex.neg_iff.mp hneg
    have ht := Complex.pos_iff.mp (sub_pos.mpr hlt)
    apply Complex.neg_iff.mpr
    rw [Complex.mul_re, Complex.mul_im, hp.2, zero_mul, zero_mul, add_zero,
      sub_zero, ← ht.2, mul_zero]
    exact ⟨mul_neg_of_neg_of_pos hp.1 ht.1,rfl⟩
  have hn : (∑ ψ ∈ table (Perm ι),
      centralCoeff c ψ * (value ψ A - A.permanent)) < 0 := by
    refine sum_neg' ?_ ⟨χ,mem_table.mpr hχ,hb⟩
    intro ψ hψ
    by_cases e : ψ = χ
    · subst ψ; exact hb.le
    obtain ⟨hp,hh⟩ := hpos ψ (table_simple hψ) e
    rcases hh with hz|hle
    · rw [hz,zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hle)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,central_total,hc,zero_mul,sub_zero] at hn
  exact hn.not_ge (central_nonneg c A h)

/-- A shape-independent elimination scheme. A finite ordering key suffices.
The theorem verifies all quantifiers in the passage to a maximal violation. -/
theorem dominance_by_elimination (key : (Perm ι → ℂ) → ℕ) (A : Matrix ι ι ℂ)
    (ha : A.PosSemidef)
    (h : ∀ χ : Perm ι → ℂ, SimpleChar χ → value χ A ≤ A.permanent ∨
      ∃ c : Perm ι → ℂ, c 1 = 0 ∧
        (∀ r : Perm ι, 0 ≤ ∑ g, c g * word A (r*g*r⁻¹)) ∧
        centralCoeff c χ < 0 ∧
        ∀ ψ : Perm ι → ℂ, SimpleChar ψ → ψ ≠ χ →
          0 ≤ centralCoeff c ψ ∧ (centralCoeff c ψ = 0 ∨ key χ < key ψ))
    (χ : Perm ι → ℂ) (hχ : SimpleChar χ) : value χ A ≤ A.permanent := by
  classical
  let bad := (table (Perm ι)).filter fun ψ => ¬value ψ A ≤ A.permanent
  by_contra hv
  obtain ⟨φ,hφ,hmax⟩ := exists_max_image bad key ⟨χ,mem_filter.mpr ⟨mem_table.mpr hχ,hv⟩⟩
  obtain ⟨ht,hf⟩ := mem_filter.mp hφ
  obtain ⟨c,h0,hp,hn,hp'⟩ := (h φ (table_simple ht)).resolve_left hf
  refine hf (central_comparison ha (table_simple ht) h0 hp hn ?_)
  intro ψ hψ e
  obtain ⟨h₁,h₂⟩ := hp' ψ hψ e
  refine ⟨h₁,h₂.imp_right fun hk => ?_⟩
  by_contra hev
  exact hk.not_ge (hmax ψ (mem_filter.mpr ⟨mem_table.mpr hψ,hev⟩))

end OrdinaryLieb
