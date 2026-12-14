module
public import OrdinaryLieb.Decomposition

/-! Orthogonality and completeness for the finite table of distinct
irreducible characters. Characters are ordinary traces, never assumed
as input to the completeness argument. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Module Equiv Finset

variable {G : Type*} [Group G]

theorem SimpleChar.degree_ne {χ : G → ℂ} (h : SimpleChar χ) : χ 1 ≠ 0 := by
  obtain ⟨d,hd,π,_,rfl⟩ := h
  rw [Representation.char_one]
  exact deg_ne_zero

theorem SimpleChar.degree_pos {χ : G → ℂ} (h : SimpleChar χ) : 0 < (χ 1).re := by
  obtain ⟨d,hd,π,_,rfl⟩ := h
  rw [Representation.char_one, Complex.natCast_re]
  exact_mod_cast (finrank_pos (R := ℂ) (M := Fin d → ℂ))

def regularRep (G : Type*) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := fun v x => v (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext; simp
  map_mul' := by
    intro g h
    ext v x
    change v ((g*h)⁻¹*x) = v (h⁻¹*(g⁻¹*x))
    rw [mul_inv_rev,mul_assoc]

variable [Fintype G]
open scoped Classical

theorem char_regular (g : G) :
    (regularRep G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases h : g = 1
  · subst g
    simp [Representation.char_one]
  rw [ite_eq_right h, Representation.character, LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basisFun ℂ G), Matrix.trace]
  apply sum_eq_zero
  intro x _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (Pi.single x (1 : ℂ) : G → ℂ) (g⁻¹*x) = 0
  exact Pi.single_eq_of_ne (fun hx => h (inv_eq_one.mp (mul_right_cancel
    (hx.trans (one_mul x).symm)))) _

theorem simple_pair {χ ψ : G → ℂ} (hχ : SimpleChar χ) (hψ : SimpleChar ψ) :
    ∑ g, χ g * ψ g⁻¹ = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  obtain ⟨m,hm,ρ,hρ,rfl⟩ := hχ
  obtain ⟨n,hn,π,hπ,rfl⟩ := hψ
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hc
  have e := (inv_mul_eq_iff_eq_mul₀ hc).mp (Representation.char_orthonormal ρ π)
  have es := (inv_mul_eq_iff_eq_mul₀ hc).mp (Representation.char_orthonormal ρ ρ)
  by_cases h : ρ.character = π.character
  · rw [ite_eq_left h, ← h, es, ite_eq_left (show Nonempty (ρ.Equiv ρ) from
      ⟨Representation.Equiv.refl ρ⟩), mul_one, Nat.card_eq_fintype_card]
  have hne : ¬Nonempty (π.Equiv ρ) := fun ⟨e⟩ => h (Representation.char_iso e).symm
  rw [ite_eq_right h,e,ite_eq_right hne,mul_zero]

/-- Finite list with the multiplicities from the regular representation. -/
def regularList (G : Type*) [Group G] [Fintype G] : List (G → ℂ) :=
  (decompose_char (regularRep G)).choose

def table (G : Type*) [Group G] [Fintype G] : Finset (G → ℂ) :=
  (regularList G).toFinset

def multiplicity (G : Type*) [Group G] [Fintype G] (χ : G → ℂ) :=
  Multiset.count χ (regularList G : Multiset (G → ℂ))

theorem table_simple {χ : G → ℂ} (h : χ ∈ table G) : SimpleChar χ :=
  (decompose_char (regularRep G)).choose_spec.1 χ (List.mem_toFinset.mp h)

theorem regular_sum (g : G) :
    ∑ χ ∈ table G, (multiplicity G χ : ℂ) * χ g = (regularRep G).character g := by
  let s : Multiset (G → ℂ) := regularList G
  have e := congrArg (Multiset.sumAddMonoidHom (M := G → ℂ))
    (Multiset.toFinset_sum_count_nsmul_eq s)
  rw [map_sum] at e
  have he : (∑ χ ∈ table G, (multiplicity G χ) • χ) = (regularRep G).character := by
    rw [(decompose_char (regularRep G)).choose_spec.2]
    change _ = (regularList G).sum
    rw [← Multiset.sum_coe]
    have es (χ : G → ℂ) : Multiset.sumAddMonoidHom {χ} = χ :=
      Multiset.sum_singleton χ
    simp only [map_nsmul, es] at e
    exact e
  have hev := congrFun he g
  simp only [Finset.sum_apply,Pi.smul_apply] at hev
  simpa only [nsmul_eq_mul] using hev

theorem multiplicity_degree {ψ : G → ℂ} (hψ : SimpleChar ψ) :
    (multiplicity G ψ : ℂ) = ψ 1 := by
  have ht : ψ ∉ table G → (multiplicity G ψ : ℂ) = 0 := by
    intro he
    have hs : ψ ∉ (regularList G : Multiset (G → ℂ)) := by simpa [table] using he
    simp only [multiplicity,Multiset.count_eq_zero.mpr hs,Nat.cast_zero]
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_right_cancel₀ hc
  calc
    _ = ∑ χ ∈ table G, (multiplicity G χ : ℂ) * ∑ g, χ g * ψ g⁻¹ := by
      symm
      rw [sum_eq_single ψ]
      · simp [simple_pair hψ hψ]
      · intro χ hχ hne
        rw [simple_pair (table_simple hχ) hψ, ite_eq_right hne, mul_zero]
      · intro h
        rw [ht h, zero_mul]
    _ = ∑ g, (regularRep G).character g * ψ g⁻¹ := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul,regular_sum]
    _ = _ := by simp [char_regular,mul_comm]

@[simp] theorem mem_table {χ : G → ℂ} : χ ∈ table G ↔ SimpleChar χ := by
  refine ⟨table_simple, fun h => ?_⟩
  have hne : (multiplicity G χ : ℂ) ≠ 0 := (multiplicity_degree h).symm ▸ h.degree_ne
  exact List.mem_toFinset.mpr <| Multiset.count_ne_zero.mp
    (show multiplicity G χ ≠ 0 by exact_mod_cast hne)

theorem table_sum (g : G) :
    ∑ χ ∈ table G, χ 1 * χ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [← char_regular, ← regular_sum]
  exact sum_congr rfl fun χ h => by rw [multiplicity_degree (table_simple h)]

theorem simple_mean {χ : G → ℂ} (h : SimpleChar χ) (x y : G) :
    ∑ r, χ 1 * χ (x * (r*y*r⁻¹)) =
      (Fintype.card G : ℂ) * (χ x * χ y) := by
  obtain ⟨m,hm,ρ,hρ,rfl⟩ := h
  rw [← mul_sum, sum_char_conj_mul, score, Representation.char_one]
  have hd : (finrank ℂ (Fin m → ℂ) : ℂ) ≠ 0 := deg_ne_zero
  field_simp

/-- Column orthogonality written without a choice of conjugacy representatives. -/
theorem column_pair (x y : G) :
    ∑ χ ∈ table G, χ x * χ y⁻¹ =
      ∑ r : G, if x = r*y*r⁻¹ then (1 : ℂ) else 0 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  rw [mul_sum, mul_sum]
  calc
    _ = ∑ χ ∈ table G, ∑ r : G, χ 1 * χ (x * (r*y⁻¹*r⁻¹)) :=
      sum_congr rfl fun χ hχ => (simple_mean (table_simple hχ) x y⁻¹).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [table_sum, show r*y⁻¹*r⁻¹ = (r*y*r⁻¹)⁻¹ by group, mul_inv_eq_one]
      split <;> simp

/-- Fourier inversion for class functions on a finite group. -/
theorem table_inversion (f : G → ℂ) (hf : ∀ r x, f (r*x*r⁻¹) = f x) (y : G) :
    (∑ χ ∈ table G, (∑ x, f x * χ x) * χ y⁻¹) =
      (Fintype.card G : ℂ) * f y := by
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, column_pair, mul_sum]
  rw [sum_comm]
  have h (r : G) :
      (∑ x, f x * (if x = r*y*r⁻¹ then (1 : ℂ) else 0)) = f y := by
    simp [mul_ite, hf]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul]

end OrdinaryLieb
