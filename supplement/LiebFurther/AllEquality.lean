module
public import LiebFurther.Equality

/-! The equality classification for arbitrary label sets and arbitrary
nonzero finite-dimensional complex representations of their full permutation group. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb
open Matrix Finset Module Equiv Young Exchange
open scoped Classical ComplexOrder
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V] {n : ℕ}

theorem one_row_character {μ : n.Partition} (h : height μ ≤ 1) (g : SG n) :
    X μ g = X μ 1 := by
  have he : tr μ (U g) = 1 := by
    apply mul_left_cancel₀ (pl_pos μ).ne'
    rw [← reg_P_mul, mul_one,← reg_P,Slots.one_row_projection μ h,
      sym_right (show Inside univ g from fun i hi => False.elim (hi (mem_univ _)))]
  have hc := tr_U_score μ g
  rw [he,Complex.ofReal_one,score] at hc
  rw [X_char,Representation.char_one]
  exact (div_eq_one_iff_eq deg_ne_zero).mp hc.symm

theorem gap_zero_iff (ρ : Representation ℂ (Perm ι) V) (A : Matrix ι ι ℂ) :
    charGap A ρ.character = 0 ↔ immanant ρ A = A.permanent := by
  have hd : (finrank ℂ V:ℂ) ≠ 0 := deg_ne_zero
  have he : charGap A ρ.character =
      (finrank ℂ V : ℂ) * (A.permanent - immanant ρ A) := by
    rw [charGap, Representation.char_one, immanant, mul_sub, mul_sum]
    simp only [score, ← mul_assoc, mul_div_cancel₀ _ hd]
  rw [he,mul_eq_zero,or_iff_right hd,sub_eq_zero,eq_comm]

theorem constant_on_summands {H : Matrix (Fin n) (Fin n) ℂ} (ha : H.PosSemidef)
    (hd : ∀ i, H i i ≠ 0) (ho : ¬ H.IsDiag)
    (l : List (SG n → ℂ)) (hl : ∀ χ ∈ l, SimpleChar χ) (he : charGap H l.sum = 0) :
    ∀ g, l.sum g = l.sum 1 := by
  have hnn (χ : SG n → ℂ) (hχ : SimpleChar χ) : 0 ≤ charGap H χ := by
    obtain ⟨d,hd',π,hπ,rfl⟩ := hχ
    exact (charGap_iff π H).mpr (permanental_dominance π ha)
  induction l with
  | nil => simp
  | cons χ l ih =>
    have ht : ∀ ξ ∈ l, SimpleChar ξ := fun ξ h => hl ξ (List.mem_cons_of_mem _ h)
    have hc := hl χ (List.mem_cons_self ..)
    rw [List.sum_cons,charGap_add] at he
    have h₁ : charGap H χ = 0 := le_antisymm
      ((le_add_of_nonneg_right (charGap_sum H hnn l ht)).trans_eq he) (hnn _ hc)
    rw [h₁,zero_add] at he
    obtain ⟨μ,rfl,_⟩ := all_simple hc
    have hu : value (X μ) H = H.permanent := by
      rw [X_char,value_rep,← gap_zero_iff]
      exact h₁
    have hh : height μ ≤ 1 := by
      rcases (specht_equality_iff μ ha).mp hu with hh | ho' | ⟨i,hi⟩
      · exact hh
      · contradiction
      exact False.elim (hd i hi)
    intro g
    rw [List.sum_cons,Pi.add_apply,Pi.add_apply,one_row_character hh,ih ht he g]

omit [Nontrivial V] in
theorem trivial_of_constant {G : Type*} [Group G] [Fintype G] (ρ : Representation ℂ G V)
    (hc : ∀ g, ρ.character g = ρ.character 1) : ρ.IsTrivial := by
  have hn : (Nat.card G:ℂ) ≠ 0 := by rw [Nat.card_eq_fintype_card]; positivity
  let _ := invertibleOfNonzero hn
  have ht := ρ.card_inv_mul_sum_char_eq_finrank
  rw [sum_congr rfl (fun g _ => hc g),sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_eq_nat_card,inv_mul_cancel_left₀ hn,Representation.char_one] at ht
  have hu : ρ.invariants = ⊤ := Submodule.eq_top_of_finrank_eq (Nat.cast_injective ht.symm)
  refine ⟨fun g => LinearMap.ext fun v => ?_⟩
  exact (ρ.mem_invariants v).mp (by rw [hu];exact Submodule.mem_top) g


theorem trivial_of_equal (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hd : ∀ i, A i i ≠ 0) (ho : ¬ A.IsDiag)
    (he : immanant ρ A = A.permanent) : ρ.IsTrivial := by
  let e := (Fintype.equivFin ι).symm
  have hu : ¬ (A.submatrix e e).IsDiag := by
    intro h
    apply ho
    intro i j hij
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    exact h (fun hab : a = b => hij (congrArg e hab))
  rw [← immanant_congr ρ e,← permanent_congr e,← gap_zero_iff] at he
  obtain ⟨l,hl,hg⟩ := decompose_char (relabel ρ e)
  rw [hg] at he
  have hx := constant_on_summands (ha.submatrix e) (fun _ => hd _) hu l hl he
  rw [← hg] at hx
  apply trivial_of_constant
  intro g
  obtain ⟨a,rfl⟩ := e.permCongr.surjective g
  have ht := hx a
  change ρ.character (e.permCongrHom a) = ρ.character (e.permCongrHom 1) at ht
  rw [map_one] at ht
  exact ht

/-- Complete equality cases for all ordinary representation characters. -/
theorem equality_iff (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) :
    immanant ρ A = A.permanent ↔ ρ.IsTrivial ∨ A.IsDiag ∨ ∃ i, A i i = 0 := by
  constructor
  · intro he
    by_contra! h
    exact h.1 (trivial_of_equal ρ ha h.2.2 h.2.1 he)
  rintro (ht | hd | ⟨i,hi⟩)
  · rw [immanant,permanent_eq_sum]
    refine sum_congr rfl fun g _ => ?_
    have hs : score ρ g = score ρ 1 := by rw [score,score,Representation.character,
      Representation.character,Representation.isTrivial_def,Representation.isTrivial_def]
    rw [hs,score_one,one_mul]
  · exact diag_equal ρ hd
  exact equal_zero_diag ρ ha hi

theorem strict_dominance (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hr : ¬ ρ.IsTrivial) (ho : ¬ A.IsDiag)
    (hd : ∀ i, A i i ≠ 0) : immanant ρ A < A.permanent :=
  lt_of_le_of_ne (permanental_dominance ρ ha) fun he => hr (trivial_of_equal ρ ha hd ho he)


omit [Nontrivial V] in
theorem normalized_character_sum (ρ : Representation ℂ (Perm ι) V) (A : Matrix ι ι ℂ) :
    (∑ σ : Perm ι, ρ.character σ * ∏ i, A i (σ i)) / ρ.character 1 = immanant ρ A := by
  rw [sum_div,immanant]
  refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
  intro σ
  change _ = score ρ σ⁻¹ * word A σ⁻¹
  rw [score_inv,score,Representation.char_one,div_mul_eq_mul_div]
  congr 2
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  simp

/-- The equality characterization without project-specific definitions. -/
theorem lieb_equality_iff (ρ : Representation ℂ (Perm ι) V) {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) :
    (∑ σ : Perm ι, ρ.character σ * ∏ i, A i (σ i)) / ρ.character 1 =
      (∑ σ : Perm ι, ∏ i, A i (σ i)) ↔
        ρ.IsTrivial ∨ A.IsDiag ∨ ∃ i, A i i = 0 := by
  have he : (∑ σ : Perm ι, ∏ i, A i (σ i)) = A.permanent := by
    refine Fintype.sum_equiv (Equiv.inv (Perm ι)) _ _ ?_
    intro σ
    refine Fintype.prod_equiv σ _ _ ?_
    intro i
    simp
  rw [normalized_character_sum,he,equality_iff ρ ha]

end OrdinaryLieb
