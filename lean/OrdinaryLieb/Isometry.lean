module
public import OrdinaryLieb.Returns

/-! Evaluation is an isometry from class-size coordinates to Plancherel
measure on partitions. In particular, the adjoint has actual upward
transition probabilities given by skew dimensions. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Young
open TauCeti Equiv Module Finset Growth
open scoped Classical
variable {n m : ℕ}

def psi (μ : n.Partition) (c : Multiset ℕ) : ℝ := (modeScore (S μ) c).re
def eval (μ : n.Partition) (f : Coeff) : ℝ := evalRep (S μ) f

theorem eval_def (μ : n.Partition) (f : Coeff) :
    eval μ f = ∑ c ∈ level n, f c * psi μ c := rfl

theorem psi_g (μ : n.Partition) (g : Perm (Fin n)) :
    (psi μ g.cycleType : ℂ) = characterRatio (X μ) g := by
  rw [psi,modeScore_cycle,score_real,X_char,ratio_rep]

theorem psi_formula (μ : n.Partition) (g : Perm (Fin n)) :
    (psi μ g.cycleType : ℂ) = X μ g / (degree μ : ℂ) := by
  rw [psi_g,characterRatio,X_one]

theorem pl_rep (μ : n.Partition) : pl μ = plancherel (S μ) := by
  rw [plancherel,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  rfl

theorem pl_weight (μ : n.Partition) : (pl μ : ℂ) = weight (X μ) := by
  rw [pl_rep, X_char, weight_rep]

theorem eval_down_mode (h : m ≤ n) (μ : n.Partition) {c : Multiset ℕ}
    (hc : c ∈ level m) :
    ∑ ν : m.Partition, down μ ν * psi ν c = psi μ c := by
  obtain ⟨g,_,rfl⟩ := mem_image.mp hc
  obtain ⟨σ,hσ⟩ := exists_lift h g
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, down, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast,psi_formula]
  rw [← hσ,psi_formula,restriction h μ hσ,sum_div]
  apply sum_congr rfl
  intro ν _
  have hn : (degree ν:ℂ) ≠ 0 := by exact_mod_cast (degree_pos ν).ne'
  field_simp

theorem eval_down (h : m ≤ n) (μ : n.Partition) (f : Coeff) :
    (∑ ν : m.Partition, down μ ν * eval ν f) = eval μ (cut m f) := by
  simp_rw [eval_def,mul_sum]
  rw [sum_comm, ← sum_subset (level_mono h) (f := fun c => cut m f c * psi μ c)
    (fun c _ hc => by rw [cut_outside f hc,zero_mul])]
  apply sum_congr rfl
  intro c hc
  rw [cut_inside f hc, ← eval_down_mode h μ hc, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_by_group (μ : n.Partition) (f : Coeff) :
    eval μ f = ∑ g : Perm (Fin n), f g.cycleType / mass n g.cycleType * psi μ g.cycleType := by
  rw [sum_mode_count (ι := Fin n) (fun c => f c / mass n c * psi μ c), Fintype.card_fin]
  apply sum_congr rfl
  intro c hc
  have hn := (level_mass (n := n) hc).ne'
  change f c * psi μ c = _
  field_simp

theorem recover (f : Coeff) {c : Multiset ℕ} (hc : c ∈ level n) :
    ∑ μ : n.Partition, pl μ * eval μ f * psi μ c = f c / mass n c := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  let H : Perm (Fin n) → ℂ := fun g => (f g.cycleType / mass n g.cycleType : ℝ)
  have hi (r g) : H (r*g*r⁻¹) = H g := by simp [H,Perm.cycleType_conj]
  apply Complex.ofReal_injective
  change _ = H x
  rw [← unweight hi x]
  simp only [eval_by_group, mul_sum, sum_mul,Complex.ofReal_sum, Complex.ofReal_mul, psi_g,
    pl_weight]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [← shape_sum]
  apply sum_congr rfl
  intro μ _
  dsimp only [H]
  ring

theorem isometry (n : ℕ) (f g : Coeff) :
    ∑ μ : n.Partition, pl μ * eval μ f * eval μ g = metric n f g := by
  have e (μ : n.Partition) : pl μ * eval μ f * eval μ g =
      ∑ c ∈ level n, pl μ * eval μ f * psi μ c * g c := by
    rw [eval_def μ g, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [← sum_mul, recover f hc]
  ring

theorem indicator (μ ν : n.Partition) :
    eval ν (indicatorRep (S μ)) = if μ = ν then 1 else 0 := by
  rw [eval, eval_indicator, ← pl_rep]
  by_cases h : μ = ν
  · subst ν
    rw [pl_rep,← eval_indicator,indicator_self,ite_eq_left rfl]
  rw [ite_eq_right h]
  apply Complex.ofReal_injective
  have he : ∀ (τ : n.Partition) (g : Perm (Fin n)),
      (score (S τ) g).re = psi τ g.cycleType := by intros; simp [psi]
  simp only [he, Complex.ofReal_mul, Complex.ofReal_sum, psi_formula, div_mul_div_comm,
    ← sum_div, X_pair,ite_eq_right h,zero_div,mul_zero,Complex.ofReal_zero]

theorem metric_indicator (μ : n.Partition) (f : Coeff) :
    metric n (indicatorRep (S μ)) f = pl μ * eval μ f := by
  rw [← isometry]
  simp [indicator]

theorem eval_up (h : m ≤ n) (ν : m.Partition) (f : Coeff) :
    (∑ μ : n.Partition, up ν μ * eval μ f) = eval ν (adj m n f) := by
  apply mul_left_cancel₀ (pl_pos ν).ne'
  rw [← metric_indicator, ← adjoint h, ← isometry, mul_sum]
  apply sum_congr rfl
  intro μ _
  rw [← eval_down h, ← mul_assoc, ← balance]
  simp [indicator]

end OrdinaryLieb.Young
